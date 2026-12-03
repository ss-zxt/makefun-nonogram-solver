// Nonogram solver: counting line DP (deductions + completion counts in one pass),
// dirty-queue propagation, full probing, and a counting-guided DFS. All budgets are
// counted in line DPs (never the clock), so two runs write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width, height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}
function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// Fast nonogram solver: counting line DP (deductions + completion counts in one pass),
// dirty-queue propagation, probing-lite, and DFS branching on the most constrained line
// (placement branching when few completions, else best cell). Work is counted in line DPs.
const UNKNOWN = 0, FILLED = 1, EMPTY = 2;

class Solver {
  constructor(puzzle) {
    this.W = puzzle.width; this.H = puzzle.height;
    this.rows = puzzle.rows; this.cols = puzzle.cols;
    const maxL = Math.max(this.W, this.H);
    const maxK = Math.max(1, ...this.rows.map((r) => r.length), ...this.cols.map((r) => r.length));
    this.maxL = maxL; this.maxK = maxK;
    // scratch for lineDP
    this.sEmpty = new Int32Array(maxL + 1);
    this.sFilled = new Int32Array(maxL + 1);
    this.fwd = new Float64Array((maxK + 1) * (maxL + 1));
    this.bwd = new Float64Array((maxK + 1) * (maxL + 2));
    this.fillCnt = new Float64Array(maxL);
    this.fillDiff = new Float64Array(maxL + 1);
    this.emptyCnt = new Float64Array(maxL);
    this.lineCells = new Int8Array(maxL);
    this.lineOut = new Int8Array(maxL);
    // per-line stats from the latest DP of that line
    this.rowCount = new Float64Array(this.H);
    this.colCount = new Float64Array(this.W);
    this.rowFill = new Float64Array(this.W * this.H);
    this.rowEmpty = new Float64Array(this.W * this.H);
    this.colFill = new Float64Array(this.W * this.H);
    this.colEmpty = new Float64Array(this.W * this.H);
    this.work = 0;
    this.budget = Infinity;
    this.aborted = false;
  }

  // Counting line DP. cells: Int8Array(len). Returns false on contradiction.
  // On success: out = deduced cells, this.fillCnt/emptyCnt = per-cell completion counts, total = completions.
  lineDP(cells, clue, out, L) {
    const k = clue.length;
    const { sEmpty, sFilled, fwd, bwd, fillCnt, emptyCnt } = this;
    for (let i = 0; i < L; i++) {
      sEmpty[i + 1] = sEmpty[i] + (cells[i] === EMPTY ? 1 : 0);
      sFilled[i + 1] = sFilled[i] + (cells[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => sEmpty[b] - sEmpty[a] === 0;
    const noFilled = (a, b) => sFilled[b] - sFilled[a] === 0;
    const W1 = L + 1;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let i = 1; i <= L; i++) {
        let ways = cells[i - 1] !== FILLED ? fwd[j * W1 + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ways += fwd[s];
          else if (s >= 1 && cells[s - 1] !== FILLED) ways += fwd[(j - 1) * W1 + s - 1];
        }
        fwd[j * W1 + i] = ways;
      }
    }
    const total = fwd[k * W1 + L];
    if (total === 0) return false;
    const W2 = L + 2;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      for (let i = L - 1; i >= 0; i--) {
        let ways = cells[i] !== FILLED ? bwd[j * W2 + i + 1] : 0;
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ways += bwd[k * W2 + e];
          else if (e < L && cells[e] !== FILLED) ways += bwd[(j + 1) * W2 + e + 1];
        }
        bwd[j * W2 + i] = ways;
      }
    }
    fillCnt.fill(0); emptyCnt.fill(0);
    const fillDiff = this.fillDiff; fillDiff.fill(0);
    for (let c = 0; c < L; c++) {
      if (cells[c] === FILLED) continue;
      let w = 0;
      for (let j = 0; j <= k; j++) w += fwd[j * W1 + c] * bwd[j * W2 + c + 1];
      emptyCnt[c] = w;
    }
    // placements: accumulate weighted fill counts
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] : (s >= 1 && cells[s - 1] !== FILLED ? fwd[j * W1 + s - 1] : 0);
        if (left === 0) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W2 + e] : (e < L && cells[e] !== FILLED ? bwd[(j + 1) * W2 + e + 1] : 0);
        if (right === 0) continue;
        const w = left * right;
        fillDiff[s] += w; fillDiff[e] -= w;
      }
    }
    { let acc = 0; for (let c = 0; c < L; c++) { acc += fillDiff[c]; fillCnt[c] = acc; } }
    for (let c = 0; c < L; c++) {
      const f = fillCnt[c], e = emptyCnt[c];
      if (cells[c] === FILLED) { out[c] = FILLED; continue; }
      if (f === 0 && e === 0) return false;
      out[c] = f > 0 && e > 0 ? UNKNOWN : f > 0 ? FILLED : EMPTY;
    }
    this.lastTotal = total;
    return true;
  }

  // Propagate grid (Int8Array W*H) to fixpoint. dirtyRow/dirtyCol: Uint8Array or null (all).
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(grid, dirtyRow, dirtyCol) {
    const { W, H, rows, cols, lineCells, lineOut } = this;
    const rowDirty = dirtyRow ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCol ?? new Uint8Array(W).fill(1);
    let anyChange = true;
    while (anyChange && !this.aborted) {
      anyChange = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        for (let x = 0; x < W; x++) lineCells[x] = grid[y * W + x];
        if (++this.work > this.budget) { this.aborted = true; return 'stuck'; }
        if (!this.lineDP(lineCells, rows[y], lineOut, W)) return 'contradiction';
        this.rowCount[y] = this.lastTotal;
        for (let x = 0; x < W; x++) {
          this.rowFill[y * W + x] = this.fillCnt[x];
          this.rowEmpty[y * W + x] = this.emptyCnt[x];
          if (lineOut[x] !== lineCells[x]) { grid[y * W + x] = lineOut[x]; colDirty[x] = 1; anyChange = true; }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + x];
        if (++this.work > this.budget) { this.aborted = true; return 'stuck'; }
        if (!this.lineDP(lineCells, cols[x], lineOut, H)) return 'contradiction';
        this.colCount[x] = this.lastTotal;
        for (let y = 0; y < H; y++) {
          this.colFill[y * W + x] = this.fillCnt[y];
          this.colEmpty[y * W + x] = this.emptyCnt[y];
          if (lineOut[y] !== lineCells[y]) { grid[y * W + x] = lineOut[y]; rowDirty[y] = 1; anyChange = true; }
        }
      }
    }
    if (this.aborted) return 'stuck';
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }
}

// Full probing: every unknown cell tried both ways with propagation; a contradiction fixes
// the other value, cells both trials agree on are merged in. Iterates to a fixpoint.
// Respects solver.budget via solver.work; returns 'solved' | 'stuck' | 'contradiction'.
function probeAll(solver, grid) {
  const { W, H } = solver;
  const trial = (idx, value) => {
    const g = grid.slice();
    g[idx] = value;
    const dr = new Uint8Array(H); const dc = new Uint8Array(W);
    dr[(idx / W) | 0] = 1; dc[idx % W] = 1;
    const st = solver.propagate(g, dr, dc);
    return { g, st };
  };
  for (let pass = 0; pass < 40; pass++) {
    let moved = false;
    const unknowns = [];
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns.push(i);
    if (unknowns.length === 0) return 'solved';
    for (const idx of unknowns) {
      if (solver.aborted) return 'stuck';
      if (grid[idx] !== UNKNOWN) continue;
      const a = trial(idx, FILLED);
      if (solver.aborted) return 'stuck';
      if (a.st === 'solved') { grid.set(a.g); return 'solved'; }
      const b = trial(idx, EMPTY);
      if (solver.aborted) return 'stuck';
      if (b.st === 'solved') { grid.set(b.g); return 'solved'; }
      if (a.st === 'contradiction' && b.st === 'contradiction') return 'contradiction';
      if (a.st === 'contradiction' || b.st === 'contradiction') {
        grid.set(a.st === 'contradiction' ? b.g : a.g);
        moved = true;
        continue;
      }
      const dr = new Uint8Array(H); const dc = new Uint8Array(W);
      let merged = 0;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.g[i] !== UNKNOWN && a.g[i] === b.g[i]) {
          grid[i] = a.g[i]; dr[(i / W) | 0] = 1; dc[i % W] = 1; merged++;
        }
      }
      if (merged > 0) {
        const st = solver.propagate(grid, dr, dc);
        if (solver.aborted) return 'stuck';
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        moved = true;
      }
    }
    if (!moved) return 'stuck';
  }
  return 'stuck';
}

// DFS with counting-DP branching (min-count line, min expected-space cell, ways-ordered
// values) and optional probing-lite at nodes. Grid enters propagated; counts are refreshed.
function dfsSolve(solver, grid, { probeCells = 0 } = {}) {
  const { W, H } = solver;
  const st0 = solver.propagate(grid, null, null);
  if (st0 === 'solved') return grid;
  if (st0 === 'contradiction' || solver.aborted) return null;

  function trialAssign(g0, idx, value) {
    const g = g0.slice();
    g[idx] = value;
    const dr = new Uint8Array(H); const dc = new Uint8Array(W);
    dr[(idx / W) | 0] = 1; dc[idx % W] = 1;
    const st = solver.propagate(g, dr, dc);
    return { g, st };
  }
  function pickCells(g, n) {
    const scored = [];
    for (let idx = 0; idx < g.length; idx++) {
      if (g[idx] !== UNKNOWN) continue;
      scored.push([solver.rowFill[idx] * solver.colFill[idx] + solver.rowEmpty[idx] * solver.colEmpty[idx], idx]);
    }
    scored.sort((a, b) => a[0] - b[0]);
    return scored.slice(0, n).map((s) => s[1]);
  }
  function dfs(g) {
    if (solver.aborted) return null;
    if (probeCells > 0) {
      for (let round = 0; round < 2; round++) {
        const cand = pickCells(g, probeCells);
        if (!cand.length) break;
        let moved = false;
        for (const idx of cand) {
          if (g[idx] !== UNKNOWN) continue;
          const a = trialAssign(g, idx, FILLED);
          if (solver.aborted) return null;
          if (a.st === 'solved') return a.g;
          const b = trialAssign(g, idx, EMPTY);
          if (solver.aborted) return null;
          if (b.st === 'solved') return b.g;
          if (a.st === 'contradiction' && b.st === 'contradiction') return null;
          if (a.st === 'contradiction' || b.st === 'contradiction') {
            g.set(a.st === 'contradiction' ? b.g : a.g);
            moved = true;
          } else {
            const dr = new Uint8Array(H); const dc = new Uint8Array(W);
            let merged = 0;
            for (let i = 0; i < g.length; i++) {
              if (g[i] === UNKNOWN && a.g[i] !== UNKNOWN && a.g[i] === b.g[i]) {
                g[i] = a.g[i]; dr[(i / W) | 0] = 1; dc[i % W] = 1; merged++;
              }
            }
            if (merged > 0) {
              const st = solver.propagate(g, dr, dc);
              if (solver.aborted) return null;
              if (st === 'solved') return g;
              if (st === 'contradiction') return null;
              moved = true;
            }
          }
        }
        if (!moved) break;
      }
    }
    let bestLine = null;
    for (let y = 0; y < H; y++) if (solver.rowCount[y] >= 2 && (!bestLine || solver.rowCount[y] < bestLine.count)) bestLine = { type: 'row', idx: y, count: solver.rowCount[y] };
    for (let x = 0; x < W; x++) if (solver.colCount[x] >= 2 && (!bestLine || solver.colCount[x] < bestLine.count)) bestLine = { type: 'col', idx: x, count: solver.colCount[x] };
    if (!bestLine) return null;
    let idx = -1, bestScore = Infinity;
    if (bestLine.type === 'row') {
      const y = bestLine.idx;
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (g[i] !== UNKNOWN) continue;
        const s = solver.rowFill[i] * solver.colFill[i] + solver.rowEmpty[i] * solver.colEmpty[i];
        if (s < bestScore) { bestScore = s; idx = i; }
      }
    } else {
      const x = bestLine.idx;
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        if (g[i] !== UNKNOWN) continue;
        const s = solver.rowFill[i] * solver.colFill[i] + solver.rowEmpty[i] * solver.colEmpty[i];
        if (s < bestScore) { bestScore = s; idx = i; }
      }
    }
    if (idx < 0) return null;
    const pf = solver.rowFill[idx] * solver.colFill[idx];
    const pe = solver.rowEmpty[idx] * solver.colEmpty[idx];
    const order = pf >= pe ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const { g: g2, st } = trialAssign(g, idx, v);
      if (solver.aborted) return null;
      if (st === 'solved') return g2;
      if (st === 'stuck') { const r = dfs(g2); if (r) return r; }
    }
    return null;
  }
  return dfs(grid);
}

// Solve one puzzle with a work budget split across phases. Returns {grid, solved, work}.
function solvePuzzle(puzzle, { budget = 100000, probe = true, probeCells = 0 } = {}) {
  const solver = new Solver(puzzle);
  solver.budget = budget;
  const grid = new Int8Array(solver.W * solver.H);
  let st = solver.propagate(grid, null, null);
  if (st === 'solved') return { grid, solved: true, work: solver.work };
  if (st === 'contradiction' || solver.aborted) return { grid, solved: false, work: solver.work };
  if (probe) {
    st = probeAll(solver, grid);
    if (st === 'solved') return { grid, solved: true, work: solver.work };
    if (st === 'contradiction' || solver.aborted) return { grid, solved: false, work: solver.work };
  }
  const r = dfsSolve(solver, grid, { probeCells });
  return { grid: r ?? grid, solved: !!r, work: solver.work };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL_WORK = 600000;
const items = [];
for (const id of readdirSync(I).sort()) {
  items.push({ id, puzzle: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) });
}
items.sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);
let pool = TOTAL_WORK;
items.forEach(({ id, puzzle }, i) => {
  const share = Math.floor(pool / (items.length - i));
  const area = puzzle.width * puzzle.height;
  const { grid, work } = solvePuzzle(puzzle, { budget: share, probe: area > 900, probeCells: 0 });
  pool -= work;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
});
