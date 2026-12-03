// Nonogram solver (Plan B, strengthened): exact DP line propagation,
// full probing at every search node, counting-DP branch selection.
// Deterministic: budgets are counted in line-analysis work units and probe
// trials, never in time. No randomness, no clock reads, no environment-based
// variation in output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const CAP = 1e9; // cap for placement counts (only zero/nonzero and ordering matter)

// Cell states: 0 unknown, 1 filled, 2 empty.

class BudgetOut extends Error {}

// Boolean exact analysis of one line: which cells can be filled / emptied in
// some placement consistent with the current states, plus the number of
// feasible block starts (a tightness proxy). Null on contradiction.
function analyseBool(cells, blocks, scratch) {
  const n = cells.length;
  const m = blocks.length;
  const fPre = scratch.fPre, ePre = scratch.ePre;
  fPre[0] = 0; ePre[0] = 0;
  for (let i = 0; i < n; i++) {
    fPre[i + 1] = fPre[i] + (cells[i] === 1 ? 1 : 0);
    ePre[i + 1] = ePre[i] + (cells[i] === 2 ? 1 : 0);
  }
  const W1 = n + 1;
  const F = scratch.F, B = scratch.B;
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = cells[i - 1] !== 1 ? F[i - 1] : 0;
  for (let k = 1; k <= m; k++) {
    const L = blocks[k - 1];
    const ko = k * W1, po = (k - 1) * W1;
    F[ko] = 0;
    for (let i = 1; i <= n; i++) {
      let v = cells[i - 1] !== 1 ? F[ko + i - 1] : 0;
      if (!v && i >= L && ePre[i] - ePre[i - L] === 0) {
        if (i - L === 0) v = F[po];
        else if (cells[i - L - 1] !== 1) v = F[po + i - L - 1];
      }
      F[ko + i] = v;
    }
  }
  const mo = m * W1;
  B[mo + n] = 1;
  for (let i = n - 1; i >= 0; i--) B[mo + i] = cells[i] !== 1 ? B[mo + i + 1] : 0;
  for (let k = m - 1; k >= 0; k--) {
    const L = blocks[k];
    const ko = k * W1, no = (k + 1) * W1;
    B[ko + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = cells[i] !== 1 ? B[ko + i + 1] : 0;
      if (!v && i + L <= n && ePre[i + L] - ePre[i] === 0) {
        if (i + L === n) v = B[no + n];
        else if (cells[i + L] !== 1) v = B[no + i + L + 1];
      }
      B[ko + i] = v;
    }
  }
  if (!F[mo + n]) return null;
  const canFill = scratch.canFill, canEmpty = scratch.canEmpty, diff = scratch.diff;
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let c = 0; c < n; c++) {
    let e = 0;
    if (cells[c] !== 1) {
      for (let k = 0; k <= m; k++) {
        if (F[k * W1 + c] && B[k * W1 + c + 1]) { e = 1; break; }
      }
    }
    canEmpty[c] = e;
  }
  let starts = 0;
  for (let k = 0; k < m; k++) {
    const L = blocks[k];
    const ko = k * W1, no = (k + 1) * W1;
    for (let s = 0; s + L <= n; s++) {
      if (ePre[s + L] - ePre[s] !== 0) continue;
      const left = s === 0 ? F[ko] : (cells[s - 1] !== 1 ? F[ko + s - 1] : 0);
      if (!left) continue;
      const right = s + L === n ? B[no + n] : (cells[s + L] !== 1 ? B[no + s + L + 1] : 0);
      if (!right) continue;
      starts++;
      diff[s] += 1;
      diff[s + L] -= 1;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += diff[c];
    canFill[c] = run > 0 ? 1 : 0;
  }
  return { canFill, canEmpty, starts };
}

// Counting analysis of one line (branch selection only): capped placement
// counts per cell for filled / empty.
function analyseCount(cells, blocks) {
  const n = cells.length;
  const m = blocks.length;
  const ePre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) ePre[i + 1] = ePre[i] + (cells[i] === 2 ? 1 : 0);
  const emptyOK = (i) => cells[i] !== 1;
  const fillRangeOK = (l, r) => ePre[r] - ePre[l] === 0;
  const W1 = n + 1;
  const F = new Float64Array((m + 1) * W1);
  const B = new Float64Array((m + 1) * W1);
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = emptyOK(i - 1) ? F[i - 1] : 0;
  for (let k = 1; k <= m; k++) {
    const L = blocks[k - 1], ko = k * W1, po = (k - 1) * W1;
    for (let i = 1; i <= n; i++) {
      let v = emptyOK(i - 1) ? F[ko + i - 1] : 0;
      if (i >= L && fillRangeOK(i - L, i)) {
        if (i - L === 0) v += F[po];
        else if (emptyOK(i - L - 1)) v += F[po + i - L - 1];
      }
      F[ko + i] = v > CAP ? CAP : v;
    }
  }
  const mo = m * W1;
  B[mo + n] = 1;
  for (let i = n - 1; i >= 0; i--) B[mo + i] = emptyOK(i) ? B[mo + i + 1] : 0;
  for (let k = m - 1; k >= 0; k--) {
    const L = blocks[k], ko = k * W1, no = (k + 1) * W1;
    for (let i = n - 1; i >= 0; i--) {
      let v = emptyOK(i) ? B[ko + i + 1] : 0;
      if (i + L <= n && fillRangeOK(i, i + L)) {
        if (i + L === n) v += B[no + n];
        else if (emptyOK(i + L)) v += B[no + i + L + 1];
      }
      B[ko + i] = v > CAP ? CAP : v;
    }
  }
  const total = F[mo + n];
  const fillWays = new Float64Array(n);
  const emptyWays = new Float64Array(n);
  for (let c = 0; c < n; c++) {
    if (!emptyOK(c)) continue;
    let s = 0;
    for (let k = 0; k <= m; k++) s += F[k * W1 + c] * B[k * W1 + c + 1];
    emptyWays[c] = s > CAP ? CAP : s;
  }
  for (let k = 0; k < m; k++) {
    const L = blocks[k], ko = k * W1, no = (k + 1) * W1;
    const diff = new Float64Array(n + 1);
    for (let s = 0; s + L <= n; s++) {
      if (!fillRangeOK(s, s + L)) continue;
      const left = s === 0 ? F[ko] : (emptyOK(s - 1) ? F[ko + s - 1] : 0);
      if (left === 0) continue;
      const right = s + L === n ? B[no + n] : (emptyOK(s + L) ? B[no + s + L + 1] : 0);
      if (right === 0) continue;
      const w = left * right;
      diff[s] += w;
      diff[s + L] -= w;
    }
    let run = 0;
    for (let c = 0; c < n; c++) {
      run += diff[c];
      if (run !== 0) fillWays[c] = Math.min(CAP, fillWays[c] + run);
    }
  }
  return { total, fillWays, emptyWays };
}

class Solver {
  constructor(W, H, rowClues, colClues, budget) {
    this.W = W;
    this.H = H;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.budget = budget;
    this.work = 0;
    let maxN = Math.max(W, H);
    let maxM = 0;
    for (const c of rowClues) maxM = Math.max(maxM, c.length);
    for (const c of colClues) maxM = Math.max(maxM, c.length);
    this.scratch = {
      fPre: new Int32Array(maxN + 1),
      ePre: new Int32Array(maxN + 1),
      F: new Uint8Array((maxM + 1) * (maxN + 1)),
      B: new Uint8Array((maxM + 1) * (maxN + 1)),
      canFill: new Uint8Array(maxN),
      canEmpty: new Uint8Array(maxN),
      diff: new Int32Array(maxN + 1),
    };
    this.lineCellsBuf = new Int8Array(maxN);
    // Incremental probing state: line versions bump whenever a cell of the
    // line (or crossing it) changes; a cell is re-probed only when a line
    // through it changed since its last probe.
    this.lineVer = new Int32Array(H + W);
    this.lineStarts = new Float64Array(H + W).fill(1e9);
    this.cellTrialVer = new Int32Array(W * H).fill(-1);
  }

  lineCells(grid, isRow, idx) {
    const { W } = this;
    const n = isRow ? W : this.H;
    const out = this.lineCellsBuf;
    if (isRow) {
      const base = idx * W;
      for (let i = 0; i < n; i++) out[i] = grid[base + i];
    } else {
      for (let i = 0; i < n; i++) out[i] = grid[i * W + idx];
    }
    return out.subarray(0, n);
  }

  setCell(grid, isRow, idx, pos, value) {
    if (isRow) grid[idx * this.W + pos] = value;
    else grid[pos * this.W + idx] = value;
  }

  // Propagate to fixpoint; mutates grid. seed: array of [isRow, idx] or null
  // for all lines. Returns false on contradiction.
  propagate(grid, seed) {
    const { W, H } = this;
    const inQ = new Uint8Array(H + W);
    const queue = [];
    const push = (isRow, idx) => {
      const key = isRow ? idx : H + idx;
      if (!inQ[key]) { inQ[key] = 1; queue.push(isRow ? idx : -1 - idx); }
    };
    if (seed) for (const [r, i] of seed) push(r, i);
    else {
      for (let r = 0; r < H; r++) push(true, r);
      for (let c = 0; c < W; c++) push(false, c);
    }
    let head = 0;
    while (head < queue.length) {
      const code = queue[head++];
      const isRow = code >= 0;
      const idx = isRow ? code : -1 - code;
      inQ[isRow ? idx : H + idx] = 0;
      if (++this.work > this.budget) throw new BudgetOut();
      const cells = this.lineCells(grid, isRow, idx);
      const clues = isRow ? this.rowClues[idx] : this.colClues[idx];
      const a = analyseBool(cells, clues, this.scratch);
      if (a === null) return false;
      const { canFill, canEmpty } = a;
      this.lineStarts[isRow ? idx : H + idx] = a.starts;
      for (let pos = 0; pos < cells.length; pos++) {
        if (cells[pos] !== 0) continue;
        let v = 0;
        if (canFill[pos] && !canEmpty[pos]) v = 1;
        else if (!canFill[pos] && canEmpty[pos]) v = 2;
        else if (!canFill[pos] && !canEmpty[pos]) return false;
        if (v !== 0) {
          this.setCell(grid, isRow, idx, pos, v);
          this.lineVer[isRow ? idx : H + idx]++;
          this.lineVer[isRow ? H + pos : pos]++;
          push(!isRow, pos);
        }
      }
    }
    return true;
  }

  countUnknown(grid) {
    let u = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === 0) u++;
    return u;
  }

  // Full probing: tentatively set unknown cells (tightest lines first, only
  // cells whose lines changed since their last probe) to each value; a value
  // whose propagation contradicts forces the other value. Mutates grid.
  // Returns false on contradiction.
  probeAll(grid) {
    const { W, H } = this;
    let trials = 0;
    for (let round = 0; round < 40; round++) {
      const cand = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== 0) continue;
        const r = Math.floor(i / W), c = i % W;
        const ver = Math.max(this.lineVer[r], this.lineVer[H + c]);
        if (ver <= this.cellTrialVer[i]) continue;
        cand.push([Math.min(this.lineStarts[r], this.lineStarts[H + c]), i]);
      }
      if (cand.length === 0) return true;
      cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      for (const [, i] of cand) {
        if (grid[i] !== 0) continue;
        if (++trials > 20000) return true;
        const r = Math.floor(i / W), c = i % W;
        this.cellTrialVer[i] = Math.max(this.lineVer[r], this.lineVer[H + c]);
        for (const v of [1, 2]) {
          const trial = Int8Array.from(grid);
          trial[i] = v;
          if (!this.propagate(trial, [[true, r], [false, c]])) {
            grid[i] = v === 1 ? 2 : 1;
            this.lineVer[r]++;
            this.lineVer[H + c]++;
            if (!this.propagate(grid, [[true, r], [false, c]])) return false;
            break;
          }
        }
      }
      if (this.countUnknown(grid) === 0) return true;
    }
    return true;
  }

  // Most constrained line with unknowns (fewest feasible block starts).
  pickLine(grid) {
    const { W, H } = this;
    let best = null;
    for (let r = 0; r < H; r++) {
      const cells = this.lineCells(grid, true, r);
      if (!cells.includes(0)) continue;
      if (++this.work > this.budget) throw new BudgetOut();
      const a = analyseBool(cells, this.rowClues[r], this.scratch);
      if (a === null) return { contra: true };
      if (!best || a.starts < best.starts) best = { isRow: true, idx: r, starts: a.starts, cells: cells.slice() };
    }
    for (let c = 0; c < W; c++) {
      const cells = this.lineCells(grid, false, c);
      if (!cells.includes(0)) continue;
      if (++this.work > this.budget) throw new BudgetOut();
      const a = analyseBool(cells, this.colClues[c], this.scratch);
      if (a === null) return { contra: true };
      if (!best || a.starts < best.starts) best = { isRow: false, idx: c, starts: a.starts, cells: cells.slice() };
    }
    return best;
  }

  dfs(grid, seed) {
    if (!this.propagate(grid, seed)) return null;
    if (this.countUnknown(grid) === 0) return grid;
    if (!this.probeAll(grid)) return null;
    if (this.countUnknown(grid) === 0) return grid;
    const pick = this.pickLine(grid);
    if (pick === null) return grid;
    if (pick.contra) return null;
    const { isRow, idx } = pick;
    const cells = pick.cells;
    this.work += 8;
    if (this.work > this.budget) throw new BudgetOut();
    const a = analyseCount(cells, isRow ? this.rowClues[idx] : this.colClues[idx]);
    if (a.total === 0) return null;
    let bestPos = -1, bestScore = Infinity;
    for (let pos = 0; pos < cells.length; pos++) {
      if (cells[pos] !== 0) continue;
      const s = Math.max(a.fillWays[pos], a.emptyWays[pos]);
      if (s < bestScore) { bestScore = s; bestPos = pos; }
    }
    if (bestPos < 0) return null;
    const order = a.fillWays[bestPos] >= a.emptyWays[bestPos] ? [1, 2] : [2, 1];
    for (const v of order) {
      const child = Int8Array.from(grid);
      this.setCell(child, isRow, idx, bestPos, v);
      const seed2 = isRow ? [[true, idx], [false, bestPos]] : [[false, idx], [true, bestPos]];
      const solved = this.dfs(child, seed2);
      if (solved !== null) return solved;
    }
    return null;
  }

  solve() {
    const blank = new Int8Array(this.W * this.H);
    let fallback = blank;
    try {
      const root = Int8Array.from(blank);
      if (this.propagate(root, null)) fallback = root;
      const solved = this.dfs(Int8Array.from(blank), null);
      if (solved !== null) return solved;
    } catch (e) {
      if (!(e instanceof BudgetOut)) throw e;
    }
    return fallback;
  }
}

function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim()).filter((s) => s.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const clue = (s) => {
    const parts = s.split(/\s+/).map(Number);
    return parts.length === 1 && parts[0] === 0 ? [] : parts;
  };
  const rowClues = [];
  for (let r = 0; r < H; r++) rowClues.push(clue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < W; c++) colClues.push(clue(lines[1 + H + c]));
  return { W, H, rowClues, colClues };
}

// Deterministic work budgets, tilted toward the four large puzzles while
// keeping the whole set's worst case well inside the 60 s wall.
function budgetFor(W, H) {
  const side = Math.max(W, H);
  if (side <= 25) return 50000;
  if (side <= 30) return 100000;
  if (side <= 50) return 400000;
  return 150000;
}

function main() {
  const ids = readdirSync(IN_DIR).sort();
  for (const id of ids) {
    const text = readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8');
    const { W, H, rowClues, colClues } = parsePuzzle(text);
    const solver = new Solver(W, H, rowClues, colClues, budgetFor(W, H));
    const grid = solver.solve();
    const rows = [];
    for (let r = 0; r < H; r++) {
      let line = '';
      for (let c = 0; c < W; c++) line += grid[r * W + c] === 1 ? '#' : '.';
      rows.push(line);
    }
    let ok = rows.length === H;
    for (const row of rows) if (row.length !== W || /[^#.]/.test(row)) ok = false;
    const out = ok ? rows.join('\n') + '\n' : Array.from({ length: H }, () => '.'.repeat(W)).join('\n') + '\n';
    const dir = join(OUT_DIR, id);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'solution.txt'), out, { mode: 0o644 });
  }
}

main();
