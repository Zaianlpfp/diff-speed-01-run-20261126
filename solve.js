// A faster drop-in for makefun-diff 1.0.0 (make.fun's own line diff).
//
// Same answers, faster: the edit script is Myers's greedy search with make.fun's
// rule (common prefix, then common suffix, then the greedy search; on a tie the
// deletion wins; no edge-diagonal pruning; a snake follows equal lines as far as
// it goes), and the patch is built from that script with 3 lines of context and
// hunks merged across at most 6 kept lines. What is faster here is the machinery,
// not the rule:
//
// - every line is interned once to a small integer, so the hot search compares
//   integers instead of strings; only the new text's lines are put in the map —
//   an old line found in no new line shares one ABSENT id, which is sound because
//   a line is only ever compared against a line of the other text;
// - the search keeps, for each depth d, one flat Int32Array of the furthest old
//   position reached on each diagonal (the trace), instead of a linked list of
//   path objects allocated at every step; the script is recovered by walking the
//   trace backwards with the same tie-break the forward search used;
// - a stored trace value is the old position + 1, so a fresh zero-filled array
//   already means "unreachable" and no fill pass is needed;
// - the patch is assembled from the script with plain array pushes and one join.
//
// Dependency-free ES module. run(input) returns makefun-diff 1.0.0's patch of
// input { old, new } as one string.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** Split a text into its lines, each keeping its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines[i] = parts[i] + '\n';
  if (parts[last] !== '') lines[last] = parts[last];
  else lines.length = last;
  return lines;
}

/**
 * Intern the lines of both texts to shared integer ids; returns [oldIds, newIds].
 * Only the new text's lines enter the map. An old line that no new line has
 * shares one ABSENT id (one past the new ids): it can never equal a new line's
 * id, and old lines are never compared with each other.
 */
function intern(aLines, bLines) {
  const map = new Map();
  let next = 0;
  const bIds = new Int32Array(bLines.length);
  for (let j = 0; j < bLines.length; j++) {
    const s = bLines[j];
    let id = map.get(s);
    if (id === undefined) { id = next++; map.set(s, id); }
    bIds[j] = id;
  }
  const absent = next;
  const aIds = new Int32Array(aLines.length);
  for (let i = 0; i < aLines.length; i++) {
    const id = map.get(aLines[i]);
    aIds[i] = id === undefined ? absent : id;
  }
  return [aIds, bIds];
}

/**
 * The edit script of the middle slices as runs [{ kind, count }] in order.
 * A, B are the interned line ids of the slices (lengths N, M).
 * The forward search stores, per depth d, the furthest old position x reached on
 * each diagonal k (x - y = k), kept as x + 1 so 0 means unreachable; the
 * backtrack re-derives each step's move from the stored trace with the forward
 * rule (deletion when its resulting x is >= the insertion's), and undoes each
 * snake only as far as that move's resulting x, so it can never walk past the move.
 */
function editRuns(A, B) {
  const N = A.length;
  const M = B.length;
  if (N === 0 && M === 0) return [];

  const trace = [];
  // Depth 0: the snake from the start (empty here — the caller trimmed the
  // common prefix — but kept for the general shape).
  let x = 0;
  while (x < N && x < M && A[x] === B[x]) x++;
  const v0 = new Int32Array(1);
  v0[0] = x + 1;
  trace.push(v0);
  if (x === N && x === M) return [{ kind: KEEP, count: x }];

  let V = v0;
  let D = -1;
  let termK = 0;
  for (let d = 1; ; d++) {
    const cur = new Int32Array(2 * d + 1);
    for (let k = -d; k <= d; k += 2) {
      const idx = k + d;
      let xd = -1;
      let xi = -1;
      const pD = idx - 2; // diagonal k-1 at depth d-1; its stored value is the deletion's resulting x
      if (pD >= 0) {
        const s = V[pD];
        if (s > 0 && s - 1 < N) xd = s;
      }
      const pI = idx; // diagonal k+1 at depth d-1; its stored value minus 1 is the insertion's resulting x
      if (pI < V.length) {
        const s = V[pI];
        if (s > 0 && s - 1 - (k + 1) < M) xi = s - 1;
      }
      if (xd < 0 && xi < 0) continue;
      let xx = xd >= xi ? xd : xi;
      let yy = xx - k;
      while (xx < N && yy < M && A[xx] === B[yy]) { xx++; yy++; }
      cur[idx] = xx + 1;
      if (xx === N && yy === M) { D = d; termK = k; trace.push(cur); break; }
    }
    if (D >= 0) break;
    trace.push(cur);
    V = cur;
  }

  // Backtrack from (D, termK) at (N, M), collecting segments in reverse.
  const rev = [];
  x = N;
  let y = M;
  let k = termK;
  for (let dd = D; dd >= 1; dd--) {
    const Vp = trace[dd - 1];
    let xd = -1;
    let xi = -1;
    const pD = (k - 1) + (dd - 1);
    if (pD >= 0 && pD < Vp.length) {
      const s = Vp[pD];
      if (s > 0 && s - 1 < N) xd = s;
    }
    const pI = (k + 1) + (dd - 1);
    if (pI >= 0 && pI < Vp.length) {
      const s = Vp[pI];
      if (s > 0 && s - 1 - (k + 1) < M) xi = s - 1;
    }
    const xe = xd >= xi ? xd : xi;
    if (xe < 0) throw new Error('diff: backtrack found no move');
    let keep = 0;
    while (x > xe) { x--; y--; keep++; }
    if (keep > 0) rev.push([KEEP, keep]);
    if (xd >= xi) {
      rev.push([DELETE, 1]);
      k = k - 1;
      x = xe - 1;
    } else {
      rev.push([INSERT, 1]);
      k = k + 1;
      x = xe;
    }
  }
  if (x > 0) rev.push([KEEP, x]);

  // Reverse and merge neighbouring runs of one kind.
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const [kind, count] = rev[i];
    const last = runs.length > 0 ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** A patch line: its op, the line, a newline, and "%" on a line of its own when the line had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  const [A, B] = intern(a, b);
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const mid = editRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix));
  for (let i = 0; i < mid.length; i++) runs.push(mid[i]);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let r = 0; r < runs.length; r++) {
    const run = runs[r];
    if (run.kind === KEEP) {
      o += run.count;
      p += run.count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (run.kind === DELETE) {
      c.dels += run.count;
      o += run.count;
      deleted += run.count;
    } else {
      c.ins += run.count;
      p += run.count;
      inserted += run.count;
    }
  }

  // The hunks: change runs at most 6 kept lines apart share one.
  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 6) h.push(c);
    else hunks.push([c]);
  }

  const out = ['makefun-diff/1 old=' + n + ' new=' + m + ' hunks=' + hunks.length + ' deleted=' + deleted + ' inserted=' + inserted + '\n'];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = first.o - 3 > 0 ? first.o - 3 : 0;
    const newStart = first.p - (first.o - oldStart);
    const after = n - (last.o + last.dels) < 3 ? n - (last.o + last.dels) : 3;
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push('@ ' + (oldStart + 1) + ' ' + (oldEnd - oldStart) + ' ' + (newStart + 1) + ' ' + (newEnd - newStart) + '\n');
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
