// Rubik's Cube solver — Kociemba two-phase method, written from scratch.
//
// One program answers all 10 instances of a set: it reads
//   <MAKEFUN_INPUT_DIR>/<id>/cube.txt   (54-char Kociemba facelet string)
// and writes
//   <MAKEFUN_OUTPUT_DIR>/<id>/solution.txt  (space-separated moves, half-turn metric)
//
// Method (the published Kociemba two-phase algorithm, re-implemented here):
//   Phase 1 reaches the subgroup H (all corners/edges oriented, slice edges in
//   the slice) using the twist / flip / slice coordinates with BFS pruning
//   tables, including a joint (twist, flip) table.
//   Phase 2 solves inside H using the corner/edge permutation coordinates
//   (urfToDlf, urToDf) plus slice permutation and parity, again with BFS
//   pruning tables. The search is a deterministic IDA* over a fixed node
//   budget — the wall clock is never consulted, so two runs are identical.
//   Each cube is tried from 24 viewpoints (6 whole-cube orientations x
//   cube/inverse x normal/mirror); every candidate solution is verified
//   against the original cube before it can win, and adjacent same-face
//   moves are merged at the phase junction.
// No dependencies, Node 22, stdlib only.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces U, R, F, D, L, B. A move number is face*3 + power, power 0 = quarter
// turn clockwise as seen looking at the face, 1 = half turn, 2 = counter-
// clockwise quarter turn. 18 moves in the half-turn metric.
const FACES = 'URFDLB';
const MOVE_NAME = (m: number): string =>
  FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB, DR,
// DF, DL, DB, FR, FL, BL, BR. The six face turns as cubie permutations and
// orientation deltas (the kit's definition of the cube: a face turn cycles
// four corners and four edges; F and B turns also flip edges).
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7,
  FR = 8, FL = 9, BL = 10, BR = 11;
const BASIC: { cp: number[]; co: number[]; ep: number[]; eo: number[] }[] = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// A cubie state: cp/co (8 corners), ep/eo (12 edges). Kept as plain arrays so
// the table builders and the search can share scratch space.
type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const solvedCubie = (): Cubie => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});
const cloneCubie = (c: Cubie): Cubie => ({ cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() });

// Apply move m to cubie c in place. new cp[to] = cp[move.cp[to]]: the cubie
// now at `to` is the one the move brought from move.cp[to].
function applyMove(c: Cubie, m: number): void {
  const f = BASIC[(m / 3) | 0];
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) {
    const cp = c.cp, co = c.co, ep = c.ep, eo = c.eo;
    const ncp = new Array<number>(8), nco = new Array<number>(8);
    const nep = new Array<number>(12), neo = new Array<number>(12);
    for (let to = 0; to < 8; to++) {
      const from = f.cp[to];
      ncp[to] = cp[from];
      nco[to] = (co[from] + f.co[to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      const from = f.ep[to];
      nep[to] = ep[from];
      neo[to] = (eo[from] + f.eo[to]) % 2;
    }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
}

// Compose cubies: out = A o B (apply B, then A), in the same convention as
// applyMove above: out.cp[to] = A.cp[B.cp[to]].
function composeCubie(A: Cubie, B: Cubie): Cubie {
  const cp = new Array<number>(8), co = new Array<number>(8);
  const ep = new Array<number>(12), eo = new Array<number>(12);
  for (let to = 0; to < 8; to++) {
    const from = B.cp[to];
    cp[to] = A.cp[from];
    co[to] = (A.co[from] + B.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = B.ep[to];
    ep[to] = A.ep[from];
    eo[to] = (A.eo[from] + B.eo[to]) % 2;
  }
  return { cp, co, ep, eo };
}

// Inverse cubie: the cubie at position i with orientation o moves back.
function invertCubie(c: Cubie): Cubie {
  const cp = new Array<number>(8), co = new Array<number>(8);
  const ep = new Array<number>(12), eo = new Array<number>(12);
  for (let i = 0; i < 8; i++) {
    cp[c.cp[i]] = i;
    co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[c.ep[i]] = i;
    eo[c.ep[i]] = c.eo[i];
  }
  return { cp, co, ep, eo };
}

function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// The cubie of a single move (applying it to the solved cube).
const MOVE_CUBIE: Cubie[] = [];
for (let m = 0; m < 18; m++) {
  const c = solvedCubie();
  applyMove(c, m);
  MOVE_CUBIE.push(c);
}
function sameCubie(a: Cubie, b: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
  return true;
}
// The move whose cubie equals c (c must be one of the 18 moves).
function cubieToMove(c: Cubie): number {
  for (let m = 0; m < 18; m++) if (sameCubie(c, MOVE_CUBIE[m])) return m;
  return -1;
}

// ------------------------------------------------------- facelet conversion
// Facelet index = face*9 + row*3 + col, faces U,R,F,D,L,B, rows/cols read as
// the face is seen from outside with U up (F at the bottom of U's picture,
// F at the top of D's). Corner/edge facelet triples/pairs in cubie order.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The cubie a 54-char facelet string names, or null when it names no cube.
function fromFacelets(s: string): Cubie | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCubie();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ------------------------------------------------------------ combinatorics
// Small binomials C(n,k), 0 <= n <= 12, via Pascal's triangle.
const CNK: number[][] = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array<number>(13).fill(0));
  for (let k = 0; k <= n; k++) CNK[n][k] = k === 0 || k === n ? 1 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const cnk = (n: number, k: number): number => (n < 0 || k < 0 || k > n ? 0 : CNK[n][k]);

// Rank of a sorted ascending choice of k positions out of n (0-based):
// rank = sum_j C(pos[j], j+1). The solved slice (positions 8,9,10,11) ranks 494.
function comboRank(pos: number[]): number {
  let r = 0;
  for (let j = 0; j < pos.length; j++) r += cnk(pos[j], j + 1);
  return r;
}
// Inverse: the k positions with the given rank.
function comboUnrank(rank: number, k: number, n: number): number[] {
  const pos = new Array<number>(k);
  for (let j = k - 1; j >= 0; j--) {
    let p = j;
    while (p + 1 < n && cnk(p + 1, j + 1) <= rank) p++;
    pos[j] = p;
    rank -= cnk(p, j + 1);
  }
  return pos;
}

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
// Lehmer rank of a permutation of 0..k-1.
function permRank(a: number[]): number {
  const k = a.length;
  let r = 0;
  for (let i = 0; i < k; i++) {
    let smaller = 0;
    for (let j = i + 1; j < k; j++) if (a[j] < a[i]) smaller++;
    r += smaller * FACT[k - 1 - i];
  }
  return r;
}
// Inverse: the permutation of 0..k-1 with the given rank.
function permUnrank(rank: number, k: number): number[] {
  const avail = new Array<number>(k);
  for (let i = 0; i < k; i++) avail[i] = i;
  const out = new Array<number>(k);
  for (let i = 0; i < k; i++) {
    const f = FACT[k - 1 - i];
    const q = (rank / f) | 0;
    rank -= q * f;
    out[i] = avail[q];
    avail.splice(q, 1);
  }
  return out;
}

// --------------------------------------------------------------- coordinates
// twist 0..2186: base-3 digits of co[0..6] (co[7] follows from sum = 0 mod 3).
function twistOf(co: number[]): number {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function twistToCo(t: number): number[] {
  const co = new Array<number>(8).fill(0);
  let sum = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = t % 3;
    sum += co[i];
    t = (t / 3) | 0;
  }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
// flip 0..2047: bits of eo[0..10] (eo[11] follows from even parity).
function flipOf(eo: number[]): number {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
function flipToEo(f: number): number[] {
  const eo = new Array<number>(12).fill(0);
  let sum = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = f & 1;
    sum += eo[i];
    f >>= 1;
  }
  eo[11] = sum % 2;
  return eo;
}
// slice 0..11879: combo rank of the 4 slice-edge positions (FR,FL,BL,BR are
// edges 8..11) times 24 plus the Lehmer rank of their order. The solved
// slice (positions 8,9,10,11, in order) is 494*24 = 11856.
function sliceOf(ep: number[]): number {
  const pos: number[] = [];
  const vals: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) {
    pos.push(i);
    vals.push(ep[i] - 8);
  }
  return comboRank(pos) * 24 + permRank(vals);
}
function sliceToEp(s: number): number[] {
  const combo = (s / 24) | 0;
  const perm = permUnrank(s % 24, 4);
  const pos = comboUnrank(combo, 4, 12);
  const ep = new Array<number>(12).fill(-1);
  for (let j = 0; j < 4; j++) ep[pos[j]] = perm[j] + 8;
  let v = 0;
  for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = v++;
  return ep;
}
// The combination part of a slice coordinate (0..494); 494 means the slice
// edges sit in the slice positions, i.e. the cube is in H (with twist=flip=0).
const sliceCombo = (s: number): number => (s / 24) | 0;
const slicePerm = (s: number): number => s % 24;

// urfToDlf 0..20159: combo rank of the positions of the 6 corners URF..DLF
// (values 0..5) among the 8 corner positions, times 720, plus the Lehmer
// rank of their order. Solved = 0.
function urfToDlfOf(cp: number[]): number {
  const pos: number[] = [];
  const vals: number[] = [];
  for (let i = 0; i < 8; i++) if (cp[i] <= 5) {
    pos.push(i);
    vals.push(cp[i]);
  }
  return comboRank(pos) * 720 + permRank(vals);
}
function urfToDlfToCp(u: number): number[] {
  const combo = (u / 720) | 0;
  const perm = permUnrank(u % 720, 6);
  const pos = comboUnrank(combo, 6, 8);
  const cp = new Array<number>(8).fill(-1);
  for (let j = 0; j < 6; j++) cp[pos[j]] = perm[j];
  let v = 6;
  for (let i = 0; i < 8; i++) if (cp[i] < 0) cp[i] = v++;
  return cp;
}
// urToDf 0..20159 (valid only inside H): combo rank of the positions of the
// 6 edges UR..DF (values 0..5) among the 8 non-slice positions, times 720,
// plus the Lehmer rank of their order. Solved = 0.
function urToDfOf(ep: number[]): number {
  const pos: number[] = [];
  const vals: number[] = [];
  for (let i = 0; i < 8; i++) if (ep[i] <= 5) {
    pos.push(i);
    vals.push(ep[i]);
  }
  return comboRank(pos) * 720 + permRank(vals);
}
function urToDfToEp(u: number): number[] {
  const combo = (u / 720) | 0;
  const perm = permUnrank(u % 720, 6);
  const pos = comboUnrank(combo, 6, 8);
  const ep = new Array<number>(12).fill(-1);
  for (let j = 0; j < 6; j++) ep[pos[j]] = perm[j];
  let v = 6;
  for (let i = 0; i < 8; i++) if (ep[i] < 0) ep[i] = v++;
  for (let i = 8; i < 12; i++) ep[i] = i;
  return ep;
}
// Corner parity (equals edge parity on every valid cube): inversions mod 2.
function parityOf(cp: number[]): number {
  let inv = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cp[i] > cp[j]) inv ^= 1;
  return inv;
}

// ------------------------------------------------------------- move tables
// Phase-2 moves only: U, U2, U', D, D2, D', R2, L2, F2, B2.
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
// A quarter turn flips corner/edge parity; a half turn does not.
const parityFlip = (m: number): number => (m % 3 === 1 ? 0 : 1);

// Each table is built by decoding a coordinate value into a cubie, applying
// a move, and re-encoding. The encoding is a bijection, so the transition a
// move induces on a coordinate depends only on that coordinate and the move.
function buildMoveTables() {
  const twistMove = new Uint16Array(2187 * 18);
  const flipMove = new Uint16Array(2048 * 18);
  const sliceMove = new Uint16Array(11880 * 18);
  const urfMove = new Uint16Array(20160 * 18);
  const urdMove = new Uint16Array(20160 * 10);
  {
    const c = solvedCubie();
    for (let t = 0; t < 2187; t++) {
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7];
      c.co = twistToCo(t);
      for (let m = 0; m < 18; m++) {
        const d = cloneCubie(c);
        applyMove(d, m);
        twistMove[t * 18 + m] = twistOf(d.co);
      }
    }
    for (let f = 0; f < 2048; f++) {
      c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
      c.eo = flipToEo(f);
      for (let m = 0; m < 18; m++) {
        const d = cloneCubie(c);
        applyMove(d, m);
        flipMove[f * 18 + m] = flipOf(d.eo);
      }
    }
    for (let s = 0; s < 11880; s++) {
      c.ep = sliceToEp(s);
      c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      for (let m = 0; m < 18; m++) {
        const d = cloneCubie(c);
        applyMove(d, m);
        sliceMove[s * 18 + m] = sliceOf(d.ep);
      }
    }
    for (let u = 0; u < 20160; u++) {
      c.cp = urfToDlfToCp(u);
      c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      for (let m = 0; m < 18; m++) {
        const d = cloneCubie(c);
        applyMove(d, m);
        urfMove[u * 18 + m] = urfToDlfOf(d.cp);
      }
    }
    for (let u = 0; u < 20160; u++) {
      c.ep = urToDfToEp(u);
      c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      for (let j = 0; j < 10; j++) {
        const d = cloneCubie(c);
        applyMove(d, P2MOVES[j]);
        urdMove[u * 10 + j] = urToDfOf(d.ep);
      }
    }
  }
  // Slice-combination transitions (the set of slice-edge positions after a
  // move depends only on the set before it): read off the perm-0 row.
  const sliceComboMove = new Uint16Array(495 * 18);
  for (let sc = 0; sc < 495; sc++) {
    for (let m = 0; m < 18; m++) sliceComboMove[sc * 18 + m] = (sliceMove[sc * 24 * 18 + m] / 24) | 0;
  }
  // Slice-permutation transitions inside H (combo fixed at 494).
  const slicePermMove = new Uint8Array(24 * 10);
  for (let sp = 0; sp < 24; sp++) {
    for (let j = 0; j < 10; j++) slicePermMove[sp * 10 + j] = sliceMove[(494 * 24 + sp) * 18 + P2MOVES[j]] % 24;
  }
  return { twistMove, flipMove, sliceMove, urfMove, urdMove, sliceComboMove, slicePermMove };
}

// ---------------------------------------------------------- pruning tables
// Breadth-first search over a coordinate projection from the solved state.
// depth[i] = exact distance in the projection (a lower bound on the true
// distance, hence an admissible heuristic). -1 = never reached.
function buildPruning(size: number, start: number, neighbors: (s: number, out: Int32Array) => number): Int8Array {
  const depth = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  const out = new Int32Array(18);
  depth[start] = 0;
  queue[0] = start;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = depth[s];
    const n = neighbors(s, out);
    for (let i = 0; i < n; i++) {
      const ns = out[i];
      if (depth[ns] < 0) {
        depth[ns] = d + 1;
        queue[tail++] = ns;
      }
    }
  }
  return depth;
}

function buildPruningTables(T: ReturnType<typeof buildMoveTables>) {
  const { twistMove, flipMove, sliceComboMove, urfMove, urdMove, slicePermMove } = T;
  // (twist, sliceCombo): solved twist 0, solved combo 494.
  const prunTwistSlice = buildPruning(2187 * 495, 494, (s, out) => {
    const tw = (s / 495) | 0, sc = s % 495;
    for (let m = 0; m < 18; m++) out[m] = twistMove[tw * 18 + m] * 495 + sliceComboMove[sc * 18 + m];
    return 18;
  });
  // (flip, sliceCombo).
  const prunFlipSlice = buildPruning(2048 * 495, 494, (s, out) => {
    const fl = (s / 495) | 0, sc = s % 495;
    for (let m = 0; m < 18; m++) out[m] = flipMove[fl * 18 + m] * 495 + sliceComboMove[sc * 18 + m];
    return 18;
  });
  // Joint (twist, flip): strictly stronger than either alone.
  const prunTwistFlip = buildPruning(2187 * 2048, 0, (s, out) => {
    const tw = (s / 2048) | 0, fl = s & 2047;
    for (let m = 0; m < 18; m++) out[m] = twistMove[tw * 18 + m] * 2048 + flipMove[fl * 18 + m];
    return 18;
  });
  // Phase 2: (slicePerm, urfToDlf, parity) and (slicePerm, urToDf, parity),
  // BFS over the 10 phase-2 moves only. Index (sp*20160 + u)*2 + parity.
  const prunSpUrf = buildPruning(24 * 20160 * 2, 0, (s, out) => {
    const sp = (s / (20160 * 2)) | 0, rest = s % (20160 * 2);
    const urf = (rest / 2) | 0, par = rest & 1;
    for (let j = 0; j < 10; j++) {
      const m = P2MOVES[j];
      out[j] = (slicePermMove[sp * 10 + j] * 20160 + urfMove[urf * 18 + m]) * 2 + (par ^ parityFlip(m));
    }
    return 10;
  });
  const prunSpUrd = buildPruning(24 * 20160 * 2, 0, (s, out) => {
    const sp = (s / (20160 * 2)) | 0, rest = s % (20160 * 2);
    const urd = (rest / 2) | 0, par = rest & 1;
    for (let j = 0; j < 10; j++) {
      const m = P2MOVES[j];
      out[j] = (slicePermMove[sp * 10 + j] * 20160 + urdMove[urd * 10 + j]) * 2 + (par ^ parityFlip(m));
    }
    return 10;
  });
  return { prunTwistSlice, prunFlipSlice, prunTwistFlip, prunSpUrf, prunSpUrd };
}

// ------------------------------------------------------- 3D facelet geometry
// Each facelet has a 3D position and an outward normal (x = right, y = up,
// z = front). Facelet index = face*9 + row*3 + col, seen from outside, U up:
//   U: (c-1, 1, r-1)   R: (1, 1-r, 1-c)   F: (c-1, 1-r, 1)
//   D: (c-1, -1, 1-r)  L: (-1, 1-r, c-1)  B: (1-c, 1-r, -1)
function faceletGeometry(): { pos: number[][]; nrm: number[][] } {
  const pos: number[][] = [];
  const nrm: number[][] = [];
  for (let face = 0; face < 6; face++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        let p: number[], n: number[];
        if (face === 0) { p = [c - 1, 1, r - 1]; n = [0, 1, 0]; }
        else if (face === 1) { p = [1, 1 - r, 1 - c]; n = [1, 0, 0]; }
        else if (face === 2) { p = [c - 1, 1 - r, 1]; n = [0, 0, 1]; }
        else if (face === 3) { p = [c - 1, -1, 1 - r]; n = [0, -1, 0]; }
        else if (face === 4) { p = [-1, 1 - r, c - 1]; n = [-1, 0, 0]; }
        else { p = [1 - c, 1 - r, -1]; n = [0, 0, -1]; }
        pos.push(p);
        nrm.push(n);
      }
    }
  }
  return { pos, nrm };
}
const GEOM = faceletGeometry();
// The facelet permutation of a 3D point map f: the sticker at facelet i
// (position p, normal n) moves to the facelet with position f(p), normal f(n).
function faceletPerm(f: (v: number[]) => number[]): number[] {
  const { pos, nrm } = GEOM;
  const key = (p: number[], n: number[]): string => p.join(',') + '|' + n.join(',');
  const byKey = new Map<string, number>();
  for (let i = 0; i < 54; i++) byKey.set(key(pos[i], nrm[i]), i);
  const perm = new Array<number>(54);
  for (let i = 0; i < 54; i++) {
    const j = byKey.get(key(f(pos[i]), f(nrm[i])));
    if (j === undefined) throw new Error('geometry broken');
    perm[i] = j;
  }
  return perm;
}
// Apply a facelet permutation to a facelet string: new[perm[i]] = old[i].
function permuteFacelets(s: string, perm: number[]): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = s[i];
  return out.join('');
}
// The cubie a facelet string names, ignoring the centres (they are not
// tracked by the cubie model). Used for rotation operators, whose centres
// move; fromFacelets would reject those strings.
function cubieFromFaceletsLoose(s: string): Cubie | null {
  const c = solvedCubie();
  for (let i = 0; i < 8; i++) {
    const t = [s[CORNER_FACELET[i][0]], s[CORNER_FACELET[i][1]], s[CORNER_FACELET[i][2]]];
    // The U/D-coloured facelet fixes the orientation. The piece is the one
    // whose three colours match as a set: a mirror reverses the cyclic order
    // of the colours around a corner, so shift-matching would fail on it.
    let ori = 0;
    while (ori < 3 && t[ori] !== 'U' && t[ori] !== 'D') ori++;
    if (ori === 3) return null;
    const setKey = [t[0], t[1], t[2]].sort().join('');
    let found = -1;
    for (let j = 0; j < 8; j++) {
      if (CORNER_COLOR[j].split('').sort().join('') === setKey) { found = j; break; }
    }
    if (found < 0) return null;
    c.cp[i] = found;
    c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let found = -1, o = 0;
    for (let j = 0; j < 12; j++) {
      if (EDGE_COLOR[j][0] === a && EDGE_COLOR[j][1] === b) { found = j; o = 0; break; }
      if (EDGE_COLOR[j][0] === b && EDGE_COLOR[j][1] === a) { found = j; o = 1; break; }
    }
    if (found < 0) return null;
    c.ep[i] = found;
    c.eo[i] = o;
  }
  return c;
}

// ------------------------------------------------------- whole-cube rotations
// A whole-cube rotation is NOT a composition of face moves (face moves fix
// the centres; a rotation moves them, and its corner/edge action even has
// mismatched parity). So rotations are built from 3D geometry: rotate the
// solved cube's stickers and read the cubie off the result. Right-hand-rule
// quarter turns about each axis.
const SOLVED_FACELETS = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
function rotationCubie(f: (v: number[]) => number[]): Cubie {
  const rotated = permuteFacelets(SOLVED_FACELETS, faceletPerm(f));
  const r = cubieFromFaceletsLoose(rotated);
  if (r === null) throw new Error('rotation geometry broken');
  return r;
}
const ROT_X = rotationCubie((v) => [v[0], -v[2], v[1]]); // about +x (U->F)
const ROT_Z = rotationCubie((v) => [-v[1], v[0], v[2]]); // about +z (R->U)
// The six orientations that put each face on top: identity, the three powers
// of the x-rotation, and the two non-trivial powers of the z-rotation.
const ORIENTATIONS: Cubie[] = (() => {
  const x2 = composeCubie(ROT_X, ROT_X);
  const x3 = composeCubie(x2, ROT_X);
  const z2 = composeCubie(ROT_Z, ROT_Z);
  const z3 = composeCubie(z2, ROT_Z);
  return [solvedCubie(), ROT_X, x2, x3, ROT_Z, z3];
})();

// For a rotation R, the move a solution move maps to when the cube is
// conjugated by R: conj(m) = R^-1 o m o R, a single face move (rotations
// preserve turn direction). Computed by cubie composition, not by geometry.
function conjugatedMoves(R: Cubie): number[] {
  const Ri = invertCubie(R);
  const out = new Array<number>(18);
  for (let m = 0; m < 18; m++) {
    const conj = composeCubie(composeCubie(Ri, MOVE_CUBIE[m]), R);
    const found = cubieToMove(conj);
    if (found < 0) throw new Error('rotation conjugation is not a move');
    out[m] = found;
  }
  return out;
}
const ORIENTATION_CONJ: number[][] = ORIENTATIONS.map(conjugatedMoves);

// ------------------------------------------------------------------- mirror
// Mirror the cube across the x=0 plane (L <-> R). A reflection is not a
// cubie: it reverses the cyclic order of the colours around a corner, which
// the (cp, co) representation cannot capture, so no cubie operator can stand
// for it. The mirrored STATE is the conjugation M o C o M^-1, and its
// facelet string follows from the sticker permutation: permute the stickers
// by the mirror, then relabel every colour by the mirror's face map (R<->L).
// (Permuting alone would give the facelets of M o C, whose centres swap and
// whose corner colour order reverses — not a cube state at all.)
const MIRROR_PERM: number[] = faceletPerm((v) => [-v[0], v[1], v[2]]);
const MIRROR_FACE = [0, 4, 2, 3, 1, 5]; // U,R,F,D,L,B -> U,L,F,D,R,B
function mirrorFacelets(s: string): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) {
    const c = s[MIRROR_PERM[i]];
    out[i] = FACES[MIRROR_FACE[FACES.indexOf(c)]];
  }
  return out.join('');
}
// The mirror image of a cube state (a valid state: conjugation by a
// reflection maps the cube group to itself).
function mirrorCubie(c: Cubie): Cubie {
  const m = fromFacelets(mirrorFacelets(toFacelets(c)));
  if (m === null) throw new Error('mirror state broken');
  return m;
}
// A move conjugated by the mirror: mirror the move's cubie and read the
// move back. (Faces R<->L swap and the turn direction flips, as a reflection
// must; this is computed, not assumed.)
const MIRROR_CONJ: number[] = (() => {
  const out = new Array<number>(18);
  for (let m = 0; m < 18; m++) {
    const found = cubieToMove(mirrorCubie(MOVE_CUBIE[m]));
    if (found < 0) throw new Error('mirror conjugation is not a move');
    out[m] = found;
  }
  return out;
})();
function mirrorMove(m: number): number {
  return MIRROR_CONJ[m];
}

// ------------------------------------------------------------- the search
// Deterministic budgets: a fixed node count per attempt and a fixed node
// count for the whole run. The wall clock is never read, so two runs on the
// same input write identical bytes.
const ATTEMPT_NODES = 10000000;
const GLOBAL_NODES = 400000000;
const MAX_DEPTH = 24;
const LAST_RESORT_NODES = 3000000;
// A single H-state's phase-2 search may not eat the whole attempt: abandon
// it after this many nodes and move on to the next H-state.
const P2_NODE_CAP = 200000;

type MoveTables = ReturnType<typeof buildMoveTables>;
type PruningTables = ReturnType<typeof buildPruningTables>;

type Ctx = {
  T: MoveTables;
  P: PruningTables;
  nodes: number; // global node counter (whole run)
  globalLimit: number;
  attemptStart: number; // nodes value when the current attempt began
  attemptLimit: number;
  attemptAborted: boolean;
  p2found: boolean; // the current phase-2 call recorded a solution
  p2NodeCap: number; // absolute node count where this H-state's search stops (0 = none)
  p2CapHit: boolean; // the per-H-state cap above was hit
  orig: Cubie; // the cube being solved (original orientation)
  mapBack: (moves: number[]) => number[]; // attempt moves -> original moves
  best: number[] | null; // best verified solution for the current cube
  bestLen: number;
};

const invertMove = (m: number): number => {
  const face = (m / 3) | 0;
  const power = m % 3;
  return face * 3 + (power === 1 ? 1 : 2 - power);
};

// Facelet string of a cubie (centres are fixed by face).
function toFacelets(c: Cubie): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  }
  return out.join('');
}

// Merge adjacent same-face moves to fixpoint (R R2 -> R', R R' -> nothing).
// The two phases are searched separately, so the phase-1/phase-2 junction
// is never checked for same-face adjacency without this.
function junctionMerge(moves: number[]): number[] {
  let cur = moves.slice();
  for (;;) {
    let changed = false;
    const out: number[] = [];
    for (let i = 0; i < cur.length; i++) {
      const m = cur[i];
      if (out.length > 0 && ((out[out.length - 1] / 3) | 0) === ((m / 3) | 0)) {
        const prev = out.pop() as number;
        const av = prev % 3 === 0 ? 1 : prev % 3 === 1 ? 2 : 3;
        const bv = m % 3 === 0 ? 1 : m % 3 === 1 ? 2 : 3;
        const sum = (av + bv) % 4;
        if (sum !== 0) out.push(((prev / 3) | 0) * 3 + (sum === 1 ? 0 : sum === 2 ? 1 : 2));
        changed = true;
      } else {
        out.push(m);
      }
    }
    cur = out;
    if (!changed) return cur;
  }
}

// One search node spent. Returns false when a budget is exhausted.
function tick(ctx: Ctx): boolean {
  ctx.nodes++;
  if (ctx.nodes - ctx.attemptStart > ctx.attemptLimit || ctx.nodes > ctx.globalLimit) {
    ctx.attemptAborted = true;
    return false;
  }
  if (ctx.p2NodeCap > 0 && ctx.nodes > ctx.p2NodeCap) {
    ctx.p2CapHit = true;
    return false;
  }
  return true;
}

// Phase-1 heuristic: distance to H, the max of the three projections.
// (An unreachable projection state can only come from a bug; treat it as 0,
// which weakens pruning but never breaks admissibility.)
function h1(ctx: Ctx, tw: number, fl: number, sl: number): number {
  const sc = (sl / 24) | 0;
  let h = ctx.P.prunTwistFlip[tw * 2048 + fl];
  if (h < 0) h = 0;
  const a = ctx.P.prunTwistSlice[tw * 495 + sc];
  if (a > h) h = a < 0 ? h : a;
  const b = ctx.P.prunFlipSlice[fl * 495 + sc];
  if (b > h) h = b < 0 ? h : b;
  return h;
}

// Phase-2 heuristic: distance to solved inside H, the max of the two tables.
function h2(ctx: Ctx, sp: number, urf: number, urd: number, par: number): number {
  let h = ctx.P.prunSpUrf[(sp * 20160 + urf) * 2 + par];
  if (h < 0) h = 0;
  const b = ctx.P.prunSpUrd[(sp * 20160 + urd) * 2 + par];
  const bb = b < 0 ? 0 : b;
  if (bb > h) h = bb;
  return h;
}

// Record a candidate: map it back to the original cube, merge the junction,
// verify it against the original cube, and keep it if it is the shortest.
function recordSolution(ctx: Ctx, seq1: number[], seq2: number[]): void {
  let moves = ctx.mapBack(seq1.concat(seq2));
  moves = junctionMerge(moves);
  const test = cloneCubie(ctx.orig);
  for (const m of moves) applyMove(test, m);
  if (!isSolved(test)) return; // a transform bug can only waste time, never emit
  if (moves.length < ctx.bestLen) {
    ctx.bestLen = moves.length;
    ctx.best = moves;
    ctx.p2found = true;
  }
}

// Phase 2: depth-first search inside H with the 10 phase-2 moves, bounded by
// a fixed limit. Records the first solution found and unwinds.
function dfs2(ctx: Ctx, urf: number, urd: number, sp: number, par: number,
  depthLeft: number, lastFace: number, seq1: number[], seq2: number[]): void {
  if (ctx.p2found || ctx.attemptAborted || ctx.p2CapHit) return;
  if (!tick(ctx)) return;
  const h = h2(ctx, sp, urf, urd, par);
  if (h > depthLeft) return;
  if (seq1.length + seq2.length + h >= ctx.bestLen) return;
  if (urf === 0 && urd === 0 && sp === 0) {
    recordSolution(ctx, seq1, seq2);
    return;
  }
  if (depthLeft === 0) return;
  const { urfMove, urdMove, slicePermMove } = ctx.T;
  for (let j = 0; j < 10; j++) {
    const m = P2MOVES[j];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    seq2.push(m);
    dfs2(ctx,
      urfMove[urf * 18 + m],
      urdMove[urd * 10 + j],
      slicePermMove[sp * 10 + j],
      par ^ parityFlip(m),
      depthLeft - 1, face, seq1, seq2);
    seq2.pop();
    if (ctx.p2found || ctx.attemptAborted || ctx.p2CapHit) return;
  }
}

// Solve one H-state: iterative deepening on the phase-2 limit, from the
// heuristic lower bound up to maxLimit2. Returns true when a solution was
// recorded (which can only improve the attempt's best). A single H-state
// gets at most P2_NODE_CAP nodes: a bad H-state must not eat the attempt.
function solvePhase2(ctx: Ctx, urf: number, urd: number, sp: number, par: number,
  lastFace: number, seq1: number[], maxLimit2: number): boolean {
  const h = h2(ctx, sp, urf, urd, par);
  ctx.p2NodeCap = ctx.nodes + P2_NODE_CAP;
  ctx.p2CapHit = false;
  try {
    for (let L = h; L <= maxLimit2; L++) {
      ctx.p2found = false;
      dfs2(ctx, urf, urd, sp, par, L, lastFace, seq1, []);
      if (ctx.p2found) return true;
      if (ctx.attemptAborted || ctx.p2CapHit) return false;
    }
    return false;
  } finally {
    ctx.p2NodeCap = 0;
    ctx.p2CapHit = false;
  }
}

// Phase 1: depth-first search to the subgroup H, bounded by its own depth
// d1 — never by the total depth. Bounding phase 1 by the total lets it
// wander far past the subgroup with huge slack, and its tree grows ~10x
// per unit of slack. At H-states reached at exactly depth d1, phase 2 is
// tried; H-states reached earlier were handled when the phase-1 depth was
// smaller, so intermediate H-states are left alone here.
function dfs1(ctx: Ctx, target: Cubie, tw: number, fl: number, sl: number,
  depthLeft: number, lastFace: number, seq1: number[], d1: number): void {
  if (ctx.attemptAborted) return;
  if (!tick(ctx)) return;
  const h = h1(ctx, tw, fl, sl);
  if (h > depthLeft) return;
  if (seq1.length + h >= ctx.bestLen) return;
  if (depthLeft === 0) {
    if (tw === 0 && fl === 0 && sliceCombo(sl) === 494) {
      // In H: replay the phase-1 moves to get the H-state cubie, then phase 2.
      const hc = cloneCubie(target);
      for (const m of seq1) applyMove(hc, m);
      const maxL2 = ctx.bestLen === Infinity ? MAX_DEPTH - d1 : ctx.bestLen - 1 - d1;
      if (maxL2 >= 0) {
        solvePhase2(ctx,
          urfToDlfOf(hc.cp), urToDfOf(hc.ep), slicePerm(sliceOf(hc.ep)), parityOf(hc.cp),
          lastFace, seq1, maxL2);
      }
    }
    return;
  }
  const { twistMove, flipMove, sliceMove } = ctx.T;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    seq1.push(m);
    dfs1(ctx, target,
      twistMove[tw * 18 + m],
      flipMove[fl * 18 + m],
      sliceMove[sl * 18 + m],
      depthLeft - 1, face, seq1, d1);
    seq1.pop();
    if (ctx.attemptAborted) return;
  }
}

// One attempt: iterate the phase-1 depth from its lower bound upward, with
// only a small slack over the minimum — the phase-1 tree grows ~10x per
// unit of slack, so a long phase 1 is never worth its search cost.
const PHASE1_SLACK = 3;
const PHASE1_ABS_CAP = 13;

function runAttempt(ctx: Ctx, target: Cubie, attemptLimit: number): void {
  ctx.attemptStart = ctx.nodes;
  ctx.attemptLimit = attemptLimit;
  ctx.attemptAborted = false;
  const tw0 = twistOf(target.co);
  const fl0 = flipOf(target.eo);
  const sl0 = sliceOf(target.ep);
  const lb1 = h1(ctx, tw0, fl0, sl0);
  const d1cap = Math.min(lb1 + PHASE1_SLACK, PHASE1_ABS_CAP);
  for (let d1 = lb1; d1 <= d1cap; d1++) {
    if (ctx.attemptAborted) break;
    if (d1 >= ctx.bestLen) break; // phase 1 alone already cannot beat the best
    dfs1(ctx, target, tw0, fl0, sl0, d1, -1, [], d1);
  }
}

// Attempt idx (0..23) = orientation (6) x inverse (2) x mirror (2).
// The transform is undone in reverse order when a solution is mapped back.
function attemptTarget(orig: Cubie, mirrored: Cubie, idx: number): { target: Cubie; mapBack: (moves: number[]) => number[] } {
  const oi = (idx / 4) | 0;
  const inv = (((idx / 2) | 0) % 2) === 1;
  const mir = idx % 2 === 1;
  let target = mir ? mirrored : orig;
  if (inv) target = invertCubie(target);
  if (oi > 0) {
    const R = ORIENTATIONS[oi];
    target = composeCubie(composeCubie(R, target), invertCubie(R));
  }
  const mapBack = (moves: number[]): number[] => {
    let out = moves;
    if (oi > 0) {
      const conj = ORIENTATION_CONJ[oi];
      out = out.map((m) => conj[m]);
    }
    if (inv) {
      out = out.slice().reverse().map(invertMove);
    }
    if (mir) out = out.map(mirrorMove);
    return out;
  };
  return { target, mapBack };
}

// ------------------------------------------------------------- driver
type CubeJob = {
  id: string;
  facelets: string;
  orig: Cubie;
  mirrored: Cubie;
  best: number[] | null;
  bestLen: number;
};

function main(): void {
  const T = buildMoveTables();
  const P = buildPruningTables(T);
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const jobs: CubeJob[] = [];
  for (const id of ids) {
    const facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
    const orig = fromFacelets(facelets);
    if (orig === null) throw new Error('unparsable cube: ' + id);
    const mirrored = mirrorCubie(orig);
    jobs.push({ id, facelets, orig, mirrored, best: null, bestLen: Infinity });
  }
  const ctx: Ctx = {
    T, P,
    nodes: 0, globalLimit: GLOBAL_NODES,
    attemptStart: 0, attemptLimit: ATTEMPT_NODES, attemptAborted: false,
    p2found: false, p2NodeCap: 0, p2CapHit: false, orig: jobs[0].orig, mapBack: (m) => m, best: null, bestLen: Infinity,
  };
  // Pass 1: the plain attempt for every cube first, so every cube has an
  // answer even if the global budget runs out during the improvement pass.
  // Pass 2: the remaining 23 viewpoints for every cube.
  for (const pass of [0, 1]) {
    for (const job of jobs) {
      const range = pass === 0 ? [0] : Array.from({ length: 23 }, (_, i) => i + 1);
      for (const idx of range) {
        if (ctx.nodes > ctx.globalLimit) break;
        const { target, mapBack } = attemptTarget(job.orig, job.mirrored, idx);
        ctx.orig = job.orig;
        ctx.mapBack = mapBack;
        ctx.best = job.best;
        ctx.bestLen = job.bestLen;
        runAttempt(ctx, target, ATTEMPT_NODES);
        job.best = ctx.best;
        job.bestLen = ctx.bestLen;
      }
    }
  }
  // Last resort: any cube still unsolved gets one deep plain attempt.
  for (const job of jobs) {
    if (job.best !== null) continue;
    ctx.orig = job.orig;
    ctx.mapBack = (m) => m;
    ctx.best = null;
    ctx.bestLen = Infinity;
    runAttempt(ctx, job.orig, LAST_RESORT_NODES);
    job.best = ctx.best;
    job.bestLen = ctx.bestLen;
  }
  for (const job of jobs) {
    mkdirSync(join(outputDir, job.id), { recursive: true });
    const text = job.best !== null ? job.best.map(MOVE_NAME).join(' ') + '\n' : '\n';
    writeFileSync(join(outputDir, job.id, 'solution.txt'), text);
  }
}

main();
