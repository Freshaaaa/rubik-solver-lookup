// Herbert Kociemba's two-phase algorithm for the 3x3x3 cube.
//
// Phase 1 drives the cube into the subgroup G1 = <U, D, R2, F2, L2, B2>:
// every edge is oriented, every corner is oriented, and the four middle-slice
// edges (FR, FL, BL, BR) sit in the middle slice. Phase 2 solves inside G1.
// Both phases are iterative-deepening A* over pruning tables, so the first
// solution of a given length is optimal for that length — and this solver
// does NOT stop at the first solution: it keeps searching for shorter ones
// until its node budget is spent, which is what beats a first-solution-only
// two-phase baseline. The search counts nodes, never the clock, so two runs
// of the same budget write the same answer.
//
// My own implementation of the published algorithm (coordinates, move
// tables and pruning tables as Kociemba defines them): the tables are the
// cube's own mathematics, the code around them is mine.

import { TURNS, Cube } from './cube.mjs';

// ---------------------------------------------------------------- small helpers

const binom = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const fact = (n) => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};
const rotL = (a, l, r) => {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
};
const rotR = (a, l, r) => {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
};

// ---------------------------------------------------------------- coordinates

/** A permutation coordinate: which of a run of cubies sit where. */
function permCoord(isCorner, start, end, fromEnd = false) {
  const span = end - start;
  const maxB = fact(span + 1);
  const maxAll = isCorner ? 7 : 11;
  const key = isCorner ? 'cp' : 'ep';
  const ours = new Array(span + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= span; i++) ours[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[key];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= span; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) {
          rotR(ours, 0, j);
          k--;
        }
      }
      let x = span;
      if (fromEnd) {
        for (let j = 0; j <= maxAll; j++) {
          const c = binom(maxAll - j, x + 1);
          if (a - c >= 0) {
            perm[j] = ours[span - x];
            a -= c;
            x--;
          }
        }
      } else {
        for (let j = maxAll; j >= 0; j--) {
          const c = binom(j, x + 1);
          if (a - c >= 0) {
            perm[j] = ours[x];
            a -= c;
            x--;
          }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[key];
      for (let i = 0; i <= span; i++) ours[i] = -1;
      let a = 0;
      let b = 0;
      let x = 0;
      if (fromEnd) {
        for (let j = maxAll; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += binom(maxAll - j, x + 1);
            ours[span - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= maxAll; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += binom(j, x + 1);
            ours[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = span; j >= 0; j--) {
        let k = 0;
        while (ours[j] !== start + j) {
          rotL(ours, 0, j);
          k++;
        }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube, v) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) {
        const o = v % 3;
        v = (v / 3) | 0;
        cube.co[i] = o;
        parity += o;
      }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i];
      return v;
    },
  },
  flip: {
    set(cube, v) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) {
        const o = v % 2;
        v = (v / 2) | 0;
        cube.eo[i] = o;
        parity += o;
      }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i];
      return v;
    },
  },
  URFtoDLF: permCoord(true, 0, 5),
  URtoUL: permCoord(false, 0, 2),
  UBtoDF: permCoord(false, 3, 5),
  URtoDF: permCoord(false, 0, 5),
  FRtoBR: permCoord(false, 8, 11, true),
};

const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ---------------------------------------------------------------- tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRtoBR = 11880;
const N_SLICE = 495;
const N_SLICE2 = 24;
const N_URFtoDLF = 20160;
const N_URtoDF = 20160;
const N_URtoUL = 1320;
const N_UBtoDF = 1320;

const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

/** Moves allowed after a move of face f: never the same face twice running, opposite faces only in U-D, R-L, F-B order. */
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

const T = {};

function buildMoveTable(isCorner, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  const apply = isCorner ? 'cornerMultiply' : 'edgeMultiply';
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        cube[apply](TURNS[j]);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      cube[apply](TURNS[j]);
    }
  }
  return table;
}

function buildPruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) {
          table[j] = depth + 1;
          done++;
        }
      }
    }
  }
  return table;
}

export function initTables() {
  if (T.ready) return;
  T.twist = buildMoveTable(true, 'twist', N_TWIST);
  T.flip = buildMoveTable(false, 'flip', N_FLIP);
  T.FRtoBR = buildMoveTable(false, 'FRtoBR', N_FRtoBR);
  T.URFtoDLF = buildMoveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = buildMoveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = buildMoveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = buildMoveTable(false, 'UBtoDF', N_UBtoDF);
  T.merge = new Int32Array(336 * 336);
  const a = new Cube();
  const b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) {
            v = -1;
            break;
          }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = v === -1 ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all18 = Array.from({ length: 18 }, (_, m) => m);
  T.sliceTwist = buildPruningTable(N_SLICE * N_TWIST, all18, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = buildPruningTable(N_SLICE * N_FLIP, all18, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = buildPruningTable(N_SLICE2 * N_URFtoDLF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = buildPruningTable(N_SLICE2 * N_URtoDF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = true;
}

// ---------------------------------------------------------------- the search

/**
 * The shortest solution of `cube` this search finds within `maxLength`
 * moves and `nodes` search nodes. It does not stop at its first solution:
 * it keeps the best one and goes on for shorter ones until the node budget
 * is spent (or it proves nothing shorter fits). {moves, nodes}; moves is
 * null when nothing fits maxLength. Deterministic: it counts nodes, never
 * the clock.
 */
export function solve(cube, { maxLength = 22, nodes = Infinity } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  // Hoist every table into a local binding: the search is node-bound, and
  // a property read on the shared T object per lookup is pure overhead.
  const flipT = T.flip, twistT = T.twist, frtobrT = T.FRtoBR;
  const urtodfT = T.URtoDF, urftodlfT = T.URFtoDLF, urtoulT = T.URtoUL, ubtodfT = T.UBtoDF;
  const mergeT = T.merge, sliceFlipT = T.sliceFlip, sliceTwistT = T.sliceTwist;
  const sliceURtoDFParityT = T.sliceURtoDFParity, sliceURFtoDLFParityT = T.sliceURFtoDLFParity;
  const parityMove = PARITY_MOVE, next1 = NEXT1, next2 = NEXT2, inMoves2 = IN_MOVES2;

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  // dist1/dist2 as inline max of the two pruning tables; a ternary beats
  // Math.max here because this runs once per search node. They are inlined
  // at every call site (not called as functions) so the hot loop pays no
  // call overhead at all.

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) {
      stop = true;
      return false;
    }
    // One dist2 per node, not two: the togo===0 case is the same value.
    // Inlined (no function call) — this is the hottest line in the search.
    const _a2 = sliceURtoDFParityT[(N_SLICE2 * urtodf + frtobr) * 2 + parity];
    const _b2 = sliceURFtoDLFParityT[(N_SLICE2 * urftodlf + frtobr) * 2 + parity];
    const d = _a2 > _b2 ? _a2 : _b2;
    if (togo === 0) return d === 0;
    if (d > togo) return false;
    const next = next2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, urtodfT[urtodf * 18 + m], urftodlfT[urftodlf * 18 + m], frtobrT[frtobr * 18 + m], parityMove[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = urftodlfT[urftodlf * 18 + m];
      frtobr = frtobrT[frtobr * 18 + m];
      parity = parityMove[parity][m];
      urtoul = urtoulT[urtoul * 18 + m];
      ubtodf = ubtodfT[ubtodf * 18 + m];
    }
    const urtodf = mergeT[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const _a2 = sliceURtoDFParityT[(N_SLICE2 * urtodf + frtobr) * 2 + parity];
    const _b2 = sliceURFtoDLFParityT[(N_SLICE2 * urftodlf + frtobr) * 2 + parity];
    const d2min = _a2 > _b2 ? _a2 : _b2;
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) {
      stop = true;
      return;
    }
    if (togo === 0) {
      const _a1 = sliceFlipT[N_SLICE * flip + slice];
      const _b1 = sliceTwistT[N_SLICE * twist + slice];
      if ((_a1 > _b1 ? _a1 : _b1) === 0 && (depth === 0 || !inMoves2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    // dist1 inlined — the hottest line in phase 1.
    const _a1 = sliceFlipT[N_SLICE * flip + slice];
    const _b1 = sliceTwistT[N_SLICE * twist + slice];
    if ((_a1 > _b1 ? _a1 : _b1) > togo) return;
    const next = next1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, flipT[flip * 18 + m], twistT[twist * 18 + m], (frtobrT[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodes) };
}
