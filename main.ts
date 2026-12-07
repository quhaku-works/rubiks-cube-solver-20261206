import {closeSync, constants, fchmodSync, fstatSync, lstatSync, mkdirSync, openSync, readdirSync, readFileSync, readSync, realpathSync, renameSync, rmdirSync, unlinkSync, writeSync, type BigIntStats} from 'node:fs';
import {join, sep} from 'node:path';
import {fileURLToPath} from 'node:url';
import {channel} from 'node:diagnostics_channel';

const measurements = channel('rubiks-wasm');
const kernelMeasurements = channel('rubiks-wasm-kernel');
const profileKernels = kernelMeasurements.hasSubscribers;
measurements.publish({phase: 'init-start'});
let phase1Moves = 0;
let phase2Moves = 0;

const faces = 'URFDLB';
const corners = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const edges = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const right = [normals[1], normals[5], normals[1], normals[1], normals[2], normals[4]];
const down = [normals[2], normals[3], normals[3], normals[5], normals[3], normals[3]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [
  a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0],
];
const clockwise = (a, axis) => cross(a, axis).map((v, i) => v + axis[i] * dot(a, axis));
const faceOf = (normal) => normals.findIndex((other) => dot(normal, other) === 1);
const stickerIndex = (pos, face) => face * 9 + (1 + dot(pos, down[face])) * 3 + 1 + dot(pos, right[face]);
const stickers = normals.flatMap((normal, face) => Array.from({ length: 9 }, (_, index) => ({
  normal,
  pos: normal.map((value, i) => value + right[face][i] * (index % 3 - 1)
    + down[face][i] * (Math.floor(index / 3) - 1)),
})));
const solved = [...faces].map((face) => face.repeat(9)).join('');

function decoder(names) {
  const locations = names.map((name) => {
    const sides = [...name].map((face) => faces.indexOf(face));
    const pos = [0, 1, 2].map((i) => sides.reduce((sum, side) => sum + normals[side][i], 0));
    return sides.map((side) => stickerIndex(pos, side));
  });
  const pieces = new Map();
  names.forEach((name, piece) => {
    for (let orientation = 0; orientation < name.length; orientation++) {
      const split = name.length - orientation;
      pieces.set(name.slice(split) + name.slice(0, split), [piece, orientation]);
    }
  });
  return (facelets) => {
    const permutation = new Uint8Array(names.length);
    const orientation = new Uint8Array(names.length);
    locations.forEach((indices, i) => {
      const code = indices.map((index) => facelets[index]).join('');
      const piece = pieces.get(code);
      if (!piece) throw new Error('Invalid cubie');
      [permutation[i], orientation[i]] = piece;
    });
    return [permutation, orientation];
  };
}

const decodeCorners = decoder(corners);
const decodeEdges = decoder(edges);
function decode(facelets) {
  const [cp, co] = decodeCorners(facelets);
  const [ep, eo] = decodeEdges(facelets);
  return { cp, co, ep, eo };
}

const turns = normals.flatMap((axis) => [1, 2, 3].map((power) => {
  const moved = [...solved];
  stickers.forEach(({ pos, normal }, source) => {
    if (dot(pos, axis) !== 1) return;
    for (let i = 0; i < power; i++) {
      pos = clockwise(pos, axis);
      normal = clockwise(normal, axis);
    }
    moved[stickerIndex(pos, faceOf(normal))] = solved[source];
  });
  return decode(moved);
}));

function invert(cube) {
  const inverse = decode(solved);
  cube.cp.forEach((piece, i) => {
    inverse.cp[piece] = i;
    inverse.co[piece] = (3 - cube.co[i]) % 3;
  });
  cube.ep.forEach((piece, i) => {
    inverse.ep[piece] = i;
    inverse.eo[piece] = cube.eo[i];
  });
  return inverse;
}

const rotate = ([x, y, z]) => [z, x, y];
const rotationFaces = normals.map((n) => faceOf(rotate(n)));
const rotationStickers = stickers.map(({pos, normal}) =>
  stickerIndex(rotate(pos), faceOf(rotate(normal))));
const undoRotation = faces.split('').map((_, i) => rotationFaces.indexOf(i));

function viewsOf(facelets) {
  const views = [];
  let toOriginal = [0, 1, 2, 3, 4, 5];
  for (let i = 0; i < 3; i++) {
    const cube = decode(facelets);
    views.push({ cube, toOriginal, inverse: false });
    views.push({ cube: invert(cube), toOriginal, inverse: true });
    const rotated = [];
    rotationStickers.forEach((dest, source) => {
      rotated[dest] = faces[rotationFaces[faces.indexOf(facelets[source])]];
    });
    facelets = rotated.join('');
    toOriginal = undoRotation.map((face) => toOriginal[face]);
  }
  return views;
}

// If P · cube · A · B is solved, then A · B · P solves the
// original cube. Pre-moves are carried as a suffix in translate().
function product(a, b) {
  return {
    cp: b.cp.map((p) => a.cp[p]),
    co: b.cp.map((p, i) => (a.co[p] + b.co[i]) % 3),
    ep: b.ep.map((p) => a.ep[p]),
    eo: b.ep.map((p, i) => a.eo[p] ^ b.eo[i]),
  };
}

function translate(path, view) {
  const result = path.concat(view.pre).map((m) => view.toOriginal[Math.floor(m / 3)] * 3 + m % 3);
  if (view.inverse) return result.reverse().map((m) => m - m % 3 + 2 - m % 3);
  return result;
}

const phase2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const allMoves = Array.from({ length: 18 }, (_, i) => i);
const nextMoves = (moves) => Array.from({ length: 7 }, (_, last) =>
  moves.map((move, index) => ({ move, index })).filter(({ move }) => {
    const face = Math.floor(move / 3);
    return face !== last && (last === 6 || face !== last - 3);
  }).map(({ index }) => index));
const next1 = nextMoves(allMoves);
const next2 = nextMoves(phase2);

function orientationRank(values, base) {
  let rank = 0;
  for (let i = 0; i < values.length - 1; i++) rank = rank * base + values[i];
  return rank;
}

function orientationOf(rank, size, base) {
  const values = new Uint8Array(size);
  let sum = 0;
  for (let i = size - 2; i >= 0; i--) {
    values[i] = rank % base;
    sum += values[i];
    rank = Math.floor(rank / base);
  }
  values[size - 1] = (base - sum % base) % base;
  return values;
}

const bitCount = new Uint8Array(256);
for (let i = 1; i < bitCount.length; i++) bitCount[i] = bitCount[i >>> 1] + (i & 1);

function permutationRank(values, start, size) {
  let rank = 0;
  let available = (1 << size) - 1;
  for (let i = start; i < start + size - 1; i++) {
    // The slice's piece numbers start at eight.
    const bit = 1 << (values[i] & 7);
    rank = rank * (start + size - i) + bitCount[available & (bit - 1)];
    available ^= bit;
  }
  return rank;
}

function permutationOf(rank, size) {
  const digits = new Uint8Array(size);
  for (let radix = 1; radix <= size; radix++) {
    digits[size - radix] = rank % radix;
    rank = Math.floor(rank / radix);
  }
  const available = Array.from({ length: size }, (_, i) => i);
  return digits.map((digit) => available.splice(digit, 1)[0]);
}

const sliceMasks = [];
const sliceIndex = new Int16Array(4096);
for (let a = 0; a < 9; a++) {
  for (let b = a + 1; b < 10; b++) {
    for (let c = b + 1; c < 11; c++) {
      for (let d = c + 1; d < 12; d++) {
        const mask = (1 << a) | (1 << b) | (1 << c) | (1 << d);
        sliceIndex[mask] = sliceMasks.length;
        sliceMasks.push(mask);
      }
    }
  }
}
const solvedSlice = sliceIndex[0xf00];

function sliceRank(ep) {
  let mask = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) mask |= 1 << i;
  return sliceIndex[mask];
}

function transitions(size, moves, representative, step) {
  const table = new Uint16Array(size * moves.length);
  for (let i = 0; i < size; i++) {
    const state = representative(i);
    moves.forEach((m, column) => { table[i * moves.length + column] = step(state, turns[m]); });
  }
  return table;
}

// Reverse breadth-first distances in the product of two projected coordinates.
function pruning(a: Uint16Array, b: Uint16Array, width: number, goal: number, buildMasks: boolean) {
  const bSize = b.length / width;
  const count = a.length / width * bSize;
  const dist = new Uint8Array(wasmMemory.buffer, allocateWasm(count), count);
  const masks = buildMasks ? new Uint32Array(wasmMemory.buffer, allocateWasm(count * 4), count) : null;
  const mark = wasmOffset;
  const config = copyToWasm(Uint32Array.of(copyToWasm(a), copyToWasm(b), dist.byteOffset,
    queuePointer, masks?.byteOffset ?? 0));
  (kernel.product_distances as (...args: number[]) => void)(config, width, bSize, count, goal);
  wasmOffset = mark;
  return {dist, masks};
}

const twist = transitions(2187, allMoves, (i) => orientationOf(i, 8, 3),
  (s, t) => orientationRank(t.cp.map((src, dest) => (s[src] + t.co[dest]) % 3), 3));
const flip = transitions(2048, allMoves, (i) => orientationOf(i, 12, 2),
  (s, t) => orientationRank(t.ep.map((src, dest) => s[src] ^ t.eo[dest]), 2));
const slice = transitions(495, allMoves, (i) => sliceMasks[i], (mask, t) => {
  let next = 0;
  for (let dest = 0; dest < 12; dest++) next |= ((mask >>> t.ep[dest]) & 1) << dest;
  return sliceIndex[next];
});
const cornerPerm = transitions(40320, phase2, (i) => permutationOf(i, 8),
  (s, t) => permutationRank(t.cp.map((src) => s[src]), 0, 8));
const edgePerm = transitions(40320, phase2, (i) => permutationOf(i, 8),
  (s, t) => permutationRank(t.ep.subarray(0, 8).map((src) => s[src]), 0, 8));
const slicePerm = transitions(24, phase2, (i) => permutationOf(i, 4),
  (s, t) => permutationRank(t.ep.subarray(8).map((src) => s[src - 8]), 0, 4));

const axisSymmetries = [];
for (const x of [normals[1], normals[2], normals[4], normals[5]]) {
  for (const y of [normals[0], normals[3]]) {
    for (const sign of [1, -1]) {
      const z = cross(x, y).map((v) => v * sign);
      const names = [...faces].map((_, face) => {
        const [a, b, c] = normals[face];
        return faces[faceOf(x.map((v, i) => a * v + b * y[i] + c * z[i]))];
      });
      const name = (piece) => [...piece].map((f) => names[faces.indexOf(f)]).join('');
      const cp = corners.map((piece) => corners.findIndex((p) => [...p].every((f) => name(piece).includes(f))));
      const ep = edges.map((piece) => edges.findIndex((p) => [...p].every((f) => name(piece).includes(f))));
      // Relabeling can reverse an edge at its location and at its home.
      const swapped = edges.map((piece, i) => +(name(piece)[0] !== edges[ep[i]][0]));
      const co = Uint16Array.from({length: 2187}, (_, rank) => {
        const before = orientationOf(rank, 8, 3);
        const after = new Uint8Array(8);
        cp.forEach((p, i) => { after[p] = (3 + sign * before[i]) % 3; });
        return orientationRank(after, 3);
      });
      const eo = Uint16Array.from({length: 2048}, (_, rank) => {
        const before = orientationOf(rank, 12, 2);
        const after = new Uint8Array(12);
        ep.forEach((p, i) => { after[p] = before[i] ^ swapped[i]; });
        return orientationRank(after, 2);
      });
      const sl = Uint32Array.from(sliceMasks, (mask) => {
        let next = 0;
        let correction = 0;
        ep.forEach((p, i) => {
          if (!(mask & (1 << i))) return;
          next |= 1 << p;
          if (swapped[8] && p < 11) correction |= 1 << (10 - p);
        });
        return (sliceIndex[next] << 11) | correction;
      });
      axisSymmetries.push({cp, co, eo, sl, ep, swapped, faces: names.map(face => faces.indexOf(face))});
    }
  }
}

const TWISTS = 2187;
const SYMMETRIES = 16;
const sliceSize = sliceMasks.length;
const edgeSize = 2048 * sliceSize;
const userDepth = 9;

function orbitTransitions(
  size: number,
  goal: number,
  orbitCount: number,
  transform: (state: number, symmetry: number) => number,
  move: (state: number, m: number) => number,
) {
  const canonical = new Uint32Array(size);
  const rows = new Uint32Array(orbitCount);
  const stabilizers = new Uint16Array(orbitCount);
  let count = 0;
  // The first representative has the least raw rank in its orbit.
  for (let state = 0; state < size; state++) {
    if (canonical[state]) continue;
    const row = count++;
    rows[row] = state;
    for (let s = SYMMETRIES - 1; s >= 0; s--) {
      const other = transform(state, s);
      if (other === state) stabilizers[row] |= 1 << s;
      // Discover the inverse mapping for every orbit member below.
      canonical[other] = (row + 1) * SYMMETRIES;
    }
  }
  if (count !== orbitCount) throw new Error(`Expected ${orbitCount} orbits, got ${count}`);
  for (let state = 0; state < size; state++) {
    const row = (canonical[state] >>> 4) - 1;
    let s = 0;
    while (transform(state, s) !== rows[row]) s++;
    canonical[state] = row * SYMMETRIES + s;
  }
  const transitions = new Uint32Array(orbitCount * 18);
  for (let row = 0; row < orbitCount; row++) {
    for (let m = 0; m < 18; m++) transitions[row * 18 + m] = canonical[move(rows[row], m)];
  }
  return { canonical, transitions, stabilizers, root: canonical[goal] >>> 4 };
}

const edgeOrbits = orbitTransitions(edgeSize, solvedSlice, 64_430, (state, s) => {
  const sym = axisSymmetries[s];
  const sl = sym.sl[state % sliceSize];
  return (sym.eo[Math.floor(state / sliceSize)] ^ (sl & 2047)) * sliceSize + (sl >>> 11);
}, (state, m) =>
  flip[Math.floor(state / sliceSize) * 18 + m] * sliceSize + slice[(state % sliceSize) * 18 + m]);

const fullCornerPerm = transitions(40320, allMoves, (i) => permutationOf(i, 8),
  (s, t) => permutationRank(t.cp.map((src) => s[src]), 0, 8));
const cornerOrbits = orbitTransitions(40320, 0, 2_768, (state, s) => {
  const perm = permutationOf(state, 8);
  const mapping = axisSymmetries[s].cp;
  const after = new Uint8Array(8);
  for (let i = 0; i < 8; i++) after[mapping[i]] = mapping[perm[i]];
  return permutationRank(after, 0, 8);
}, (state, m) => fullCornerPerm[state * 18 + m]);

const movedTwist = new Uint16Array(TWISTS * 18 * SYMMETRIES);
for (let i = 0; i < twist.length; i++) {
  for (let s = 0; s < SYMMETRIES; s++) movedTwist[i * SYMMETRIES + s] = axisSymmetries[s].co[twist[i]];
}

const twistRepresentatives = new Map<number, Uint16Array>();
function stabilizerTwists(mask: number) {
  let result = twistRepresentatives.get(mask);
  if (result) return result;
  result = Uint16Array.from({length: TWISTS}, (_, co) => {
    let min = co;
    for (let bits = mask; bits; bits &= bits - 1) {
      min = Math.min(min, axisSymmetries[31 - Math.clz32(bits & -bits)].co[co]);
    }
    return min;
  });
  twistRepresentatives.set(mask, result);
  return result;
}

let wasmAxisBound: (depth: number, co: number, code: number) => number;
const {exports: kernel} = new WebAssembly.Instance(
  new WebAssembly.Module(readFileSync(new URL('./solver18.wasm', import.meta.url))), {
    env: {axis_bound: (depth: number, co: number, code: number) => wasmAxisBound(depth, co, code)},
  });
let wasmOffset = Number((kernel.__heap_base as WebAssembly.Global).value);
const wasmMemory = kernel.memory as WebAssembly.Memory;
wasmMemory.grow(3712);
function allocateWasm(bytes: number) {
  const start = wasmOffset;
  wasmOffset += (bytes + 3) & ~3;
  if (wasmOffset > wasmMemory.buffer.byteLength) throw new Error('WASM table capacity exceeded');
  return start;
}
function copyToWasm(table: ArrayBufferView) {
  const start = allocateWasm(table.byteLength);
  new Uint8Array(wasmMemory.buffer, start, table.byteLength)
    .set(new Uint8Array(table.buffer, table.byteOffset, table.byteLength));
  return start;
}

function copyTiePointers(ties: (Uint16Array | null)[]) {
  const result = new Uint32Array(ties.length);
  const pointers = new Map<Uint16Array, number>();
  for (const [row, tie] of ties.entries()) {
    if (!tie) continue;
    let pointer = pointers.get(tie);
    if (pointer === undefined) {
      pointer = copyToWasm(tie);
      pointers.set(tie, pointer);
    }
    result[row] = pointer;
  }
  return result;
}

const queuePointer = allocateWasm(8_000_000 * 4);
const buildQueue = new Uint32Array(wasmMemory.buffer, queuePointer, 8_000_000);

function buildDistances(orbits: ReturnType<typeof orbitTransitions>, depthLimit: number) {
  const total = orbits.stabilizers.length * TWISTS;
  const distPointer = allocateWasm(total);
  const dist = new Uint8Array(wasmMemory.buffer, distPointer, total);
  dist.fill(0);
  const mark = wasmOffset;
  const rowMoves = Uint32Array.from(orbits.transitions, key => {
    const row = key >>> 4;
    const stabilizer = orbits.stabilizers[row];
    return (row << 5) | (stabilizer & (stabilizer - 1) ? 16 : 0) | (key & 15);
  });
  const ties = copyTiePointers(Array.from(orbits.stabilizers, mask =>
    mask & (mask - 1) ? stabilizerTwists(mask) : null));
  const layersPointer = allocateWasm((depthLimit + 1) * 4);
  const config = copyToWasm(Uint32Array.of(distPointer, queuePointer, copyToWasm(rowMoves),
    copyToWasm(movedTwist), copyToWasm(ties), layersPointer));
  const distances = kernel.distances as (...args: number[]) => void;
  distances(config, orbits.root * TWISTS, total, depthLimit);
  const layers = Array.from(new Uint32Array(wasmMemory.buffer, layersPointer, depthLimit + 1));
  wasmOffset = mark;
  return {dist, layers};
}

function axisLower(a: number, b: number, c: number, radius: number) {
  const maximum = Math.max(a, b, c);
  if (!a || !b || !c) return radius + 1;
  return maximum - 1 + Number(a > 1 && a === b && b === c);
}

const subgroup = buildDistances(edgeOrbits, Math.min(9, userDepth));

const corner = buildDistances(cornerOrbits, 12);
if (corner.layers.length !== 13 || corner.layers.at(-1) !== 0) throw new Error('Unexpected corner diameter');

const combinationIndex = new Int8Array(256).fill(-1);
const combinationMasks: number[] = [];
for (let mask = 0; mask < 256; mask++) {
  if (bitCount[mask] !== 4) continue;
  combinationIndex[mask] = combinationMasks.length;
  combinationMasks.push(mask);
}
function combinationTransitions(permutation: Uint16Array) {
  const result = new Uint16Array(70 * 10);
  for (let m = 0; m < 10; m++) {
    const perm = permutationOf(permutation[m], 8);
    for (let c = 0; c < 70; c++) {
      let mask = 0;
      for (let p = 0; p < 8; p++) mask |= ((combinationMasks[c] >>> perm[p]) & 1) << p;
      result[c * 10 + m] = combinationIndex[mask];
    }
  }
  return result;
}

const {dist: prCS, masks: downCorners} = pruning(cornerPerm, slicePerm, 10, 0, true);
const {dist: prES, masks: downEdges} = pruning(edgePerm, slicePerm, 10, 0, true);
const {dist: prCE} = pruning(cornerPerm, combinationTransitions(edgePerm), 10, 0, false);
const {dist: prEC} = pruning(edgePerm, combinationTransitions(cornerPerm), 10, 0, false);
const {dist: twistSlice, masks: descendTwistSlice} = pruning(twist, slice, 18, solvedSlice, true);
const {dist: flipSlice, masks: descendFlipSlice} = pruning(flip, slice, 18, solvedSlice, true);

type Cube = ReturnType<typeof decode>;

const radius = Math.min(userDepth, 9);
const edgeTies = Array.from(edgeOrbits.stabilizers, mask => mask & (mask - 1) ? stabilizerTwists(mask) : null);
const cornerTies = Array.from(cornerOrbits.stabilizers, mask => mask & (mask - 1) ? stabilizerTwists(mask) : null);

function coordinateCode(co: number, state: number, orbits: typeof edgeOrbits,
  ties: typeof edgeTies, distances: Uint8Array) {
  const encoded = orbits.canonical[state];
  const row = encoded >>> 4;
  const rotated = axisSymmetries[encoded & 15].co[co];
  const tie = ties[row];
  return distances[row * TWISTS + (tie ? tie[rotated] : rotated)];
}

function g1Code(co: number, eo: number, sl: number) {
  return coordinateCode(co, eo * sliceSize + sl, edgeOrbits, edgeTies, subgroup.dist);
}

function cornersLower(co: number, cp: number) {
  return coordinateCode(co, cp, cornerOrbits, cornerTies, corner.dist) - 1;
}

const edgeComb = new Uint8Array(40320);
for (let i = 0; i < edgeComb.length; i++) {
  const permutation = permutationOf(i, 8);
  let mask = 0;
  for (let j = 0; j < 8; j++) mask |= Number(permutation[j] < 4) << j;
  edgeComb[i] = combinationIndex[mask];
}


const PHASE1_CREDIT = 3_600_000;
const SHALLOW_CREDIT = 1_200_000;
const FIRST_SOLUTION_RESERVE = 1_000_000;
const SET_BUDGET = 200_000_000;
const MAX_SPLIT = 14;
const PRE_DEPTH = 3;

const moveFaces = allMoves.map(m => Math.floor(m / 3));
const phase2Faces = phase2.map(m => moveFaces[m]);
const maskFor = (moves: number[]) => moves.reduce((mask, m) => mask | (1 << m), 0);
const phase1Masks = next1.map(maskFor);
const phase2Masks = next2.map(maskFor);
const subgroupMask = maskFor(phase2);
const axisMoves = [allMoves, allMoves.map(m => rotationFaces[moveFaces[m]] * 3 + m % 3)];
axisMoves.push(axisMoves[1].map(m => axisMoves[1][m]));

function normalized(path: number[]) {
  const moves: number[] = [];
  for (const move of path) {
    const last = moves.at(-1);
    if (last !== undefined && moveFaces[last] === moveFaces[move]) {
      moves.pop();
      const power = (last % 3 + move % 3 + 2) % 4;
      if (power) moves.push(moveFaces[move] * 3 + power - 1);
    } else moves.push(move);
  }
  return moves;
}

function solvedBy(root: Cube, moves: number[]) {
  let cube = root;
  for (const m of moves) cube = product(cube, turns[m]);
  return cube.cp.every((piece, i) => piece === i) && cube.ep.every((piece, i) => piece === i) &&
    !cube.co.some(Boolean) && !cube.eo.some(Boolean);
}

function lower(code: number) {
  return code ? code - 1 : radius + 1;
}

function projectAxis(cube: Cube, coords: Int32Array, axis: number) {
  const at = axis * 3;
  coords[at] = orientationRank(cube.co, 3);
  coords[at + 1] = orientationRank(cube.eo, 2);
  coords[at + 2] = sliceRank(cube.ep);
}

function nextAxis(parent: Int32Array, child: Int32Array, axis: number, move: number) {
  const at = axis * 3;
  const m = axisMoves[axis][move];
  child[at] = twist[parent[at] * 18 + m];
  child[at + 1] = flip[parent[at + 1] * 18 + m];
  child[at + 2] = slice[parent[at + 2] * 18 + m];
}

function bound(coords: Int32Array, remain: number, a: number, co = coords[0]) {
  if (lower(a) > remain) return false;
  const b = g1Code(coords[3], coords[4], coords[5]);
  if (lower(b) > remain) return false;
  const c = g1Code(coords[6], coords[7], coords[8]);
  return axisLower(a, b, c, radius) <= remain && cornersLower(co, coords[9]) <= remain;
}

function rotateCube(cube: Cube) {
  const cp = new Uint8Array(8), co = new Uint8Array(8);
  const ep = new Uint8Array(12), eo = new Uint8Array(12);
  const cornerMap = rotatedCorners, edgeMap = rotatedEdges;
  for (let i = 0; i < 8; i++) {
    const dest = cornerMap[i][0];
    const piece = cornerMap[cube.cp[i]];
    cp[dest] = piece[0];
    co[dest] = (cube.co[i] + cornerMap[i][1] - piece[1] + 3) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const dest = edgeMap[i][0];
    const piece = edgeMap[cube.ep[i]];
    ep[dest] = piece[0];
    eo[dest] = cube.eo[i] ^ edgeMap[i][1] ^ piece[1];
  }
  return {cp,co,ep,eo};
}

function rotatedPieces(names: string[]) {
  return names.map(name => {
    const rotated = [...name].map(f => faces[rotationFaces[faces.indexOf(f)]]).join('');
    const dest = names.findIndex(piece => [...piece].every(f => rotated.includes(f)));
    return [dest, names[dest].indexOf(rotated[0])];
  });
}

const rotatedCorners = rotatedPieces(corners);
const rotatedEdges = rotatedPieces(edges);
function projectAll(cube: Cube, coords: Int32Array) {
  projectAxis(cube, coords, 0);
  const rotated = rotateCube(cube);
  projectAxis(rotated, coords, 1);
  projectAxis(rotateCube(rotated), coords, 2);
  coords[9] = permutationRank(cube.cp, 0, 8);
}

// Fold each row's stabilizer into the code table once. JavaScript's
// coordinateCode still reads its original representative in each orbit.
const stabilizedRow = new Uint8Array(TWISTS);
for (const [row, ties] of edgeTies.entries()) {
  if (!ties) continue;
  const base = row * TWISTS;
  for (let co = 0; co < TWISTS; co++) {
    stabilizedRow[co] = subgroup.dist[base + ties[co]];
  }
  subgroup.dist.set(stabilizedRow, base);
}
const subgroupBases = Uint32Array.from(edgeOrbits.canonical,
  value => ((value >>> 4) * TWISTS << 4) | (value & 15));


const wasmPointer = (table: ArrayBufferView) => table.buffer === wasmMemory.buffer ? table.byteOffset : copyToWasm(table);
const wasmConfig = copyToWasm(Uint32Array.from([
  twist, flip, slice, twistSlice, flipSlice, subgroupBases,
  Uint16Array.from({length: 2187 * 16}, (_, i) => axisSymmetries[i % 16].co[i >>> 4]),
  new Uint8Array(wasmMemory.buffer, 0, 0), subgroup.dist, descendTwistSlice, descendFlipSlice, Uint32Array.from(phase1Masks),
  cornerOrbits.canonical, copyTiePointers(cornerTies), corner.dist, fullCornerPerm,
  Uint32Array.from(axisMoves[1]), Uint32Array.from(axisMoves[2]),
], wasmPointer));
const wasmCursor = copyToWasm(new Uint32Array(33));
const wasmConfig2 = copyToWasm(Uint32Array.from([
  cornerPerm, edgePerm, slicePerm, prCS, prES, prCE, prEC, edgeComb,
  Uint32Array.from(phase2Masks), downCorners!, downEdges!,
  Uint32Array.from(phase2Faces), Uint32Array.from(phase2),
], wasmPointer));
const wasmCursor2 = copyToWasm(new Uint32Array(66));
const wasmState = new Uint32Array(wasmMemory.buffer, wasmCursor, 33);
const wasmState2 = new Uint32Array(wasmMemory.buffer, wasmCursor2, 66);
const wasmStep = kernel.step as (...args: number[]) => number;
const wasmStep2 = kernel.step2 as (...args: number[]) => number;

function inverseMove(move: number) {
  return move + 2 - 2 * (move % 3);
}

function buildSolvedMitm() {
  const capacity = 1 << 20;
  const slots = new Int32Array(capacity).fill(-1);
  const entries = new Uint32Array(550_000 * 5);
  let count = 0;
  const queue = new Uint32Array(80_000);
  const bloom = new Uint32Array(1 << 16);
  const frames = axisSymmetries.map((sym, s) => {
    const sign = (s & 1) ? -1 : 1;
    const cp = Uint8Array.from({length: 24}, (_, i) => 3 * sym.cp[i / 3 | 0] + (3 + sign * (i % 3)) % 3);
    const ep = Uint8Array.from({length: 24}, (_, i) => 2 * sym.ep[i >>> 1] + ((i & 1) ^ sym.swapped[i >>> 1]));
    const moves = sym.faces.flatMap(face => [0, 1, 2].map(power => face * 3 + (sign === 1 ? power : 2 - power)));
    return {cp, ep, moves, inverse: allMoves.map(move => moves.indexOf(move)), sym};
  });
  const edgeKey = (cube: Cube) => orientationRank(cube.eo, 2) * sliceSize + sliceRank(cube.ep);
  let a = 0, b = 0, c = 0, d = 0, frame = 0;
  function canonical(cube: Cube, raw: number) {
    const encoded = edgeOrbits.canonical[raw];
    const stabilizer = edgeOrbits.stabilizers[encoded >>> 4];
    const first = encoded & 15;
    const slice = raw % sliceSize;
    const flip = Math.floor(raw / sliceSize);
    const target = frames[first].sym;
    const goal = target.sl[slice];
    const goalFlip = target.eo[flip] ^ (goal & 2047);
    let candidates = stabilizer & (stabilizer - 1) ? 65535 : 1 << first;
    a = Infinity;
    while (candidates) {
      const s = 31 - Math.clz32(candidates & -candidates);
      candidates &= candidates - 1;
      const {cp, ep, sym} = frames[s];
      const mapped = sym.sl[slice];
      if ((mapped >>> 11) !== (goal >>> 11) || (sym.eo[flip] ^ (mapped & 2047)) !== goalFlip) continue;
      let x = 0, y = 0, z = 0, w = 0;
      for (let i = 0; i < 8; i++) {
        const position = sym.cp[i];
        const piece = cp[3 * cube.cp[i] + cube.co[i]];
        if (position < 4) x |= piece << (5 * position);
        else y |= piece << (5 * (position - 4));
      }
      for (let i = 0; i < 12; i++) {
        const position = sym.ep[i];
        const piece = ep[2 * cube.ep[i] + cube.eo[i]] ^ sym.swapped[i];
        if (position < 6) z |= piece << (5 * position);
        else w |= piece << (5 * (position - 6));
      }
      if (x < a || x === a && (y < b || y === b && (z < c || z === c && w < d))) {
        a = x; b = y; c = z; d = w; frame = s;
      }
    }
  }
  function hash() {
    const mixed = Math.imul(a, 0x9e3779b1) ^ Math.imul(b, 0x85ebca77) ^
      Math.imul(c, 0xc2b2ae3d) ^ Math.imul(d, 0x27d4eb2f);
    return Math.imul(mixed ^ (mixed >>> 16), 0x7feb352d);
  }
  function slot(h: number) {
    let at = h & (capacity - 1);
    while (slots[at] >= 0) {
      const index = slots[at] * 5;
      if (entries[index + 1] === a && entries[index + 2] === b &&
        entries[index + 3] === c && entries[index + 4] === d) break;
      at = (at + 1) & (capacity - 1);
    }
    return at;
  }
  function add(cube: Cube, code: number) {
    canonical(cube, edgeKey(cube));
    const h = hash();
    const position = slot(h);
    if (slots[position] >= 0) return false;
    if (count * 5 === entries.length) throw new Error('Solved table capacity exceeded');
    const at = count * 5;
    slots[position] = count++;
    let path = 1;
    for (; code > 1; code = Math.floor(code / 18)) path = path * 18 + frames[frame].moves[code % 18];
    entries[at] = path;
    entries[at + 1] = a; entries[at + 2] = b; entries[at + 3] = c; entries[at + 4] = d;
    bloom[(h >>> 5) & (bloom.length - 1)] |= 1 << h;
    return true;
  }
  const identity = decode(solved);
  const scratch = decode(solved);
  add(identity, 1);
  queue[0] = 1;
  let head = 0, end = 1;
  for (let depth = 1; depth <= 6; depth++) {
    const stop = end;
    while (head < stop) {
      const code = queue[head++];
      let parent = identity;
      const path: number[] = [];
      for (let n = code; n > 1; n = Math.floor(n / 18)) path.push(n % 18);
      for (let i = path.length - 1; i >= 0; i--) parent = product(parent, turns[path[i]]);
      for (const move of allMoves) {
        stepCube(parent, turns[move], scratch);
        const child = code * 18 + move;
        if (!add(scratch, child)) continue;
        if (depth < 6) {
          if (end === queue.length) throw new Error('Solved MITM queue capacity exceeded');
          queue[end++] = child;
        }
      }
    }
  }
  function lookup(cube: Cube, raw: number, limit: number) {
    canonical(cube, raw);
    const h = hash();
    if (!(bloom[(h >>> 5) & (bloom.length - 1)] & (1 << h))) return;
    const index = slots[slot(h)];
    if (index < 0) return;
    const path = entries[index * 5];
    const result: number[] = [];
    for (let code = path; code > 1; code = Math.floor(code / 18)) {
      result.push(inverseMove(frames[frame].inverse[code % 18]));
    }
    return result.length <= limit ? result.reverse() : undefined;
  }
  return {lookup, count, bytes: slots.byteLength + entries.byteLength + bloom.byteLength};
}

function stepCube(parent: Cube, turn: Cube, child: Cube) {
  for (let i = 0; i < 8; i++) {
    const source = turn.cp[i];
    child.cp[i] = parent.cp[source];
    child.co[i] = (parent.co[source] + turn.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const source = turn.ep[i];
    child.ep[i] = parent.ep[source];
    child.eo[i] = parent.eo[source] ^ turn.eo[i];
  }
}

measurements.publish({phase: 'mitm-start'});
const solvedMitm = buildSolvedMitm();
measurements.publish({phase: 'init-end', representatives: solvedMitm.count, bytes: solvedMitm.bytes});

function probeSolved(root: Cube, length: number, credit: number, lookup = true) {
  const coords = Array.from({length: length + 1}, () => new Int32Array(10));
  const cubes = Array.from({length: length + 1}, () => decode(solved));
  const path = new Uint8Array(length);
  projectAll(root, coords[0]);
  cubes[0] = root;
  let cached = 0;
  let used = 0;
  let solution: number[] | undefined;
  const boundAtRoot = g1Code(coords[0][0], coords[0][1], coords[0][2]);
  function dfs(depth: number, remain: number, last: number) {
    const parent = coords[depth];
    if (lookup ? remain <= 6 : remain === 0) {
      for (; cached < depth; cached++) stepCube(cubes[cached], turns[path[cached]], cubes[cached + 1]);
      if (!lookup) {
        if (solvedBy(cubes[depth], [])) solution = Array.from(path.subarray(0, depth));
        return;
      }
      const tail = solvedMitm.lookup(cubes[depth], parent[1] * sliceSize + parent[2], remain);
      if (tail) solution = [...path.subarray(0, depth), ...tail];
      return;
    }
    const child = coords[depth + 1];
    for (const move of next1[last]) {
      if (used === credit || solution) return;
      used++;
      nextAxis(parent, child, 0, move);
      const a = g1Code(child[0], child[1], child[2]);
      if (lower(a) >= remain) continue;
      nextAxis(parent, child, 1, move);
      nextAxis(parent, child, 2, move);
      child[9] = fullCornerPerm[parent[9] * 18 + move];
      if (!bound(child, remain - 1, a)) continue;
      cached = Math.min(cached, depth);
      path[depth] = move;
      dfs(depth + 1, remain - 1, moveFaces[move]);
    }
  }
  if (bound(coords[0], length, boundAtRoot)) dfs(0, length, 6);
  return {used, solution};
}

function createSearch(facelets: string, onAdopt?: (moves: number[]) => void) {
  const root = decode(facelets);
  const coords = new Int32Array(10);
  projectAll(root, coords);
  const g1 = g1Code(coords[0], coords[1], coords[2]);
  let h0 = 0;
  while (!bound(coords, h0, g1)) h0++;
  const path = new Uint8Array(32);
  let best: number[] = [];
  let bestLength = 31;
  let work = 0;
  let split = 0;
  let view;
  let workLimit = 0;
  let improvement = false;
  let targetLength = 17;
  let cubeWork = 0;
  let cachedDepth = 0;
  let cachedCornerDepth = 0;
  let cachedAxes = 0;
  const axes = Array.from({length: MAX_SPLIT + 1}, () => new Int32Array(10));
  let pending1: Int32Array;
  let pending2: Int32Array;
  let pendingLength: number;
  let paused = false;
  let stopOnFirstSolve = false;
  // Only materialize permutations on branches that reach phase two.
  const cornerPath = Array.from({ length: MAX_SPLIT + 1 }, () => new Uint8Array(8));
  const edgePath = Array.from({ length: MAX_SPLIT + 1 }, () => new Uint8Array(12));

  function search2(cp: number, ep: number, sp: number, remaining: number, last: number, depth: number) {
    wasmState2.set(pending2, 0);
    wasmState2[64] = 0;
    wasmState2[65] = workLimit - work;
    if (profileKernels) kernelMeasurements.publish(0);
    const status = wasmStep2(wasmConfig2, wasmCursor2, cp, ep, sp, remaining, last, depth);
    if (profileKernels) kernelMeasurements.publish([2, wasmState2[64]]);
    work += wasmState2[64];
    phase2Moves += wasmState2[64];
    if (status === 1) path.set(wasmState2.subarray(32 + depth, 32 + depth + remaining), depth);
    paused = status === 2;
    if (paused) pending2.set(wasmState2.subarray(0, 32));
    else pending2.fill(0);
    return status === 1;
  }

  function completePhase1(last) {
    const limit = Math.min(19, bestLength - view.pre.length - split);
    if (limit <= 0) return;
    for (; cachedCornerDepth < split; cachedCornerDepth++) {
      const turn = turns[path[cachedCornerDepth]];
      const cp = cornerPath[cachedCornerDepth];
      const nextCP = cornerPath[cachedCornerDepth + 1];
      for (let i = 0; i < 8; i++) nextCP[i] = cp[turn.cp[i]];
    }
    const cp = permutationRank(cornerPath[split], 0, 8);
    if (cornersLower(0, cp) >= limit) return;
    for (; cachedDepth < split; cachedDepth++) {
      const turn = turns[path[cachedDepth]];
      const ep = edgePath[cachedDepth];
      const nextEP = edgePath[cachedDepth + 1];
      for (let i = 0; i < 12; i++) nextEP[i] = ep[turn.ep[i]];
    }
    const ep = permutationRank(edgePath[split], 0, 8);
    const sp = permutationRank(edgePath[split], 8, 4);
    const lower = Math.max(prCS[cp * 24 + sp], prES[ep * 24 + sp],
      prCE[cp * 70 + edgeComb[ep]], prEC[ep * 70 + edgeComb[cp]]);
    for (let length = Math.max(lower, pendingLength); length < limit; length++) {
      pendingLength = length;
      if (search2(cp, ep, sp, length, last, split)) {
        adopt(normalized(translate(Array.from(path.subarray(0, split + length)), view)));
        return;
      }
      if (paused) return;
    }
  }

  function syncPath(length: number) {
    for (let depth = 0; depth < length; depth++) {
      const move = wasmState[15 + depth];
      if (move === path[depth]) continue;
      cachedDepth = Math.min(cachedDepth, depth);
      cachedCornerDepth = Math.min(cachedCornerDepth, depth);
      cachedAxes = Math.min(cachedAxes, depth);
      path[depth] = move;
    }
  }

  function checkAxes(depth: number, co: number, code: number) {
    syncPath(depth);
    for (; cachedAxes < depth; cachedAxes++) {
      const parent = axes[cachedAxes];
      const child = axes[cachedAxes + 1];
      const move = path[cachedAxes];
      for (let axis = 1; axis < 3; axis++) nextAxis(parent, child, axis, move);
      child[9] = fullCornerPerm[parent[9] * 18 + move];
    }
    return Number(bound(axes[depth], bestLength - 1 - view.pre.length - depth, code, co));
  }

  function search1() {
    wasmAxisBound = checkAxes;
    wasmState.set(pending1, 0);
    let savedLeaf = pending1[split] === -1;
    if (savedLeaf) {
      for (let depth = 0; depth < split; depth++) {
        wasmState[15 + depth] = (pending1[depth] >>> 18) & 31;
      }
    }
    while (true) {
      wasmState[30] = 0;
      wasmState[31] = workLimit - work;
      wasmState[32] = improvement ? Math.max(0, bestLength - 11 - view.pre.length) : 0xffffffff;
      let status = 1;
      if (!savedLeaf) {
        if (profileKernels) kernelMeasurements.publish(0);
        status = wasmStep(wasmConfig, wasmCursor, view.co, view.eo, view.sl, split,
          axes[0][3], axes[0][4], axes[0][5], axes[0][6], axes[0][7], axes[0][8], axes[0][9],
          bestLength - 1 - view.pre.length);
        if (profileKernels) kernelMeasurements.publish([1, wasmState[30]]);
      }
      work += wasmState[30];
      phase1Moves += wasmState[30];
      if (status !== 1) {
        paused = status === 2;
        break;
      }
      syncPath(split);
      completePhase1(split ? moveFaces[path[split - 1]] : 6);
      if (stopOnFirstSolve && bestLength !== 31) { paused = false; break; }
      wasmState[split] = 0xffffffff;
      if (paused) break;
      savedLeaf = false;
      pendingLength = 0;
      pending2.fill(0);
    }
    pending1.set(wasmState.subarray(0, MAX_SPLIT + 1));
  }

  function project(item, cube, pre) {
    const co = orientationRank(cube.co, 3);
    const eo = orientationRank(cube.eo, 2);
    const sl = sliceRank(cube.ep);
    const distance = g1Code(co, eo, sl);
    const from = lower(distance);
    return { ...item, cube, pre, co, eo, sl, lower: from };
  }
  const views = viewsOf(facelets).map((item) => project(item, item.cube, []));
  type View = typeof views[number];
  type Job = { item: View; depth: number };
  // Each compact job stores its pre-moves in base 19, then split and lower bound in nibbles.
  function jobPriority(job: number, improve: boolean) {
    const code = job >>> 8;
    const pre = code === 0 ? 0 : code < 19 ? 1 : code < 361 ? 2 : 3;
    const depth = (job >>> 4) & 15;
    return depth + pre * 1.10 + (depth - (job & 15)) * 0.35 +
      (pre !== 0 && !improve ? 0.50 : 0);
  }
  function createLane(item: View, improve: boolean) {
    const jobs: number[] = [];
    function add(cube: Cube, code: number, pre: number, last: number) {
      if (pre === 0 || !(subgroupMask & (1 << (code % 19 - 1)))) {
        const from = pre === 0 ? item.lower : project(item, cube, []).lower;
        const end = pre === 3 ? 9 : improve ? MAX_SPLIT - pre : Math.min(11 - pre, from + 1);
        for (let depth = from; depth <= end; depth++) {
          jobs.push((code << 8) | (depth << 4) | from);
        }
      }
      if (pre === (improve ? PRE_DEPTH : 2)) return;
      for (const move of next1[last]) {
        add(product(turns[move], cube), code * 19 + move + 1, pre + 1, moveFaces[move]);
      }
    }
    add(item.cube, 0, 0, 6);
    jobs.sort((a, b) => jobPriority(a, improve) - jobPriority(b, improve));
    return {
      jobs: Uint32Array.from(jobs), next: 0, used: 0, length: 0,
      phase1: new Int32Array(MAX_SPLIT + 1),
      phase2: new Int32Array(path.length),
      current: undefined as Job | undefined,
    };
  }
  const lanes: (ReturnType<typeof createLane> | undefined)[] = views.map(() => undefined);
  const exhausted = new Uint8Array(views.length);

  function decodeJob(item: View, encoded: number): Job {
    const pre: number[] = [];
    for (let code = encoded >>> 8; code > 0; code = Math.floor(code / 19)) {
      pre.push(code % 19 - 1);
    }
    let cube = item.cube;
    for (let i = pre.length - 1; i >= 0; i--) cube = product(turns[pre[i]], cube);
    return {item: pre.length ? project(item, cube, pre) : item, depth: (encoded >>> 4) & 15};
  }

  function run(job: Job, cap: number) {
    view = job.item;
    split = job.depth;
    work = 0;
    workLimit = cap;
    paused = false;
    cachedDepth = 0;
    cachedCornerDepth = 0;
    cachedAxes = 0;
    if (improvement) projectAll(view.cube, axes[0]);
    cornerPath[0].set(view.cube.cp);
    edgePath[0].set(view.cube.ep);
    search1();
    cubeWork += work;
  }

  function advanceView(index: number, credit: number) {
    if (exhausted[index]) return 0;
    const lane = lanes[index] ??= createLane(views[index], improvement);
    const start = cubeWork;
    while (lane.next < lane.jobs.length && cubeWork - start < credit && bestLength > (improvement ? targetLength : 15)) {
      const job = lane.current ??= decodeJob(views[index], lane.jobs[lane.next]);
      if (job.depth + job.item.pre.length < bestLength) {
        const cap = improvement ? SET_BUDGET : job.item.pre.length === 0 ? 120_000 : 14_000;
        pending1 = lane.phase1;
        pending2 = lane.phase2;
        pendingLength = lane.length;
        run(job, Math.min(cap - lane.used, credit - (cubeWork - start)));
        lane.used += work;
        lane.length = pendingLength;
        if (paused && lane.used < cap) break;
      }
      lane.next++;
      lane.current = undefined;
      lane.used = 0;
      lane.length = 0;
      lane.phase1.fill(0);
      lane.phase2.fill(0);
    }
    if (lane.next === lane.jobs.length) {
      exhausted[index] = 1;
      lanes[index] = undefined;
    }
    return cubeWork - start;
  }


  function adopt(candidate: number[]) {
    if (!solvedBy(root, candidate)) throw new Error('Candidate does not solve its input cube');
    if (candidate.length >= bestLength) return;
    best = candidate;
    bestLength = best.length;
    if (onAdopt) onAdopt(best);
  }
  if (solvedBy(root, [])) { bestLength = 0; if (onAdopt) onAdopt(best); }

  function open(credit: number, allowance: number = credit + FIRST_SOLUTION_RESERVE * 3) {
    const start = cubeWork;
    const allowanceCap = Math.max(0, allowance);
    const shallow = Math.min(credit, SHALLOW_CREDIT, allowanceCap);
    for (let index = 0; index < lanes.length; index++) advanceView(index, Math.floor(shallow / lanes.length));
    lanes.fill(undefined);
    exhausted.fill(0);
    if (bestLength !== 31) {
      const end = start + Math.min(credit, allowanceCap);
      for (let depth = 11; credit > SHALLOW_CREDIT && depth <= 12 && bestLength > 15 && cubeWork < end; depth++) {
        for (const item of views) {
          if (bestLength <= 15 || cubeWork >= end) break;
          if (item.lower > depth) continue;
          pending1 = new Int32Array(MAX_SPLIT + 1);
          pending2 = new Int32Array(path.length);
          pendingLength = 0;
          run({item, depth}, Math.min(300_000, end - cubeWork));
        }
      }
      return cubeWork - start;
    }
    // The scheduler's allowance preserves FIRST_SOLUTION_RESERVE for every other
    // unresolved case. Cap the first slice by the remaining allowance and return
    // actual work so unused rescue credit goes back to the pool on the first solve.
    finish(Math.min(FIRST_SOLUTION_RESERVE, Math.max(0, allowance - (cubeWork - start))));
    if (bestLength === 31) finish(Math.min(allowance, credit + FIRST_SOLUTION_RESERVE * 3) - (cubeWork - start));
    // Unresolved after the fallback allowance: return without throwing so
    // later cases still receive answers; advance() may complete it later.
    return cubeWork - start;
  }

  let fallbackView = 0;
  let fallbackDepth = -1;
  let fallbackStarted = false;
  const fallbackPending1 = new Int32Array(MAX_SPLIT + 1);
  const fallbackPending2 = new Int32Array(path.length);
  let fallbackPendingLength = 0;
  function finish(allowance: number) {
    if (bestLength !== 31) return 0;
    const start = cubeWork;
    const fallbackEnd = cubeWork + Math.max(0, allowance);
    const savedPending1 = pending1;
    const savedPending2 = pending2;
    const savedPendingLength = pendingLength;
    pending1 = fallbackPending1;
    pending2 = fallbackPending2;
    pendingLength = fallbackPendingLength;
    stopOnFirstSolve = true;
    try {
      while (fallbackView < views.length && bestLength === 31 && cubeWork < fallbackEnd) {
        const view = views[fallbackView];
        if (fallbackDepth < view.lower) { fallbackDepth = view.lower; fallbackStarted = false; }
        if (fallbackDepth > MAX_SPLIT) { fallbackView++; fallbackDepth = -1; fallbackStarted = false; continue; }
        if (!fallbackStarted) {
          pending1.fill(0);
          pending2.fill(0);
          pendingLength = 0;
          fallbackStarted = true;
        }
        run({item: view, depth: fallbackDepth}, fallbackEnd - cubeWork);
        if (!paused) { fallbackDepth++; fallbackStarted = false; }
      }
    } finally {
      stopOnFirstSolve = false;
      fallbackPendingLength = pendingLength;
      pending1 = savedPending1;
      pending2 = savedPending2;
      pendingLength = savedPendingLength;
    }
    return cubeWork - start;
  }

  let laneIndex = 0;
  function advance(credit: number, target: number) {
    targetLength = target;
    improvement = true;
    const start = cubeWork;
    while (bestLength > target && cubeWork - start < credit && exhausted.includes(0)) {
      advanceView(laneIndex, Math.min(250_000, credit - (cubeWork - start)));
      laneIndex = (laneIndex + 1) % lanes.length;
    }
    if (bestLength <= 15) lanes.fill(undefined);
    return cubeWork - start;
  }

  function endgame(credit: number) {
    if (bestLength <= 15 || h0 > 15) return 0;
    const {used, solution} = probeSolved(root, 15, credit);
    if (solution) adopt(normalized(solution));
    return used;
  }

  const improvementLanes: typeof lanes = [];
  function stats() {
    let jobsDone = 0;
    let jobsTotal = 0;
    for (let index = 0; index < views.length; index++) {
      // Phase A has cleared the shallow lanes. Keep the improvement lane's progress after advance releases it.
      const lane = improvementLanes[index] ??= lanes[index] ?? createLane(views[index], true);
      if (!exhausted[index] && bestLength > 15) lanes[index] ??= lane;
      jobsTotal += lane.jobs.length;
      jobsDone += exhausted[index] ? lane.jobs.length : lane.next;
    }
    return {bestLength, jobsDone, jobsTotal, exhausted: !exhausted.includes(0)};
  }

  return {open, finish, advance, advanceView, endgame, h0, stats,
    get moves() {return best;},
    get solved() {return bestLength !== 31;},
    active(target: number) {return bestLength > target && exhausted.includes(0);}};
}

export {createSearch, probeSolved, solvedMitm, decode, solved, solvedBy, next1, moveFaces,
  product, turns, corners, edges, faces, normals, stickerIndex, viewsOf, rotateCube};

let stagingRoot: {fd: number; ino: bigint; dev: bigint; uid: bigint; name: string; outputFd: number} | undefined;

function getStagingRoot(outputDir: string) {
  if (stagingRoot) return stagingRoot;
  const uid = BigInt(process.getuid());
  const outputFd = openSync(outputDir,
    constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK | constants.O_DIRECTORY);
  const name = 'staging-' + process.pid;
  const rootPath = '/proc/self/fd/' + outputFd + '/' + name;
  let fd: number | undefined;
  let ownedRoot: BigIntStats | undefined;
  try {
    if (!fstatSync(outputFd, {bigint: true}).isDirectory()) throw new Error('Invalid output directory');
    // The runner gives this process a fresh 0777 output mount with a single writer.
    // The same UID is one principal. Verify ownership on pinned fds and reject name mismatches.
    // The grader's watcher (another uid) meters /output while the program runs and
    // treats a directory it cannot enter for over 2s as a breach, so the staging
    // root is 0755 from creation: readable/enterable by any user, writable only by
    // its owner, which still bars other uids from replacing entries inside it.
    mkdirSync(rootPath, {mode: 0o755});
    fd = openSync(rootPath,
      constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK | constants.O_DIRECTORY);
    const openedStat = fstatSync(fd, {bigint: true});
    if (!openedStat.isDirectory() || openedStat.uid !== uid) throw new Error('Invalid staging directory owner');
    ownedRoot = openedStat;
    fchmodSync(fd, 0o755);
    const rootStat = fstatSync(fd, {bigint: true});
    if ((rootStat.mode & 0o022n) !== 0n || (rootStat.mode & 0o055n) !== 0o055n) {
      throw new Error('Invalid staging directory permissions');
    }
    const namedStat = lstatSync(rootPath, {bigint: true});
    if (namedStat.ino !== rootStat.ino || namedStat.dev !== rootStat.dev || namedStat.uid !== rootStat.uid) {
      ownedRoot = undefined;
      throw new Error('Staging directory was replaced');
    }
    stagingRoot = {fd, ino: rootStat.ino, dev: rootStat.dev, uid: rootStat.uid, name, outputFd};
    return stagingRoot;
  } catch (error) {
    if (ownedRoot) {
      try {
        const namedStat = lstatSync(rootPath, {bigint: true});
        if (namedStat.ino === ownedRoot.ino && namedStat.dev === ownedRoot.dev && namedStat.uid === uid) {
          rmdirSync(rootPath);
        }
      } catch {}
    }
    if (fd !== undefined) {
      try { closeSync(fd); } catch {}
    }
    try { closeSync(outputFd); } catch {}
    throw error;
  }
}

function removeStagingRoot() {
  if (!stagingRoot) return;
  const {fd, ino, dev, uid, name, outputFd} = stagingRoot;
  stagingRoot = undefined;
  const stagingPath = '/proc/self/fd/' + fd;
  try {
    for (const name of readdirSync(stagingPath)) {
      const entryPath = stagingPath + '/' + name;
      try {
        if (lstatSync(entryPath, {bigint: true}).uid === uid) unlinkSync(entryPath);
      } catch {}
    }
  } catch {}
  try {
    const rootPath = '/proc/self/fd/' + outputFd + '/' + name;
    const tombPath = rootPath + '-remove';
    renameSync(rootPath, tombPath);
    const namedStat = lstatSync(tombPath, {bigint: true});
    if (namedStat.ino === ino && namedStat.dev === dev && namedStat.uid === uid) rmdirSync(tombPath);
    else renameSync(tombPath, rootPath);
  } catch {}
  try { closeSync(fd); } catch {}
  try { closeSync(outputFd); } catch {}
}

function main() {
const TOTAL = 62_000_000;
const SLICE0 = 500_000;
const SLICE_MAX = 4_000_000;
const ROUND_BUDGET = 6_000_000;
const COVERAGE_BUDGET = 6_000_000;
const SMOOTH_UNITS = 2_000_000;
const SMOOTH_JOBS = 50;
const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
function readFacelets(id: string) {
  const invalid = () => { throw new Error(id); };
  try {
    return readFaceletsChecked(id, invalid);
  } catch (error) {
    if (error instanceof Error && error.message === id) throw error;
    invalid();
  }
}
function readFaceletsChecked(id: string, invalid: () => never) {
  const rootFd = openSync(inputDir,
    constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK | constants.O_DIRECTORY);
  let caseFd;
  let fd;
  try {
    if (!fstatSync(rootFd).isDirectory()) invalid();
    caseFd = openSync('/proc/self/fd/' + rootFd + '/' + id,
      constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK | constants.O_DIRECTORY);
    if (!fstatSync(caseFd).isDirectory()) invalid();
    fd = openSync('/proc/self/fd/' + caseFd + '/cube.txt',
      constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  } catch (error) {
    if (caseFd !== undefined) closeSync(caseFd);
    closeSync(rootFd);
    throw error;
  }
  closeSync(caseFd);
  closeSync(rootFd);
  try {
    const stat = fstatSync(fd);
    if (!stat.isFile() || stat.size > 4096) invalid();
    const chunks = [];
    let total = 0;
    for (;;) {
      const chunk = Buffer.alloc(1024);
      const read = readSync(fd, chunk, 0, chunk.length, null);
      if (read === 0) break;
      total += read;
      if (total > 4096) invalid();
      chunks.push(chunk.subarray(0, read));
    }
    const facelets = Buffer.concat(chunks).toString('utf8').trim();
    if (facelets.length !== 54 || !/^[URFDLB]{54}$/.test(facelets)) invalid();
    if ([4, 13, 22, 31, 40, 49].some((at, face) => facelets[at] !== faces[face])) invalid();
    let cube;
    try { cube = decode(facelets); } catch { invalid(); }
    const permutationParity = (perm: Uint8Array) => {
      const seen = new Set(perm);
      if (seen.size !== perm.length) invalid();
      let parity = 0;
      for (let i = 0; i < perm.length; i++)
        for (let j = i + 1; j < perm.length; j++) if (perm[i] > perm[j]) parity ^= 1;
      return parity;
    };
    if (cube.co.reduce((sum, value) => sum + value, 0) % 3 !== 0) invalid();
    if (cube.eo.reduce((sum, value) => sum + value, 0) % 2 !== 0) invalid();
    if (permutationParity(cube.cp) !== permutationParity(cube.ep)) invalid();
    return facelets;
  } finally {
    closeSync(fd);
  }
}
const lastWritten = Array.from({length: 10}, () => -1);
let stagingCounter = 0;
const searches = Array.from({length: 10}, (_, index) => {
  const id = 'i' + String(index + 1).padStart(3, '0');
  const search = createSearch(readFacelets(id), (moves) => {
    if (moves.length === lastWritten[index]) return;
    writeSolution(id, moves);
    lastWritten[index] = moves.length;
  });
  return {id, index, search};
});

function writeSolution(id: string, solution: number[]) {
  try {
    writeSolutionChecked(id, solution);
  } catch {
    throw new Error(id);
  }
}
function writeSolutionChecked(id: string, solution: number[]) {
  const moves = solution.map(m => faces[moveFaces[m]] + ['', '2', "'"][m % 3]);
  const {fd: rootFd, outputFd} = getStagingRoot(outputDir);
  const caseViaRoot = '/proc/self/fd/' + outputFd + '/' + id;
  mkdirSync(caseViaRoot, {mode: 0o755, recursive: true});
  const caseFd = openSync(caseViaRoot,
    constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK | constants.O_DIRECTORY);
  try {
    const uid = BigInt(process.getuid());
    const openedStat = fstatSync(caseFd, {bigint: true});
    if (!openedStat.isDirectory() || openedStat.uid !== uid) throw new Error('Invalid case directory owner');
    fchmodSync(caseFd, 0o755);
    const caseStat = fstatSync(caseFd, {bigint: true});
    if ((caseStat.mode & 0o022n) !== 0n) throw new Error('Invalid case directory permissions');
    const namedStat = lstatSync(caseViaRoot, {bigint: true});
    if (namedStat.ino !== caseStat.ino || namedStat.dev !== caseStat.dev || namedStat.uid !== caseStat.uid) {
      throw new Error('Case directory was replaced');
    }
    const casePath = '/proc/self/fd/' + caseFd;
    const temporaryPath = '/proc/self/fd/' + rootFd + '/solution-' + stagingCounter++ + '.tmp';
    const payload = Buffer.from(moves.join(' ') + '\n', 'utf8');
    let ownedInode: bigint | undefined;
    try {
      const fd = openSync(temporaryPath, 'wx');
      try {
        const tempStat = fstatSync(fd, {bigint: true});
        if (tempStat.uid !== uid) throw new Error('Invalid staging file owner');
        ownedInode = tempStat.ino;
        fchmodSync(fd, 0o644);
        let written = 0;
        while (written < payload.length) {
          const count = writeSync(fd, payload, written, payload.length - written, written);
          if (count <= 0) throw new Error('Short write');
          written += count;
        }
        if (fstatSync(fd).size !== payload.length) throw new Error('Short write');
      } finally {
        closeSync(fd);
      }
      const tempStat = lstatSync(temporaryPath, {bigint: true});
      if (tempStat.ino !== ownedInode || tempStat.uid !== uid) {
        throw new Error('Staging file was replaced');
      }
      renameSync(temporaryPath, casePath + '/solution.txt');
    } catch (error) {
      try {
        if (ownedInode !== undefined) {
          const tempStat = lstatSync(temporaryPath, {bigint: true});
          if (tempStat.ino === ownedInode && tempStat.uid === uid) unlinkSync(temporaryPath);
        }
      } catch {}
      throw error;
    }
  } finally {
    closeSync(caseFd);
  }
}
function writeChangedSolutions() {
  for (const {id, index, search} of searches) {
    if (!search.solved) continue;
    const moves = search.moves;
    if (moves.length === lastWritten[index]) continue;
    writeSolution(id, moves);
    lastWritten[index] = moves.length;
  }
}

let work = 0;
measurements.publish({phase: 'opening-start', phase1Moves, phase2Moves});
for (const [index, {search}] of searches.entries()) {
  const unresolvedEarlier = searches.slice(0, index).filter(({search: earlier}) => !earlier.solved).length;
  const protectedCases = unresolvedEarlier + (searches.length - index);
  const credit = Math.min(PHASE1_CREDIT, TOTAL - work - FIRST_SOLUTION_RESERVE * protectedCases);
  const allowance = TOTAL - work - FIRST_SOLUTION_RESERVE * (protectedCases - 1);
  work += search.open(Math.max(0, credit), allowance);
  writeChangedSolutions();
}
const byH0 = (a: typeof searches[number], b: typeof searches[number]) =>
  a.search.h0 - b.search.h0 || a.index - b.index;

const ranked = searches.slice().sort(byH0);
const unresolvedCount = () => searches.filter(({search}) => !search.solved).length;
const improvementCap = () => TOTAL - FIRST_SOLUTION_RESERVE * unresolvedCount();
measurements.publish({phase: 'endgame-start', phase1Moves, phase2Moves, work});
for (const {search} of ranked) {
  if (work >= improvementCap()) break;
  work += search.endgame(Math.min(300_000, improvementCap() - work));
}
writeChangedSolutions();
const phaseBUnits = searches.map(() => 0);
const activeAt18 = searches.filter(({search}) => search.active(15) && search.moves.length === 18).length;
const broadRounds = activeAt18 >= 3 ? 3 : 0;
const branch = broadRounds ? 'broad' : 'direct';
measurements.publish({phase: 'race-start', phase1Moves, phase2Moves, work, activeAt18, branch});
let racingSlice = broadRounds ? SLICE0 * 2 : SLICE0;
for (let roundIndex = 0; work < improvementCap(); roundIndex++) {
  const active = searches.filter(({search}) => search.active(15));
  if (active.length === 0) break;
  const broad = roundIndex < broadRounds;
  const slice = broad ? SLICE0 : racingSlice;
  const round = broad ? active : active.map(({index, search}) => {
    const {bestLength, jobsDone, jobsTotal} = search.stats();
    const estRemaining = (jobsTotal - jobsDone) * (phaseBUnits[index] + SMOOTH_UNITS) / (jobsDone + SMOOTH_JOBS);
    return {index, search, bestLength, estRemaining};
  }).sort((a, b) => b.bestLength - a.bestLength || a.estRemaining - b.estRemaining || a.index - b.index);
  const roundStart = work;
  let roundEnd = Math.min(improvementCap(), roundStart + (broad ? COVERAGE_BUDGET : ROUND_BUDGET));
  for (const {index, search} of round) {
    if (work === roundEnd) {
      if (roundIndex !== 0 || broad || work === improvementCap()) break;
      roundEnd = Math.min(improvementCap(), roundStart + COVERAGE_BUDGET);
    }
    const used = search.advance(Math.min(slice, roundEnd - work), 15);
    phaseBUnits[index] += used;
    work += used;
  }
  writeChangedSolutions();
  if (work === roundStart) break;
  if (!broad) racingSlice = Math.min(SLICE_MAX, racingSlice * 2);
}
let pending = searches.filter(({search}) => !search.solved);
// Cap total reserves at the actual remaining budget: opening may already have
// spent part of the reserve pool, so a fresh full reserve per case could
// over-reserve and deadlock the pass with credit unused.
const reservePerCase = pending.length > 0
  ? Math.min(FIRST_SOLUTION_RESERVE, Math.floor(Math.max(0, TOTAL - work) / pending.length))
  : 0;
const reserveLeft = searches.map(() => reservePerCase);
while (pending.length > 0) {
  const passStartWork = work;
  for (const {index, search} of pending) {
    if (search.solved) continue;
    let reservedForOthers = 0;
    for (const other of pending) {
      if (other.index !== index && !other.search.solved) reservedForOthers += reserveLeft[other.index];
    }
    const allowance = Math.max(0, TOTAL - work - reservedForOthers);
    const spent = search.finish(allowance);
    work += spent;
    reserveLeft[index] = Math.max(0, reserveLeft[index] - spent);
    writeChangedSolutions();
  }
  pending = searches.filter(({search}) => !search.solved);
  if (pending.length === 0 || work >= TOTAL || work === passStartWork) break;
}
for (const {id, search} of searches) {
  if (!search.solved) throw new Error(id);
}
measurements.publish({phase: 'search-end', phase1Moves, phase2Moves, work});
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    main();
  } catch (error) {
    console.error(error instanceof Error ? error.message : 'Entry failed');
    process.exitCode = 1;
  } finally {
    removeStagingRoot();
  }
}
