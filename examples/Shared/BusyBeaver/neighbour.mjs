import assert from "node:assert/strict";

function recency(size) {
  const newer = Int32Array.from({length: size}, (_, i) => i - 1);
  const older = Int32Array.from({length: size}, (_, i) => i + 1);
  older[size - 1] = -1;
  const stamp = new Uint32Array(size);
  let front = 0;

  return (guest, time) => {
    const a = newer[guest], b = older[guest];
    const output = b < 0 ? 0 : stamp[b];
    if (guest !== front) {
      older[a] = b;
      if (b >= 0) newer[b] = a;
      newer[guest] = -1;
      older[guest] = front;
      newer[front] = guest;
      front = guest;
    }
    stamp[guest] = time;
    return output;
  };
}

const rounds = 1024;
const tables = 9 ** 4;
const width = 2 * rounds + 1;
const tape = new Uint8Array(width * tables);
const heads = Int32Array.from({length: tables}, (_, i) => i * width + rounds);
const states = new Uint8Array(tables);
const rules = new Uint8Array(4 * tables);
const visit = recency(2 * tables);
const windows = Array.from({length: 4}, () => new Uint32Array(rounds + 1));

for (let i = 0; i < tables; i++) {
  let code = i;
  for (let slot = 0; slot < 4; slot++) {
    rules[4 * i + slot] = code % 9;
    code = Math.floor(code / 9);
  }
}

for (let t = 1; t <= rounds; t++) {
  const counts = windows[Math.floor((t - 1) / 256)];
  for (let i = 0; i < tables; i++) {
    const state = states[i];
    if (state === 2) continue;
    counts[visit(2 * i + state, t)]++;
    const head = heads[i];
    const rule = rules[4 * i + 2 * state + tape[head]];
    states[i] = rule >> 2;
    if (rule === 8) continue;
    tape[head] = rule & 1;
    heads[i] += (rule & 2) ? 1 : -1;
  }
}

const report = windows.map((counts, i) => ({
  through: 256 * (i + 1),
  sixes: counts[6],
  smallestOther: counts.findIndex((count, value) => count > 0 && value !== 6)
}));
assert.deepEqual(report.map(row => row.smallestOther), [0, 241, 497, 757]);
assert.deepEqual(report.map(row => row.sixes), [5647, 65, 60, 40]);
console.table(report);
