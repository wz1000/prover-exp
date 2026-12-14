import assert from "node:assert/strict";
import {guests} from "./guests.mjs";
import {execute, length, machine, number} from "./trees.mjs";
import {replay} from "./replay.mjs";

const unit = number(1);
const bit = b => b ? unit : null;
function list(xs, f) {
  return xs.reduceRight((tail, x) => [f(x), tail], null);
}
function height(x) {
  return x ? 1 + Math.max(height(x[0]), height(x[1])) : 0;
}
function encode(table, flags) {
  const n = table.length / 2, d = Math.ceil(Math.log2(n + 1));
  const path = q => list([...q.toString(2).padStart(d, "0")], b => bit(+b));
  function rule(i) {
    const k = table[i] ?? 4 * n;
    return [bit(flags[i]), [bit(k & 1), [bit(k & 2), path(k >> 2)]]];
  }
  function fill(i, level) {
    return level ? [fill(i * 2, level - 1), fill(i * 2 + 1, level - 1)]
      : [rule(2 * i), rule(2 * i + 1)];
  }
  return [path(0), fill(0, d)];
}

for (const [n, count] of [1, 2, 5, 26, 677].entries()) {
  const {stack: [xs]} = execute(guests, "trees", [number(n)]);
  const seen = new Set();
  for (let ys = xs; ys; ys = ys[1]) {
    seen.add(JSON.stringify(ys[0]));
    assert(height(ys[0]) <= n);
  }
  assert.equal(length(xs), count);
  assert.equal(seen.size, count);
}

function compare(table, flags, rounds) {
  const m = encode(table, flags);
  assert(height(m) <= 2 * Math.ceil(Math.log2(1 + table.length / 2)) + 6);
  let q = 0, x = 0;
  const ones = new Set();
  for (let t = 1; t <= rounds; t++) {
    const i = 2 * q + Number(ones.has(x));
    const {stack} = execute(guests, "ring", [number(t), m]);
    assert.deepEqual(stack, [bit(flags[i])]);
    const k = table[i] ?? 2 * table.length;
    if (k & 1) ones.add(x);
    else ones.delete(x);
    x += k & 2 ? -1 : 1;
    q = k >> 2;
  }
}
for (let t = 0; t < 9 ** 4; t++) {
  const table = Array.from({length: 4}, (_, i) => Math.floor(t / 9 ** i) % 9);
  compare(table, [true, false, false, true], 8);
}
compare([5, 10, 9, 5, 15, 18, 3, 14, 20, 2], [true, false, true], 128);

const small = guests + `
start boop loop
loop . . : . : trees show boop loop
show ?return?found
found - beep show
`;
assert.deepEqual(replay(machine(small), 1, 50_000_000).outputs, [5]);
console.log("Checked 6,561 tables, five catalogues and one binary replay");
