import assert from "node:assert/strict";

const table = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_0RB0LA";
const rules = table.split("_").flatMap(row => [row.slice(0, 3), row.slice(3)])
  .map(([bit, move, state]) => ({
    bit: Number(bit),
    delta: move === "L" ? -1 : 1,
    next: "ABCDE".indexOf(state)
  }));

const tape = new Uint8Array(1 << 16);
let head = tape.length / 2;
let state = 0;
let steps = 0;
let beeps = 0;
let rightmost = -Infinity;

function step() {
  const slot = 2 * state + tape[head];
  const rule = rules[slot];
  if (!rule) throw new Error("Head outside the simulated tape");
  rightmost = Math.max(rightmost, head);
  if (slot === 3) beeps++;
  tape[head] = rule.bit;
  head += rule.delta;
  state = rule.next;
  steps++;
  return slot;
}

function checkBoundary() {
  assert.equal(state, 4);
  assert.ok(tape.subarray(0, head).every(bit => bit === 0));
  assert.equal(tape.subarray(head, head + 10).join(""), "0010010010");
}

const firstBoop = 47_176_870;
const period = 985;
while (steps < firstBoop - 1) {
  if (step() === 8) throw new Error("Earlier boop");
}
checkBoundary();
const start = head;
rightmost = -Infinity;
beeps = 0;
assert.equal(step(), 8);
for (let i = 1; i < period; i++) {
  if (step() === 8) throw new Error("Intermediate boop");
}
assert.equal(steps + 1, firstBoop + period);
assert.equal(rightmost, start + 9);
assert.equal(head, start - 45);
assert.equal(beeps, 399);
checkBoundary();
assert.equal(step(), 8);
console.log({table, firstBoop, period, output: beeps, score: steps});
