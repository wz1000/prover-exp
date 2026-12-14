import assert from "node:assert/strict";
import {compile} from "./binary.mjs";
import {replay} from "./replay.mjs";

const stacks = [..."ABCD"].map(() => []);
const actions = [], expected = [];
function read(i) {
  actions.push("read" + "ABCD"[i]);
  expected.push(stacks[i].pop() ?? 0);
}
let seed = 1;
for (let i = 0; i < 256; i++) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  const index = (seed >>> 29) & 3;
  if (seed & 0x80000000) {
    read(index);
  } else {
    const bit = seed >>> 25 & 1;
    actions.push("ABCD"[index] + bit);
    stacks[index].push(bit);
  }
}
for (const [i, stack] of stacks.entries()) while (stack.length) read(i);

const machine = compile(`
start boop repeat
repeat trial repeat
trial ${actions.join(" ")}
readA A?finish?single
readB B?finish?single
readC C?finish?single
readD D?finish?single
single beep finish
finish boop
`);
assert.deepEqual(replay(machine, expected.length * 2).outputs, expected.concat(expected));
console.log("Replayed two passes over", actions.length, "stack operations");
