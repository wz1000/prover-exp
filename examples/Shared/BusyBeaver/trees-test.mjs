import assert from "node:assert/strict";
import {execute, machine} from "./trees.mjs";
import {replay} from "./replay.mjs";

const source = `
start boop cycle
cycle . . : . : . 1 ~ : 0 < print 0 > print ~ print print . . : . 1 !2 print cycle
print emit boop
emit ?return?more
more beep - emit
`;
const result = execute(source, "start", [], 10);
const m = machine(source);
assert.deepEqual(result.outputs, [0, 2, 2, 3, 1, 0, 2, 2, 3, 1]);
assert.deepEqual(replay(m, 10).outputs, result.outputs);
