import assert from "node:assert/strict";
import {compile, parse} from "./binary.mjs";

const library = `
drop A?return?dropBoth
dropBoth drop drop
save A?saveLeaf?savePair
saveLeaf B0 B1
savePair B1 B1 save save
other A?otherLeaf?otherPair
otherLeaf C0 C1
otherPair C1 C1 other other
copy A?copyLeaf?copyPair
copyLeaf B0 B1 C0 C1
copyPair B1 B1 C1 C1 copy copy
restore B?return?unpackB
unpackB B?zeroB?oneB
zeroB A0 restore
oneB A1 restore
retrieve C?return?unpackC
unpackC C?zeroC?oneC
zeroC A0 retrieve
oneC A1 retrieve
pick copy restore retrieve
swap save other restore retrieve
bury save drop restore
left A?nil?bury
right A?nil?drop
nil A0
`;

export function lower(source) {
  const forms = {".": "A0", ":": "A1", "-": "drop", "~": "swap", "<": "left", ">": "right"};
  function expand(op) {
    if (op[0] === "?") return "A" + op;
    if (/^\d+$/.test(op)) return "save ".repeat(Number(op)) + "pick";
    if (/^!\d+$/.test(op)) return "bury ".repeat(Number(op.slice(1)));
    return forms[op] ?? op;
  }
  const code = parse(source);
  const lines = [...code].map(([name, ops]) => name + " " + ops.map(expand).join(" "));
  return library + lines.join("\n");
}

export const machine = source => compile(lower(source), "ABC");

export function number(n) {
  let x = null;
  while (n-- > 0) x = [null, x];
  return x;
}

export function length(x) {
  let n = 0;
  while (x) { x = x[1]; n++; }
  return n;
}

// Trees have a single leaf, represented by null. The last array entry is on top.
export function execute(source, entry, input, intervals = Infinity, limit = 10_000_000) {
  const code = parse(source);
  const stack = input.slice().reverse(), outputs = [], calls = [];
  let ops = code.get(entry), i = 0, beeps = 0, started = false;
  for (let steps = 0; steps < limit; steps++) {
    if (i === ops.length) {
      if (!calls.length) return {stack: stack.reverse(), outputs, steps};
      [ops, i] = calls.pop();
      continue;
    }
    let op = ops[i++];
    if (op[0] === "?") {
      const [, zero, pair] = op.split("?");
      const x = stack.pop();
      assert.notEqual(x, undefined);
      if (x) stack.push(x[1], x[0]);
      op = x ? pair : zero;
    }
    if (code.has(op)) {
      if (i < ops.length) calls.push([ops, i]);
      ops = code.get(op);
      i = 0;
    } else if (op === "return") i = ops.length;
    else if (op === ".") stack.push(null);
    else if (op === ":") {
      const x = stack.pop(), y = stack.pop();
      assert.notEqual(y, undefined);
      stack.push([x, y]);
    } else if (op === "~") {
      const x = stack.pop(), y = stack.pop();
      assert.notEqual(y, undefined);
      stack.push(x, y);
    } else if (op === "<" || op === ">") {
      const x = stack.pop();
      assert.notEqual(x, undefined);
      stack.push(x ? x[Number(op === ">")] : null);
    } else if (op === "-") assert.notEqual(stack.pop(), undefined);
    else if (op === "beep") beeps++;
    else if (op === "boop") {
      if (started) outputs.push(beeps);
      if (outputs.length === intervals) return {outputs, steps};
      started = true;
      beeps = 0;
    } else if (op[0] === "!") {
      const n = Number(op.slice(1));
      assert(stack.length > n);
      stack.splice(stack.length - n - 1, n);
    } else {
      assert(/^\d+$/.test(op) && Number(op) < stack.length, op);
      stack.push(stack.at(-1 - Number(op)));
    }
  }
  throw new Error("tree interpreter limit");
}
