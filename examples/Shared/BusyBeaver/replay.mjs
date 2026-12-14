import assert from "node:assert/strict";

export function replay({table, beep, boop}, count, limit = 10_000_000) {
  for (const row of table) {
    assert.equal(row.length, 2);
    for (const [bit, dir, to] of row) {
      assert(bit === 0 || bit === 1);
      assert(dir === 1 || dir === -1);
      assert(Number.isInteger(to) && to >= 0 && to < table.length);
    }
  }
  for (const [q, b] of [beep, boop]) assert(table[q]?.[b]);
  assert.notDeepEqual(beep, boop);
  const tape = new Set(), outputs = [];
  let q = 0, pos = 0, beeps = 0, first = 0;
  for (let step = 1; step <= limit; step++) {
    const read = Number(tape.has(pos));
    if (q === beep[0] && read === beep[1]) beeps++;
    if (q === boop[0] && read === boop[1]) {
      if (first) outputs.push(beeps);
      else first = step;
      beeps = 0;
      if (outputs.length === count) return {first, outputs, steps: step};
    }
    const [bit, dir, next] = table[q][read];
    if (bit) tape.add(pos);
    else tape.delete(pos);
    pos += dir;
    q = next;
  }
  throw new Error("replay limit after " + outputs.length + " intervals");
}
