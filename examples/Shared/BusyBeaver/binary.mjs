import assert from "node:assert/strict";

// Procedures end in a tail call, a bit test with two destinations, or return.
export function parse(source) {
  const code = new Map();
  for (const line of source.trim().split("\n")) {
    if (!line.trim()) continue;
    const [label, ...ops] = line.trim().split(/\s+/);
    assert(!code.has(label) && ops.length, line);
    code.set(label, ops);
  }
  return code;
}

export function compile(source, lanes = "ABCD") {
  const code = parse(source);
  const graph = new Map(), aliases = new Map(), marked = {};
  const stride = lanes.length + 1;
  const edge = (write, move, to) => [write, move, to];
  const L = (write, to) => edge(write, -1, to);
  const R = (write, to) => edge(write, 1, to);
  function node(name, zero, one = zero) {
    assert(!graph.has(name), name);
    graph.set(name, [zero, one]);
    return name;
  }
  function walk(n, to) {
    if (!n) return to;
    const name = "/" + n + "/" + to;
    if (graph.has(name)) return name;
    const move = n > 0 ? R : L;
    const next = walk(n - Math.sign(n), to);
    return node(name, move(0, next), move(1, next));
  }

  // A row starts with a live bit, then one bit per stack. Row zero is a sentinel.
  function lane(x, pop, exit) {
    const a = lanes.indexOf(x) + 1;
    const op = "%" + x + (pop ? "pop" : "push");
    const go = (dir, bit) => walk(dir * stride - a - dir, op + bit);
    if (pop) {
      node(op, L(0, walk(1 - stride, op + 0)), R(1, walk(stride - 1, op)));
    }
    for (const bit of [0, 1]) {
      const atBit = node(op + "write" + bit,
        (pop ? L : R)(bit, go(pop ? -1 : 1, 0)),
        (pop ? L : R)(bit, go(pop ? -1 : 1, 1)));
      const write = R(1, walk(a - 1, atBit));
      if (pop) node(op + bit, L(0, exit(bit)), write);
      else node(op + bit, bit ? write : L(0, walk(1 - stride, "%home" + x)), write);
    }
  }

  // Addresses are nonempty runs of ones separated by one zero.
  const family = new Map();
  function group(label) {
    while (family.has(label)) label = family.get(label);
    return label;
  }
  for (const [label, ops] of code) {
    const last = ops.at(-1);
    for (const end of last.includes("?") ? last.split("?").slice(1) : [last]) {
      if (code.has(end) && group(label) !== group(end)) family.set(group(label), group(end));
    }
  }
  const ret = op => "@" + group(op);
  const calls = new Map();
  function call(op, targets) {
    const kind = code.has(op) ? ret(op) : lanes.includes(op[0]) && op[1] !== "?" ? "%" + op[0] : op;
    if (!calls.has(kind)) calls.set(kind, new Map());
    const set = calls.get(kind);
    const key = targets.join(" ");
    if (!set.has(key)) set.set(key, [...targets]);
    const k = [...set.keys()].indexOf(key) + 1;
    for (let i = 1; i <= k; i++) {
      const name = "+" + op + ":" + i;
      if (graph.has(name)) continue;
      const end = code.has(op) ? ">" + op : "!" + op;
      node(name, L(1, i === 1 ? end : "+" + op + ":" + (i - 1)));
    }
    if (code.has(op) && !graph.has(">" + op)) node(">" + op, L(0, op));
    return "+" + op + ":" + k;
  }

  for (const [label, ops] of code) {
    let next = ret(label);
    for (let i = ops.length - 1; i >= 0; --i) {
      const op = ops[i];
      if (op.includes("?")) {
        const [x, zero, one] = op.split("?");
        assert(i === ops.length - 1 && lanes.includes(x) && zero && one, op);
        next = call(x + "?", [zero, one].map(to => to === "return" ? ret(label) : to));
      } else if (code.has(op) && next === ret(label)) {
        next = op;
      } else if (op === "return") {
        assert.equal(next, ret(label));
      } else {
        assert(code.has(op) || ["beep", "boop"].includes(op) ||
          (op.length === 2 && lanes.includes(op[0]) && "01".includes(op[1])), op);
        next = call(op, [next]);
      }
    }
    aliases.set(label, next);
  }

  function decode(op, bit) {
    const targets = [...(calls.get(op)?.values() ?? [["start", "start"]])].map(row => row[bit]);
    const prefix = ":" + op + bit + ":";
    for (let i = 0; i <= targets.length; i++) {
      const end = L(0, targets[Math.max(0, i - 1)]);
      node(prefix + i, end, i < targets.length ? R(0, prefix + (i + 1)) : end);
    }
    return prefix + 0;
  }
  function back(op, bit) {
    const dest = decode(op, bit);
    const scan = "<" + op + bit;
    node(scan, L(0, scan + "?"), L(1, scan));
    node(scan + "?", R(0, walk(1, dest)), L(1, scan));
    return walk(-2, scan);
  }
  function enter(op, start) {
    node("!" + op, R(0, "!" + op + "r"));
    node("!" + op + "r", R(0, "!" + op + "z"), R(1, "!" + op + "r"));
    node("!" + op + "z", R(0, walk(stride, start)), R(1, "!" + op + "r"));
  }

  for (const end of new Set([...code.keys()].map(ret))) {
    node(end, R(0, walk(1, decode(end, 0))));
  }
  for (const name of ["beep", "boop"]) {
    marked[name] = node("!" + name, R(0, decode(name, 0)));
  }
  for (const x of lanes) {
    for (const bit of [0, 1]) enter(x + bit, "%" + x + "push" + bit);
    enter(x + "?", "%" + x + "pop");
    lane(x, true, bit => back(x + "?", bit));
    lane(x, false);
    node("%home" + x, L(0, back("%" + x, 0)), L(1, walk(1 - stride, "%home" + x)));
  }

  function resolve(name) {
    for (let i = 0; aliases.has(name); i++) {
      assert(i < aliases.size, "cyclic alias");
      name = aliases.get(name);
    }
    assert(graph.has(name), name);
    return name;
  }
  const ids = new Map();
  function index(name) {
    name = resolve(name);
    if (!ids.has(name)) ids.set(name, ids.size);
    return ids.get(name);
  }
  index("start");
  const table = [];
  for (const name of ids.keys()) {
    table.push(graph.get(name).map(([bit, dir, to]) => [bit, dir, index(to)]));
  }
  const machine = {table};
  for (const [k, name] of Object.entries(marked)) {
    assert(ids.has(name), k);
    machine[k] = [ids.get(name), 0];
  }
  return machine;
}
