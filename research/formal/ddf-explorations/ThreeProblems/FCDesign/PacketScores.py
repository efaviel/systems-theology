"""Emit kernel-checkable batched flows for any integral subset score.

The input data and piece list are the same ones used by ScoreProofs.source_text.
The Python code proposes moves. SignedPackets.checked checks their effect
on each stable test in Lean's kernel.
"""

from collections import Counter, defaultdict
from pathlib import Path
from types import SimpleNamespace
import sys

sys.dont_write_bytecode = True
import ScoreProofs as scores

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "FCBulk"))
from Batches import numbers, quantity, signed_row, words


def batch_node(moves, n, yes, no):
    size = 1 << n
    joins = defaultdict(list)
    fixed = {True: [], False: []}
    scalar = []
    output = []
    for move in moves:
        q, a = divmod(move, size)
        k, u = divmod(q, size)
        amount, tag = divmod(k, 2)
        if tag:
            present = not (no >> a & 1)
            if present and not (yes >> u & 1):
                raise ValueError("Unlicensed fixed transfer")
            fixed[present].append((move, a, u, amount))
        else:
            joins[u].append((move, a, amount))
    for g, rows in sorted(joins.items()):
        f = Counter()
        for _, a, amount in rows:
            f[a] += amount
        if len(rows) >= 4 and max(f.values()) < 65536:
            output.append(f"(.join {g} {quantity(n, f)})")
        else:
            scalar.extend(row[0] for row in rows)
    for present, rows in fixed.items():
        f, h = Counter(), Counter()
        for _, a, b, amount in rows:
            f[a] += amount
            h[b] += amount
        if len(rows) >= 4 and max([0, *f.values(), *h.values()]) < 65536:
            keys = sorted(h if present else f)
            output.append(f"(.fixed {str(present).lower()} {numbers(keys)} {quantity(n, f)} {quantity(n, h)})")
        else:
            scalar.extend(row[0] for row in rows)
    bound = len(output) * (1 << (16+n)) + sum(w // (2*size*size) for w in scalar)
    if scalar:
        output.append(f"(.scalar {words(scalar)})")
    return "[" + ",".join(output) + "]", bound


def source_text(index, data, parts, name=None):
    """Use an already factored arbitrary-score certificate and its boundaries."""
    n = data["n"]
    size = 1 << n
    original_root = parts[-1]
    seed = original_root.incoming
    probe = SimpleNamespace(index=0, token=0, moves=[], children=[], cut=False, incoming=seed)
    template = scores.source_text(index, data, [probe], name)
    header, tail = template.split("private def c0 :", 1)
    _, tail = tail.split("abbrev signed :=", 1)
    header = header.replace("import FCDesign.RobustKernel", "import FCDesign.SignedPackets\nimport FCBulk.CheckedNodes")
    header = header.replace("signedTableMachine", "FCDesign.SignedPackets.machine")
    tail = ("abbrev signed :=" + tail).replace("RobustKernel.checked", "FCDesign.SignedPackets.checked")
    tail = tail.replace("signed raw (by decide)", "signed raw (by decide) (by decide)")
    tail = tail.replace("seed := b0", f"seed := b{len(parts)-1}").replace(" ok0\n", f" ok{len(parts)-1}\n")
    perms = [[sum(1 << j for i, j in enumerate(p) if s >> i & 1) for s in range(size)]
             for p in data["permutations"]]
    annotations = {}

    def annotate(node, yes, no, group, bound):
        if node.cut or node is original_root:
            y0, n0, g0, value, _ = node.incoming
            if (y0, n0, g0) != (yes, no, group):
                raise ValueError("Boundary decision mismatch")
            node.batch_incoming = (yes, no, group, value, bound)
        if node.moves:
            batches, delta = batch_node(node.moves, n, yes, no)
            annotations[id(node)] = batches
            bound += delta
        if node.token < 0:
            annotate(node.children[0], yes, no, group, bound)
        elif node.token == 0:
            if bound >= 1 << 40:
                raise ValueError("Packed transport exceeds the certified radix")
        else:
            k = node.token - 1
            orbit = {perms[i][k] for i in group}
            annotate(node.children[0], yes | (1 << k), no, [i for i in group if perms[i][k] == k], bound)
            annotate(node.children[1], yes, no | sum(1 << s for s in orbit),
                     [i for i in group if all(perms[i][s] in orbit for s in orbit)], bound)

    def body(node, root):
        if node is not root and node.cut:
            j = node.index
            return f"(.boundary piece{j}.full c{j} g{j} b{j} ok{j})"
        if node.token < 0:
            text = body(node.children[0], root)
        elif node.token == 0:
            text = "(.leaf ())"
        else:
            text = f"(.split {node.token-1} {body(node.children[0], root)} {body(node.children[1], root)})"
        if node.moves:
            text = f"(.update {annotations[id(node)]} {text})"
        return text

    annotate(original_root, 0, 0, list(range(len(perms))), seed[-1])
    outputs = [header]
    for j, node in enumerate(parts):
        yes, no, group, value, bound = node.batch_incoming
        outputs.append(f"""private def c{j} : Decisions := ⟨{yes:#x}, {no:#x}⟩
private def g{j} : List ℕ := {numbers(group)}
private def b{j} : Balance := ⟨{signed_row(size, value)}, {bound}⟩
private def piece{j} : Piece m := {body(node, node)}
private theorem ok{j} : m.accept piece{j}.full c{j} g{j} b{j} = true :=
  Piece.sound _ (by decide +kernel)
""")
    outputs.append(tail)
    return "\n".join(outputs)


def from_trace(index, trace, name, destination):
    """Materialize one robust row from the retained native flow trace."""
    import json
    data = json.loads(Path(trace).read_bytes())
    n, family, _ = scores.MODELS[index]
    if data["n"] != n or sorted(data["family"]) != sorted(family):
        raise ValueError("The trace does not match the requested source")
    data["prices"] = [scores.raw_score(i, data["family"], data["weights"]) for i in range(1 << n)]
    mono = scores.load_adjusted("Monotone",
        "    prices = [sum(w if (s>>i)&1 else -w for i,w in enumerate(weights)) for s in range(size)]")
    pack = scores.load_adjusted("GeneratePieces",
        "    q=[sum(x if s>>j&1 else -x for j,x in enumerate(w)) for s in range(N)]")
    size = 1 << n
    data["nodes"] = [[token, [key+2*size*size*amount for key,amount in inc]]
                     for token,inc in mono.compact(data)]
    parts = pack.analyze(data, 2200)
    dest = Path(destination)
    dest.write_text(source_text(index, data, parts, name), encoding="utf-8")
    print(name, len(data["nodes"]), len(parts), dest.stat().st_size)


if __name__ == "__main__":
    from argparse import ArgumentParser
    ap = ArgumentParser()
    ap.add_argument("--model", type=int, required=True)
    ap.add_argument("--trace", type=Path, required=True)
    ap.add_argument("--name", required=True)
    ap.add_argument("--output", required=True, type=Path)
    args = ap.parse_args()
    if not args.name.isascii() or not args.name.isidentifier():
        ap.error("A simple ASCII Lean namespace is required")
    from_trace(args.model, args.trace, args.name, args.output)
