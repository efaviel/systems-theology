"""Reproduce the integer stars and build their signed Lean transfer certificates.

Run from FCDesign with native Python and a C++20 clang++ on PATH. All
temporary native programs, traces and search trees live under .build.
"""

from argparse import ArgumentParser
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import gzip
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SCRATCH = HERE / ".build"
POSITIVE = HERE.parent / "FCPositive"
sys.path.insert(0, str(POSITIVE))
sys.dont_write_bytecode = True
import GeneratePieces as pieces

FOUR = [
    (5, [13,19,21,25], [3,1,2,2,2]),
    (5, [7,13,19,25], [3,2,2,2,2]),
    (6, [35,37,41,49], [4,2,2,2,2,4]),
    (6, [21,25,35,49], [4,2,1,1,3,3]),
    (6, [7,13,25,35], [3,2,2,2,1,1]),
    (6, [7,11,13,49], [3,2,2,2,1,1]),
    (7, [13,19,35,67], [5,4,2,2,2,2,2]),
    (7, [13,49,67,97], [5,2,2,2,2,3,3]),
    (7, [11,21,35,81], [5,3,2,2,3,2,2]),
    (8, [13,25,97,131], [5,2,2,3,2,2,2,2]),
]
THREE = [
    (4, [11,13,14], [2,2,2,3]),
    (5, [19,25,22], [3,3,2,2,4]),
    (6, [35,38,56], [9,15,11,9,9,19]),
]
EXTEND = [
    (7, [7,11,19,100], [8,8,7,5,5,3,3]),
    (6, [7,11,19,44], [4,4,4,4,1,2]),
    (5, [7,11,19,28], [2,2,2,2,2]),
    (8, [7,25,97,134], [11,7,7,5,5,5,5,4]),
    (8, [7,25,97,138], [5,5,3,5,3,1,1,3]),
    (7, [7,14,25,97], [5,4,4,4,2,1,1]),
    (7, [7,25,42,97], [2,2,1,2,1,2,1]),
    (9, [7,25,97,386], [19,13,9,9,9,9,9,6,6]),
]
CUBIC = [
    (5, [7,11,28], [4,4,5,5,3]),
    (8, [7,25,50,196], [5,5,3,3,5,3,1,1]),
    (7, [7,25,50,100], [2,2,2,1,2,2,1]),
    (7, [7,25,26,100], [6,6,4,5,5,1,1]),
    (6, [7,25,44,50], [1,1,1,1,1,1]),
    (7, [7,11,52,88], [4,4,5,5,5,3,3]),
    (6, [7,11,52,56], [4,4,5,5,4,4]),
]
PULAJ = [
    (9, [7,56,67,140,304], [14,14,20,20,14,14,9,13,9]),
    (9, [7,35,76,152,304], [4,4,5,5,5,5,3,3,3]),
    (10, [7,35,76,152,784], [24,24,34,33,25,15,22,19,12,12]),
]
MODELS = FOUR + THREE + EXTEND + CUBIC + PULAJ


def substitute(source, old, new):
    if source.count(old) != 1:
        raise ValueError("The shared verifier interface changed: " + old)
    return source.replace(old, new)


def compile_oracle():
    original = POSITIVE / "proof.cpp"
    old = "            cost[a]=t;"
    extra = "            for (int g : family) t -= int((a & g) == g) - int((a & g) == 0);"
    code = substitute(original.read_text(), old, extra + "\n" + old)
    cpp = SCRATCH / "robust-trace.cpp"
    exe = SCRATCH / "robust-trace.exe"
    if cpp.is_file() and cpp.read_text() == code and exe.is_file() and exe.stat().st_mtime >= max(
            cpp.stat().st_mtime, (POSITIVE / "FlowTrace.hpp").stat().st_mtime):
        return exe
    cpp.write_text(code)
    env = os.environ | {"TMP": str(SCRATCH), "TEMP": str(SCRATCH)}
    subprocess.run(["clang++","-std=c++20","-O3","-I",str(POSITIVE),str(cpp),"-o",str(exe)],
                   cwd=SCRATCH, env=env, check=True)
    return exe


def checked(exe, args, data):
    proc = subprocess.run([str(exe),*map(str,args)], input=data, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(proc.stdout[:200] + " " + proc.stderr[:200])
    return proc.stdout.splitlines()[0]


def raw_score(s, generators, weights):
    return (sum(w if s >> j & 1 else -w for j, w in enumerate(weights))
            - sum(int((g & s) == g) - int((g & s) == 0) for g in generators))


def native(exe, index, mult, mode):
    n, generators, w = MODELS[index]
    weights = [mult * x for x in w]
    inp = " ".join(map(str, [n,len(generators),*generators,*weights]))
    stem = SCRATCH / f"robust-{index:02d}-{mult}-{mode}"
    tree = stem.with_suffix(".tree")
    result = checked(exe, ["search",tree,500000,mode], inp)
    checked(exe, ["check",tree], inp)
    print(index, mult, mode, result, flush=True)
    return stem, inp


def load_adjusted(name, old):
    path = POSITIVE / (name + ".py")
    spec = spec_from_file_location("robust_" + name, path)
    module = module_from_spec(spec)
    sys.modules[spec.name] = module
    updated = substitute(path.read_text(), old, old.split("=")[0] + '=data["prices"]' if name == "Monotone" else '    q=d["prices"]')
    exec(compile(updated, str(path), "exec"), module.__dict__)
    return module


def source_text(index, d, parts, name=None):
    n = d["n"]
    N = 1 << n
    ns = name or f"Score{index:02d}"
    lit, ls = pieces.lit, pieces.ls
    codes = [pieces.permcode(p) for p in d["permutations"]]
    tables = [sum(sum(1 << j for i, j in enumerate(p) if s >> i & 1) << (n*s) for s in range(N))
              for p in d["permutations"]]
    prices = d["prices"]
    width = max(abs(v) for v in prices).bit_length()
    packed_pos = hex(sum(max(x, 0) << (width*i) for i,x in enumerate(prices)))
    packed_neg = hex(sum(max(-x, 0) << (width*i) for i,x in enumerate(prices)))
    L = [f'''import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.{ns}
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := {ls(d["family"])}
abbrev weights : List ℕ := {ls(d["weights"])}
private def codeData : Array ℕ := #{ls(codes)}
private def tableData : Array ℕ := #{ls(tables)}
private def group := List.range {len(codes)}
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine {n} generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat (({packed_pos} >>> ({width}*i)) % {2**width}) - Int.ofNat (({packed_neg} >>> ({width}*i)) % {2**width})
''']
    def body(node, top):
        if node is not top and node.cut:
            j = node.index
            return f"(.boundary piece{j}.full c{j} g{j} b{j} ok{j})"
        if node.token < 0:
            out = body(node.children[0],top)
        elif node.token == 0:
            out = "(.leaf ())"
        else:
            out = f"(.split {node.token-1} {body(node.children[0],top)} {body(node.children[1],top)})"
        if node.moves:
            return f"(.update {pieces.code_moves(node.moves)} {out})"
        return out
    for j,node in enumerate(parts):
        yes,no,grp,val,bound = node.incoming
        L.append(f'''private def c{j} : Decisions := ⟨{hex(yes)}, {hex(no)}⟩
private def g{j} : List ℕ := {ls(grp)}
private def b{j} : Balance := ⟨{lit(val)}, {bound}⟩
private def piece{j} : Piece m := {body(node,node)}
private theorem ok{j} : m.accept piece{j}.full c{j} g{j} b{j} = true :=
  Piece.sound _ (by decide +kernel)
''')
    j = len(parts)-1
    L.append(f'''abbrev signed := FCStructure.RobustLift.signedCost (maskFamily {n} generators)
  (fun i : Fin {n} => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily {n} generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b{j}) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok{j}

end FCDesign.{ns}
''')
    return "\n".join(L)


def generate(exe, index, stem, inp, name=None):
    raw = stem.with_suffix(".json")
    checked(exe, ["trace",stem.with_suffix(".tree"),raw], inp)
    d = json.loads(raw.read_bytes())
    d["prices"] = [raw_score(s,d["family"],d["weights"]) for s in range(2**d["n"])]
    monotone = load_adjusted("Monotone", "    prices = [sum(w if (s>>i)&1 else -w for i,w in enumerate(weights)) for s in range(size)]")
    packing = load_adjusted("GeneratePieces", '    q=[sum(x if s>>j&1 else -x for j,x in enumerate(w)) for s in range(N)]')
    d["nodes"] = [[token,[key + 2*(1<<(2*d["n"]))*v for key,v in moves]]
                  for token,moves in monotone.compact(d)]
    parts = packing.analyze(d, 2200)
    dst = HERE / ((name or f"Score{index:02d}") + ".lean")
    dst.write_text(source_text(index,d,parts,name), encoding="utf-8")
    print(dst.name, len(parts), dst.stat().st_size, flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--model", nargs="+", type=int, default=list(range(21)))
    parser.add_argument("--mult", nargs="+", type=int, default=[1])
    parser.add_argument("--mode", nargs="+", type=int, default=[1])
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--retained", action="store_true", help="replay the retained long-path tree")
    parser.add_argument("--name", help="Lean namespace and file name for a single alternate certificate")
    args = parser.parse_args()
    if args.name and (len(args.model) != 1 or not args.name.isascii() or not args.name.isidentifier()):
        parser.error("--name requires one model and a simple ASCII identifier")
    SCRATCH.mkdir(exist_ok=True)
    exe = compile_oracle()
    for index in args.model:
        if args.retained:
            if index != 30:
                parser.error("the retained tree is the ten-point long path, row 30")
            n, generators, weights = MODELS[index]
            inp = " ".join(map(str, [n,len(generators),*generators,*weights]))
            stem = SCRATCH / "long-path-retained"
            tree = stem.with_suffix(".tree")
            tree.write_bytes(gzip.decompress((HERE / "LongPath.tree.gz").read_bytes()))
            print(checked(exe, ["check", tree], inp), flush=True)
            options = [(stem, inp)]
        else:
            options = [native(exe,index,m,mode) for m in args.mult for mode in args.mode]
        if args.generate:
            stem, inp = min(options,key=lambda t: t[0].with_suffix(".tree").stat().st_size)
            generate(exe,index,stem,inp,args.name)

