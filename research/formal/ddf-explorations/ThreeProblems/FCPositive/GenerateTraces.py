"""Generate deterministic nine-point binary trees and full augmentation traces."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import os

ROOT = Path(__file__).resolve().parent
SCRATCH = ROOT / ".build"
EXE = SCRATCH / "proof.exe"
MODES = [6,6,3,6,6,4,6,6,6,6,3,6,6]

def ensure_solver():
    SCRATCH.mkdir(exist_ok=True)
    inputs = [ROOT / "proof.cpp", ROOT / "FlowTrace.hpp"]
    if EXE.is_file() and EXE.stat().st_mtime >= max(p.stat().st_mtime for p in inputs):
        return
    env = os.environ.copy()
    env["TEMP"] = env["TMP"] = str(SCRATCH)
    subprocess.run(["clang++","-std=c++20","-O3","proof.cpp","-o",str(EXE)],
                   cwd=ROOT, env=env,check=True)

def trace(i):
    """Reconstruct a signed path trace from a canonical nine-point subject."""
    ensure_solver()
    line=(ROOT.parent/"FCDual"/"Weights9.txt").read_text(encoding="utf-8-sig").splitlines()[i]
    row=list(map(int,line.split()))
    n=row[0]
    w,m,g=row[1:n+1],row[n+1],row[n+2:]
    subject=" ".join(map(str,[n,m,*g,*w]))
    stem=SCRATCH/f"nine{i:02d}-{MODES[i]}"
    tree=stem.with_suffix(".tree")
    data=stem.with_suffix(".json")
    subprocess.run([EXE,"search",tree,"15000",str(MODES[i])],input=subject,text=True,check=True)
    subprocess.run([EXE,"trace",tree,data],input=subject,text=True,check=True)
    return data

def main():
    p = ArgumentParser()
    p.add_argument("--row", type=int, nargs="+", default=list(range(13)))
    p.add_argument("--mode", type=int, nargs="+", default=[0])
    p.add_argument("--limit", type=int, default=50000)
    p.add_argument("--export", action="store_true")
    args = p.parse_args()
    ensure_solver()
    lines = (ROOT.parent / "FCDual" / "Weights9.txt").read_text(encoding="utf-8-sig").splitlines()
    for i in args.row:
        row = list(map(int,lines[i].split()))
        n = row[0]
        w, m, g = row[1:n+1], row[n+1], row[n+2:]
        assert n == 9 and len(g)==m
        inp = " ".join(map(str, [n,m,*g,*w]))
        for mode in args.mode:
            stem = SCRATCH / f"nine{i:02d}-{mode}"
            result = subprocess.run([EXE,"search",stem.with_suffix(".tree"), str(args.limit), str(mode)],
                                    input=inp, text=True, stdout=subprocess.PIPE)
            print(i,mode,result.stdout.strip(),flush=True)
            if result.returncode == 0 and args.export:
                subprocess.run([EXE,"trace",stem.with_suffix(".tree"),stem.with_suffix(".json")],
                               input=inp,text=True,check=True)

if __name__ == "__main__":
    main()
