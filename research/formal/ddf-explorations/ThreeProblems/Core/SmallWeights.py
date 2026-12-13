"""Recompute every small weight tree, then replay in the independent residual engine."""
import concurrent.futures as cf
from pathlib import Path
import subprocess
import tempfile
import os

root = Path(__file__).resolve().parent
tmp = root / '.build'
tmp.mkdir(exist_ok=True)
env = dict(os.environ, TEMP=str(tmp), TMP=str(tmp))


def replay(row):
    with tempfile.TemporaryDirectory(dir=tmp) as name:
        tree = Path(name) / 'run.tree'
        for cmd in ([tmp / 'propose.exe', 'search', tree, '10000000'],
                    [tmp / 'replay.exe', tree]):
            p = subprocess.run(cmd, input=row+'\n', text=True, capture_output=True, env=env)
            if p.returncode != 0 or not p.stdout.startswith('PASS '):
                raise ValueError((row, p.stdout, p.stderr))
        return int(p.stdout.split()[1])


if __name__ == '__main__':
    for file, exe in ((root / 'FCBranch.cpp', 'replay.exe'),
                      (root.parent / 'FCPositive' / 'proof.cpp', 'propose.exe')):
        subprocess.run(['clang++', '-std=c++20', '-march=native', '-O3', file,
                        '-o', tmp / exe], cwd=tmp, env=env, check=True)
    for stage, number in (('foundation', 1283), ('supplement', 1416)):
        src = root.parent / 'FCExact' / '.build' / (stage + '.jobs')
        rows = src.read_text(encoding='ascii').splitlines()
        if len(rows) != number:
            raise ValueError('wrong number of input weights')
        with cf.ThreadPoolExecutor(max_workers=5) as workers:
            nodes = 0
            for i, size in enumerate(workers.map(replay, rows), 1):
                nodes += size
                if i % 200 == 0:
                    print(stage, i, nodes, flush=True)
        print(f'PASS {stage} {number} families, {nodes} nodes', flush=True)
