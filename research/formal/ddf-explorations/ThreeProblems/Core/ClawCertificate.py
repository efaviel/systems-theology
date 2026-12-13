"""Verify the nine-point claw root-slice score with two exact checkers."""
import gzip
import hashlib
import os
from pathlib import Path
import subprocess

from PairRectangle import checkout, replay


BASE = Path(__file__).resolve().parents[1]
WORK = BASE / 'Core' / '.build' / 'Claw'
GEN = [7, 25, 98, 388]
W = [2, 2, 2, 1, 1, 1, 1, 1, 1]
HASH = 'c68e51284845d1ee053d8bb429c5fb725413601dedf5cc588a55894f0b4c84a9'


def compile_case(source, name, replacements):
    data = source.read_text()
    for before, after in replacements:
        if data.count(before) != 1:
            raise ValueError(f'changed C++ source around {before}')
        data = data.replace(before, after)
    cpp = WORK / (name + '.cpp')
    exe = cpp.with_suffix('.exe')
    cpp.write_text(data)
    env = os.environ | {'TMP': str(WORK), 'TEMP': str(WORK)}
    subprocess.run(['clang++', '-std=c++20', '-O2', '-I', str(source.parent),
                    str(cpp), '-o', str(exe)], check=True, cwd=WORK, env=env)
    return exe


def main():
    checkout()
    WORK.mkdir(parents=True, exist_ok=True)
    assert len(W) == 9 and sum(W) == 12
    assert [{i for i in range(9) if g & (1 << i)} for g in GEN] == [
        {0,1,2}, {0,3,4}, {1,5,6}, {2,7,8}]
    # The summand Q(D) loses one at the top and gains one at the bottom.
    src = BASE / 'FCPositive' / 'proof.cpp'
    direct = compile_case(src, 'ClawFlow', [('cost[a]=t;', 't += (a==0) - (a==N-1); cost[a]=t;')])
    data = gzip.decompress((BASE / 'Core' / 'ClawRoot.tree.gz').read_bytes())
    if hashlib.sha256(data).hexdigest() != HASH:
        raise ValueError('claw certificate digest mismatch')
    tree = WORK / 'ClawRoot.tree'
    tree.write_bytes(data)
    inp = ' '.join(map(str, [9, 4, *GEN, *W]))
    print('stored claw tree', replay([direct, 'check', tree], inp), flush=True)
    # Only the source input arity and additive objective change in this second engine.
    src = BASE / 'FCDual' / 'RootVerifier.cpp'
    alternate = compile_case(src, 'ClawRooted', [
        ('popcount((unsigned)a) != 4', 'popcount((unsigned)a) != 3'),
        ('cost[s] = q;', 'q += (s==0) - (s==N-1); cost[s] = q;')])
    file = WORK / 'ClawRoot.input'
    file.write_text(' '.join(map(str, [9, *W, 4, *GEN])), encoding='ascii')
    print('independent claw search', replay([alternate, file, 1000000, 1]), flush=True)


if __name__ == '__main__':
    main()
