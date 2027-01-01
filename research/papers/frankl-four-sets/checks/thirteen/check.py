"""Check all four inputs for the thirteen-label argument."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent

def run(folder, *args):
    print('Checking', folder, flush=True)
    subprocess.run(args, cwd=HERE/folder, check=True)

def main():
    lower = HERE.parent / 'replay' / 'data'
    if lower.is_dir():
        for name in ('c18.strict.txt', 'c19.rem'):
            if (lower/name).read_text(encoding='ascii') != (HERE/'stars'/name).read_text(encoding='ascii'):
                raise ValueError('Mismatched table', name)
        print('Both ten-label tables match', flush=True)
    run('lower', sys.executable, '-B', 'verify.py')
    with tempfile.TemporaryDirectory(dir=HERE) as work:
        for k in ('TEMP', 'TMP', 'TMPDIR'):
            os.environ[k] = work
        binary = Path(work) / 'verify.exe'
        run('pair', os.environ.get('CXX','clang++'), '-std=c++20', '-O3',
            'verify.cpp', '-o', binary)
        run('pair', binary)
    run('stars', sys.executable, '-B', 'check.py')
    run('main', sys.executable, '-B', 'verify13.py')
    print('PASS  All four thirteen-label checks')

if __name__ == '__main__':
    main()
