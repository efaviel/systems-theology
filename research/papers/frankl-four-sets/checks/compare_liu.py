"""Compare the two distributed tables against Liu's exact indexed masks.

Python 3.10+, standard library only. Supply fc49/certificate_index.json from
michaeliu4/frankl-complete-four-sets at commit
17002022f9bb033fb6b40e7b5d1484e78ceb0ac2, or a gzip of those exact bytes.
This tests provenance and the selection of records. It performs no search.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import gzip
import json

INDEX = '0e0132fa24ebfefb660454fa4514c1fa0752bd2df5576a83238483a230c143ed'
DIGESTS = {
    7:'83f1b6b9148b9b37e5dd00040838f0b90857a3d2e5eb3ec4e05537a2a4ce339f',
    8:'15dac91a167ccd9482d406f7cf054f9b6facdc23a826764618a4d4db865ffcd1',
}
HIST = {
    7:{1:1, 2:3, 3:10, 4:38, 5:126, 6:111, 7:16, 8:3, 9:1},
    8:{9:52, 10:13, 11:3},
}

def check(ok, detail):
    if not ok:
        raise ValueError(detail)

def source(path):
    raw=path.read_bytes()
    if raw.startswith(b'\x1f\x8b'):
        raw=gzip.decompress(raw)
    check(sha256(raw).hexdigest()==INDEX, 'uncompressed index hash mismatch')
    records=json.loads(raw)
    check(len(records)==4333, 'unexpected record count')
    print('index',len(records),'records, SHA-256',INDEX)
    return records

def compare(records, data, copies=None):
    for n in (7,8):
        rows=[]
        for r in records:
            if r['n']!=n or r['status']!='NonFC':
                continue
            m,A=r['blocks'],r['A']
            check(m==len(A)==len(set(A)) and all(
                type(e) is int and 0<e<1<<n and e.bit_count()==4 for e in A
            ), r['record'])
            rows.append((m,*A))
        check(Counter(row[0] for row in rows)==HIST[n] and len(set(rows))==len(rows),
              ('layers or duplicates',n))
        # Preserve the order of both records and masks, without any relabeling.
        encoded=''.join(' '.join(map(str,row))+'\n' for row in rows).encode('ascii')
        h=sha256(encoded).hexdigest()
        check(h==DIGESTS[n], ('reconstructed table hash',n))
        name=f'ten_input{n}.txt'
        check((data/name).read_bytes()==encoded, ('different raw bytes',data/name))
        print(name,len(rows),'families',len(encoded),'bytes, SHA-256',h)
        print('layer sizes',sorted(HIST[n].items()))
        if copies is not None:
            for path in sorted(copies.rglob(name)):
                check(path.read_bytes()==encoded, ('different copy',path))
                print('  MATCH',path.relative_to(copies).as_posix())

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('index',type=Path)
    parser.add_argument('data',type=Path,help='directory containing the two tables')
    parser.add_argument('--copies',type=Path,help='also compare copies below this directory')
    args=parser.parse_args()
    compare(source(args.index),args.data,args.copies)
    print('PASS exact ordered extraction of all 377 records')
