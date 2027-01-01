"""Extract low-order restriction data from Liu's pinned release."""
import hashlib, json, urllib.request
from pathlib import Path
from collections import Counter
rev = '17002022f9bb033fb6b40e7b5d1484e78ceb0ac2'
repo = 'michaeliu4/frankl-complete-four-sets'
def fetch(url):
    with urllib.request.urlopen(url, timeout=25) as f:
        return f.read()
doc = json.loads(fetch(f'https://api.github.com/repos/{repo}/git/trees/{rev}?recursive=1'))
assert not doc['truncated'] and doc['sha']==rev
paths = {x['path'] for x in doc['tree']}
prefix = 'fc49/foundation/data/seven/'
seven = [p[:-len('/result.json')] for p in sorted(paths) if p.startswith(prefix) and p.endswith('/result.json')]
neg = [p for p in seven if p+'/proof.tree' not in paths]
four = [i for i in range(128) if i.bit_count()==4]
print('seven candidates',len(seven),'non-FC',len(neg))
assert len(neg)==309
def line(p):
    size,mask = map(int,p[len(prefix):].split('_'))
    assert mask.bit_count()==size and mask<1<<35
    return ' '.join(map(str,[size]+[e for j,e in enumerate(four) if mask>>j&1]))+'\n'
def save(name, data):
    Path(name).write_bytes(data)
    print(name,len(data),hashlib.sha256(data).hexdigest(),sorted(Counter(int(s.split()[0]) for s in data.splitlines()).items()))
save('ten_input7.txt',''.join(map(line,neg)).encode('ascii'))
save('ten_input8.txt',fetch(f'https://raw.githubusercontent.com/{repo}/{rev}/fc49/data/catalog8.txt'))
