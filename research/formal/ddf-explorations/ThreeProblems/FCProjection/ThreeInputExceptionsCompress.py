"""Reduce each orbit proof to a directly replayable sparse positive combination."""
from pathlib import Path
from math import lcm,gcd
from functools import reduce
from itertools import chain
import gzip,json,sys
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/".build"/"py"),str(HERE.parent/"FCAnchors"/".build"/"exactlib")]
import numpy as np
from scipy.sparse import csc_matrix
from flint import nmod_mat,fmpz_mat
from ThreeInputExceptions import lp
from ThreeInputExceptionsEmit import expand,IDS,legal

def compress(F,pw,pairs,trips,original):
    terms=[(a,b,a|b,z) for a,b,z,k in pairs]+[r[:-1] for r in trips]
    ci=[];ri=[];vs=[]
    for j,r in enumerate(terms):
        h=len(r)//2
        for a in r[:h]:ci.append(j);ri.append(a);vs.append(-1)
        for a in r[h:]:ci.append(j);ri.append(a);vs.append(1)
    A=csc_matrix((vs,(ri,ci)),shape=(512,len(terms)))
    for w in (original,pw):
        target=[sum(v if a>>i&1 else -v for i,v in enumerate(w)) for a in range(512)]
        c=np.array([0.001 if len(t)==4 else 1 for t in terms])
        sol=lp(c,A_eq=A,b_eq=np.array(target)/sum(w))
        if not sol.success:continue
        for tol in [1e-10,1e-8,1e-12,1e-14]:
            keep=np.where(sol.x>tol)[0]
            tt=[terms[i] for i in keep]
            cols=A[:,keep].T.toarray().astype(int).tolist()
            R,r=nmod_mat(cols,65521).rref()
            if r!=len(keep):continue
            piv=[];i=0
            for j in range(r):
                while not R[j,i]:i+=1
                piv.append(i);i+=1
            Fm=fmpz_mat([[c[i] for c in cols] for i in piv])
            s=Fm.solve(fmpz_mat([[target[i]] for i in piv]))
            den=lcm(*(int(s[j,0].denominator) for j in range(r)))
            nums=[int(s[j,0].numerator)*(den//int(s[j,0].denominator)) for j in range(r)]
            if min(nums)<0 or any(sum(v*c[i] for c,v in zip(cols,nums))!=den*target[i] for i in range(512)):continue
            ws=[v*den for v in w]
            d=reduce(gcd,chain(nums,ws))
            z={"family":F,"weights":[v//d for v in ws],"terms":[[*t,v//d] for t,v in zip(tt,nums) if v]}
            assert all(legal(t[:(len(t)-1)//2],t[(len(t)-1)//2:-1],F) for t in z["terms"])
            return z
    return None

def main():
    d=json.loads(gzip.decompress((HERE/"ThreeInputExceptions.json.gz").read_bytes()))
    original=json.loads(gzip.decompress((HERE.parent/"FCAnchors"/"DirectSources.json.gz").read_bytes()))["records"]
    for i in ([int(a) for a in sys.argv[1:]] or IDS):
        p=d["proofs"][str(i)]
        w,ps,ts=expand(p)
        z=compress(p["family"],w,ps,ts,original[i]["weights"])
        if z:
            path=HERE/".build"/"ThreeInputExceptions"/f"direct{i}.json"
            path.write_text(json.dumps(z,separators=(",",":")),encoding="ascii")
            print(i,len(z["terms"]),sum(len(t)==7 for t in z["terms"]),max(v.bit_length() for v in z["weights"]),flush=True)
        else:print("keep orbit proof",i,flush=True)

if __name__=="__main__":main()
