#!/usr/bin/env python3
"""Independent exact recomputation from the actual packaged Lean seed data.

No Lean bucket identities, FFT, LP, numerical roots of unity, or certificate
aggregate constants are used. Direct per-lag correlation and gcd-orbit means
are computed from unpacked reflected labels. This verifies finite witnesses,
not the infinite induction or the physical phase-transfer theorem.
"""
from pathlib import Path
import argparse, ast, math, re
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256

SOURCE = {
    15: "WheelPuncturedSeed15",
    21: "WheelPuncturedSeed21",
    35: "WheelPuncturedSeed35",
    45: "WheelPuncturedSeed45Packed",
    63: "WheelPuncturedSeed63Packed",
    75: "WheelPuncturedSeed75Packed",
    105: "WheelPuncturedSeed105Packed",
    175: "WheelPuncturedSeed175",
    315: "WheelPuncturedSeed315SplitData",
    525: "WheelPuncturedSeed525SplitData",
}

def parse_list(s):
    return ast.literal_eval("[" + s + "]")

def unpack(N, Q, width, data):
    return [((data >> (width * min(j,N-j))) & ((1 << width)-1)) % Q for j in range(N)]

def load(N, src):
    if N == 175:
        data = parse_list(re.search(r"def data : Fin \d+→ℕ := !\[([^\]]+)\]", src).group(1))
        weights = parse_list(re.search(r"def W : Fin \d+→ℤ := !\[([^\]]+)\]",src).group(1))
        L = int(re.search(r"theorem mass : ∑ a,W a=(\d+)",src).group(1))
        return [(6, [unpack(N,6,3,a) for a in data], weights)], L
    groups = []
    denoms = set()
    for i, count, n, q in re.findall(r"def t(\d+) \(a:Fin (\d+)\) \(j:ZMod (\d+)\) : ZMod (\d+) :=",src):
        count,n,q=int(count),int(n),int(q)
        assert n==N
        p = re.search(rf"def data{i} : Fin \d+→ℕ := !\[([^\]]+)\]",src)
        if p:
            width = int(re.search(rf"def t{i} [^\n]+:= label (\d+) ",src).group(1))
            tags=[unpack(N,q,width,a) for a in parse_list(p.group(1))]
        else:
            v=re.search(rf"def t{i} [^\n]+:=\s*\(\(\((\[\[.*?\]\]):List \(List ℕ\)\)",src)
            assert v, (N,i)
            tags=ast.literal_eval(v.group(1))
        weights=parse_list(re.search(rf"def W{i} \(a:Fin \d+\) : ℤ := \(\[([^\]]+)\]:List ℤ\)",src).group(1))
        L=int(re.search(rf"def μ{i} : ℝ := \(\(∑ a,W{i} a:ℤ\):ℝ\)/(\d+)",src).group(1))
        assert len(tags)==len(weights)==count
        denoms.add(L);groups.append((q,tags,weights))
    assert groups and len(denoms)==1
    return groups,denoms.pop()

def check(n,src):
    groups,L=load(n,src)
    assert L>0 and sum(sum(w) for _,_,w in groups)==L
    primes=[p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,math.isqrt(p)+1))]
    scales=[2 if q==6 else q-1 for q,_,_ in groups]
    common=math.lcm(*scales)
    unit_orbit_counts=defaultdict(int)
    diff=defaultdict(int);summ=defaultdict(int)
    fibre_count=0;labels=0
    for h in range(n):
        unit_orbit_counts[math.gcd(h,n)]+=1
    for (q,tags,weights),scale in zip(groups,scales):
        c=common//scale
        assert q in (6,11,13)
        for t,w in zip(tags,weights):
            assert w>=0 and len(t)==n and all(0<=a<q for a in t)
            assert all(t[j]==t[-j%n] for j in range(n))
            labels+=1
            for p in primes:
                for j in range(n):
                    assert sum(t[(j+k*(n//p))%n] for k in range(p))%q==0
                    fibre_count+=1
            # Each direct lag is computed without the bucket/aggregate algorithm.
            for h in range(n):
                if q==6:
                    cos2=(2,1,-1,-2,-1,1)
                    d=sum(cos2[(t[(j+h)%n]-t[j])%6] for j in range(1,n))
                    s=sum(cos2[(t[(j+h)%n]+t[j])%6] for j in range(1,n))
                else:
                    d=sum((q if t[(j+h)%n]==t[j] else 0)-1 for j in range(1,n))
                    s=sum((q if (t[(j+h)%n]+t[j])%q==0 else 0)-1 for j in range(1,n))
                g=math.gcd(h,n)
                diff[g]+=c*w*d;summ[g]+=c*w*s
    for g,count in unit_orbit_counts.items():
        d=Fraction(diff[g],L*common*count)
        s=Fraction(summ[g],L*common*count)
        assert d==(n-1 if g==n else Fraction(-1,20)),(n,g,d)
        assert s==0,(n,g,s)
    print(f"PASS m={n}: {labels} labels, {fibre_count} prime-fibre checks, {len(unit_orbit_counts)} gcd-orbit pairs, margin 1/20; source {sha256(src.encode()).hexdigest()[:12]}",flush=True)
    return labels,fibre_count,len(unit_orbit_counts)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--source",type=Path,default=Path(__file__).resolve().parent.parent/"lean")
    args=p.parse_args()
    counts=[check(n,(args.source/(file+".lean")).read_text()) for n,file in SOURCE.items()]
    print("TOTAL labels, prime-fibre checks, gcd-orbit pairs:",*(sum(x[i] for x in counts) for i in range(3)))
if __name__=="__main__":
    main()
