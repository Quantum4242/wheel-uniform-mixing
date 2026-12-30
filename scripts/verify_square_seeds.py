#!/usr/bin/env python3
"""Independent integer and rational checks on actual Lean square-clock data."""
from pathlib import Path
from fractions import Fraction as F
import argparse,ast,math,re

PHASE_SOURCES={15:"WheelOddSeed15Data",35:"WheelOddSeed35Data",63:"WheelOddSeed63Data",99:"WheelOddSeed99Data",
24:"WheelSquareEvenSeed24",48:"WheelSquareEvenSeed48",80:"WheelSquareEvenSeed80Data",120:"WheelSquareEvenSeed120Data",
168:"WheelSquareEvenSeed168PackedData",224:"WheelSquareEvenSeed224PackedData",288:"WheelSquareEvenSeed288PackedData"}

def primes(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,math.isqrt(p)+1))]

def check_phase(n,src):
    s=math.isqrt(n+1);Q=4*s
    assert s*s==n+1
    match=re.search(r"def f \(a:Fin (\d+)\) \(j:ZMod (\d+)\) : ZMod (\d+) :=",src)
    count=int(match.group(1));assert int(match.group(2))==n and int(match.group(3))==Q
    body=src[match.end():src.index("def units")]
    rows=re.search(r"(\[\[.*?\]\]):List \(List ℕ\)",body,re.S)
    if rows:
        tags=ast.literal_eval(rows.group(1))
    else:
        data=ast.literal_eval(re.search(r"(\[.*?\]):List ℕ",body,re.S).group(1))
        base=int(re.search(r"/ \((\d+)\^j.val\)",body).group(1))
        tags=[[(a//base**j)%base for j in range(n)] for a in data]
    units=ast.literal_eval(re.search(r"def units [^\n]+:= \((\[[^\]]+\]):List ℕ\)",src).group(1))
    w=ast.literal_eval(re.search(r"def w [^\n]+:= \((\[[^\]]+\]):List ℕ\)",src).group(1))
    L=int(re.search(r"theorem mass : ∑ a:Fin \d+,w a=(\d+)",src).group(1))
    tab=ast.literal_eval(re.search(r"def lagTable [^\n]+:=\s*\(\((\[\[.*?\]\]):List \(List ℤ\)",src,re.S).group(1))
    assert len(tags)==len(w)==len(tab)==count and L>0 and sum(w)==L
    assert sorted(units)==[j for j in range(n) if math.gcd(j,n)==1]
    sums=[0]*n;fibres=0
    for f,weight,expected in zip(tags,w,tab):
        assert weight>=0 and len(f)==n and all(0<=a<Q for a in f) and f[0]==1
        for p in primes(n):
            for j in range(n):
                assert sum(f[(j+k*(n//p))%n] for k in range(p))%Q==0
                fibres+=1
        v=[0]+[(f[j]+f[-j%n]-1-s)%Q for j in range(1,n)]
        for d in range(n):
            total=0
            for j in range(n):
                k=(j+d)%n;g=(v[k]-v[j])%Q
                total+=(1 if j==0 or k==0 else s)*(1 if g==0 else -1 if g==2*s else 0)
            assert total==expected[d],(n,d,total,expected[d])
            sums[d]+=weight*total
    for d in range(1,n):
        result=sum(sums[u*d%n] for u in units)
        assert result==(-L if n%2 or d%2==0 else 0),(n,d,result)
    print(f"PASS square n={n}, s={s}: {count} rows, {fibres} prime-fibre checks, {count*n} direct lag entries, {n-1} nonzero orbit identities")
    return count,fibres,count*n,n-1

def check_nonsquare(n,src):
    tags=ast.literal_eval(re.search(r"def rows [^\n]+:= (\[\[.*?\]\])",src).group(1))
    units=ast.literal_eval(re.search(r"def units [^\n]+:= \((\[[^\]]+\]):List ℕ\)",src).group(1))
    w=ast.literal_eval(re.search(r"def w [^\n]+:= \((\[[^\]]+\]):List ℕ\)",src).group(1))
    tab=ast.literal_eval(re.search(r"def lagRows [^\n]+:= (\[\[.*?\]\])",src).group(1))
    L=int(re.search(r"theorem mass : ∑ a:Fin \d+,w a=(\d+)",src).group(1))
    assert sorted(units)==[j for j in range(n) if math.gcd(j,n)==1]
    assert len(tags)==len(w)==len(tab) and sum(w)==L>0
    sums=[0]*n;fibres=0
    for f,weight,expected in zip(tags,w,tab):
        assert weight>=0 and len(f)==n and all(0<=a<12 for a in f)
        for p in primes(n):
            for j in range(n):
                assert sum(f[(j+k*(n//p))%n] for k in range(p))%12==0
                fibres+=1
        v=[(f[j]+f[-j%n])%12 for j in range(n)]
        for d in range(1,n):
            total=0
            for j in range(1,n):
                k=(j+d)%n
                if k==0:continue
                g=(v[k]-v[j])%12
                total+=1 if g==0 else -1 if g==6 else 0
            assert total==expected[d],(n,d,total,expected[d])
            sums[d]+=weight*total
    for d in range(1,n):
        assert sum(sums[u*d%n] for u in units)==(-L if d%2==0 else 0)
    print(f"PASS nonsquare n={n}: {len(tags)} rows, {fibres} prime-fibre checks, {len(tags)*(n-1)} direct lag entries, {n-1} orbit identities")
    return len(tags),fibres,len(tags)*(n-1),n-1


def masses(M,c,d):
    marg=(1+(M-1)*c)/M
    joint=(1+2*(M-1)*c+(M-1)**2*d)/(M*M)
    values=[joint,marg-joint,marg-joint,1-2*marg+joint]
    assert sum(values)==1 and min(values)>=0
    return min(values)

def check_kernel(s,M,body):
    rows=ast.literal_eval(re.search(r"row j i := \(\((\[\[.*?\]\]):List \(List ℤ\)",body,re.S).group(1))
    coeff=ast.literal_eval(re.search(r"u j := \((\[[^\]]+\]):List ℕ\)",body).group(1))
    D=int(re.search(r"\n  D := (\d+)",body).group(1));C=int(re.search(r"\n  C := (\d+)",body).group(1))
    params={}
    for x in "cdab":
        g=re.search(rf"\n  {x} := \(?(-?\d+)(?::ℝ\))?/(\d+)",body)
        assert g,(s,x)
        params[x]=F(int(g.group(1)),int(g.group(2)))
    c,d,a,b=(params[x] for x in "cdab")
    assert len(rows)==len(coeff)==3 and all(len(r)==s-3 for r in rows)
    assert all(isinstance(x,int) and x>=0 for x in coeff)
    assert min(D,C)>0 and s>=6
    ac=[sum(u*sum(row[i]*row[i+k] for i in range(len(row)-k)) for u,row in zip(coeff,rows)) for k in range(4)]
    assert ac==[D,C,C,C],(s,ac)
    rho=F(C,D)
    assert c!=0 and a>=0 and b>0 and a+b==1
    assert a==4*c*(1-1/rho) and 2+(s*s-5)*c<0 and 4*c+(s*s-7)*d==0
    p=masses(M,c/(b*rho),d/(b*rho));q=masses(M,F(1,4),d/(4*c))
    print(f"PASS scalar s={s}, M={M}: 4 autocorrelations, 8 nonnegative category masses, rho={rho}")
    return s,p,q

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--source",type=Path,default=Path(__file__).resolve().parent.parent/"lean")
    a=p.parse_args()
    out=[check_phase(n,(a.source/(m+".lean")).read_text()) for n,m in PHASE_SOURCES.items()]
    print("TOTAL square phase rows, fibre checks, lag entries, orbit identities:",*(sum(x[i] for x in out) for i in range(4)))
    other=[check_nonsquare(n,(a.source/f"WheelEvenSeed{n}.lean").read_text()) for n in [12,20]]
    print("TOTAL nonsquare initial rows, fibre checks, lag entries, orbit identities:",*(sum(x[i] for x in other) for i in range(4)))
    kernels=[]
    for k in range(4):
        src=(a.source/f"WheelSmallSquareData{k}.lean").read_text()
        for s,M,body in re.findall(r"def cert\d+ : Cert (\d+) (\d+) where(.*?)#print axioms",src,re.S):
            kernels.append(check_kernel(int(s),int(M),body))
    assert sorted(x[0] for x in kernels)==list(range(19,64,2))
    print(f"TOTAL {len(kernels)} scalar certificates, {4*len(kernels)} integer autocorrelations, {8*len(kernels)} rational category masses")
if __name__=="__main__":main()
