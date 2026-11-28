# Brute-force sanity check for A048610: smallest m that is a sum of two positive squares in >= n ways.
# 1) direct brute force for small m; 2) structured search; 3) check proof's construction on all 2*k^2 candidates.
import math, sys
from sympy import primerange, factorint

def c_brute(m):
    cnt=0; x=1
    while 2*x*x<=m:
        y2=m-x*x; y=math.isqrt(y2)
        if y*y==y2: cnt+=1
        x+=1
    return cnt

# brute force a(n) for m up to LIM
LIM=3*10**6
c=[0]*(LIM+1)
r=math.isqrt(LIM)
for x in range(1,r+1):
    for y in range(x,r+1):
        s=x*x+y*y
        if s>LIM: break
        c[s]+=1
best={}
for m in range(1,LIM+1):
    for n in range(1,c[m]+1):
        if n not in best: best[n]=m
seq=[best[n] for n in sorted(best) if all(k in best for k in range(1,n+1))]
print("brute a(1..%d):"%len(seq), seq[:20])
data=[2,50,325,1105,5525,5525,27625,27625,71825,138125,160225,160225,801125,801125,801125,801125,2082925,2082925]
print("matches OEIS prefix:", seq[:len(data)]==data[:len(seq)])

# formula check c(m) = (D - [sq] + [2sq])/2
def c_formula(m):
    f=factorint(m); D=1
    for p,e in f.items():
        if p%4==3 and e%2: return 0
        if p%4==1: D*=e+1
    sq = math.isqrt(m)**2==m
    tsq = m%2==0 and math.isqrt(m//2)**2==m//2
    return (D - sq + tsq)//2
bad=[m for m in range(1,200001) if c_formula(m)!=c[m]]
print("formula mismatches up to 2e5:", bad[:5])
