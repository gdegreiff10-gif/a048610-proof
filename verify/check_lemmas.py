# (1) Finite gap check: every prime p = 1 mod 4 with 13 <= p < 10^7 has a prime q = 1 mod 4 in (p, 2p).
#     (Cullinan-Hajir 2012 covers x >= 887; this covers everything below with a big margin.)
# (2) Proof construction, checked on EVERY odd square s = k^2 with k <= 3*10^6 whose primes are all 1 mod 4,
#     plus all "structured" squares (initial-segment primes, any even exponents) up to 10^80.
import math

N=10**7
sieve=bytearray([1])*(N+1); sieve[0]=sieve[1]=0
for i in range(2,int(N**.5)+1):
    if sieve[i]: sieve[i*i::i]=bytearray(len(range(i*i,N+1,i)))
P1=[p for p in range(5,N+1,4) if sieve[p]]
bad=[P1[i] for i in range(len(P1)-1) if P1[i]>=13 and P1[i+1]>=2*P1[i]]
print("(1) gap failures for 13<=p<1e7:", bad)

def Dof(f):
    r=1
    for e in f.values(): r*=e+1
    return r
def check(f):
    # f: prime->even exponent, defines s; returns True if construction works
    s=1
    for p,e in f.items(): s*=p**e
    p=max(f); q=next(r for r in P1 if r not in f)
    g=dict(f); g[p]-= 2 if f[p]>=4 else 1
    if g[p]==0: del g[p]
    g[q]=g.get(q,0)+1
    m=1
    for r,e in g.items(): m*=r**e
    return m%2==1 and m<2*s and math.isqrt(m)**2!=m and Dof(g)>=Dof(f)+1

# (2a) all k <= K with only 1-mod-4 prime factors
K=3*10**6
spf=list(range(K+1))
for i in range(2,int(K**.5)+1):
    if spf[i]==i:
        for j in range(i*i,K+1,i):
            if spf[j]==j: spf[j]=i
cnt=0; fails=[]
for k in range(5,K+1,2):
    x=k; f={}; ok=True
    while x>1:
        p=spf[x]
        if p%4!=1: ok=False; break
        e=0
        while x%p==0: x//=p; e+=1
        f[p]=2*e
    if not ok: continue
    if Dof(f)<5: continue
    cnt+=1
    if not check(f): fails.append(k)
print("(2a) odd squares k^2, k<=3e6, checked:",cnt,"failures:",fails[:5])

# (2b) structured: primes 5,13,17,... initial segment, any even exponents, s<=10^80
LIM=10**80; cnt2=0; fails2=[]
def rec(i,cur,f):
    global cnt2
    if f and Dof(f)>=5:
        cnt2+=1
        if not check(f): fails2.append(dict(f))
    p=P1[i]; e=2; v=cur*p*p
    while v<=LIM:
        f[p]=e; rec(i+1,v,f); del f[p]; e+=2; v*=p*p
rec(0,1,{})
print("(2b) structured squares <=1e80 checked:",cnt2,"failures:",fails2[:3])
