"""Independent exact rational checks of the queue formulas, not a proof."""
from fractions import Fraction as F
from itertools import product

def direct(lam, M, s, k):
    r, a = lam/M, lam/(M-s)
    if s == 0:
        return 1/(M-lam)+1/M
    weights = [a**i for i in range(1,k+1)]
    tail = a**k*r
    z = 1 + sum(weights) + tail/(1-r)
    m = sum(w*(i+1) for i,w in enumerate(weights,1))
    m += tail*((k+3)/(1-r)+r/(1-r)**2)
    return m/z/lam

def centered(lam, M, s, k):
    r, x, a = lam/M, s/M, lam/(M-s)
    base = r/(1-r)+2*r
    d = sum(a**i*(x*(2+F(i)/(1-r))-1) for i in range(1,k+1))
    z = (1+x*sum(a**i for i in range(1,k+1)))/(1-r)
    return (base+d/z)/lam

def optimum(lam, M, s):
    if s == 0:
        return direct(lam,M,s,0)
    x = s/M
    # From i >= ceil(1/x), the bracket is nonnegative, even when r is small.
    kmax = (x.denominator+x.numerator-1)//x.numerator
    return min(direct(lam,M,s,k) for k in range(kmax+1))

def many(lam, rates, cutoffs):
    end = cutoffs[-1]
    r = lam/sum(rates)
    z, m, w = F(1), F(0), F(1)
    for n in range(1,end):
        count = sum(t<=n for t in cutoffs)
        w *= lam/sum(rates[:count])
        z += w
        m += w*(n+count)
    w *= r
    count = len(rates)
    z += w/(1-r)
    m += w*((end+count)/(1-r)+r/(1-r)**2)
    return m/z/lam

matches = 0
for l,p,k in product(range(1,16),range(1,11),range(19)):
    lam, s = F(l,16), F(p,20)
    assert direct(lam,F(1),s,k) == centered(lam,F(1),s,k)
    matches += 1

pairs = 0
for l in range(1,13):
    lam = F(l,13)
    boundary = (1-lam)/(3-2*lam)
    grid = sorted({F(i,48) for i in range(25)} | {boundary})
    vals = [optimum(lam,F(1),s) for s in grid]
    for s,t,u,v in zip(grid,grid[1:],vals,vals[1:]):
        assert u <= v
        if s<boundary:
            assert u < v
        pairs += 1
    assert vals[grid.index(boundary)] == F(1)/(1-lam)+2
    assert vals[0] == F(1)/(1-lam)+1

multi = 0
for m in range(2,9):
    rates = list(map(F,range(m,0,-1)))
    more = rates[:]
    more[0] += F(3,4)
    more[-1] -= F(3,4)
    for offset,l in product(range(7),range(1,10)):
        cutoffs = [1]+[1+(i*(offset+1))//2 for i in range(1,m)]
        lam = sum(rates)*F(l,10)
        assert many(lam,more,cutoffs) <= many(lam,rates,cutoffs)
        multi += 1

assert optimum(F(1,2),F(1),F(1,5)) == F(35,9)
assert optimum(F(1,2),F(1),F(1,4)) == 4
print(f"Exact checks: {matches} cutoff formulas, {pairs} ordered adjacent splits, "
      f"{multi} many-server policy comparisons, and the worked example.")
