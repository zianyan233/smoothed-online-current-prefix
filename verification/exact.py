from collections import defaultdict
from fractions import Fraction as F
from itertools import product

# Two latent schedules, binary inputs/outcomes, two rounds, three pool slots.
q = 3
f = (((2, 0), (F(1, 2), F(3, 2))), ((1, 1), (2, 0)))
prior = (F(1, 3), F(2, 3))
def aggregate(law, key):
    result = defaultdict(F)
    for state, weight in law.items():
        result[key(state)] += weight
    return result
P, R = {}, {}
for w, z, u, j, k in product(range(2), product(range(2), repeat=q),
                             product(range(2), repeat=q), range(q), range(q)):
    a, b = f[w][0][z[j]], f[w][1][u[k]]
    s = sum(f[w][0][x] for x in z)
    t = sum(f[w][1][x] for x in u)
    m = prior[w] / 2**(2*q)
    state = (w, z, u, j, k)
    P[state] = m * F(a, q) * F(b, q)
    R[state] = m * (F(a, s) if s else F(1, q)) * (F(b, t) if t else F(1, q))
    assert P[state] == R[state] * F(s*t, q*q)
assert sum(P.values()) == sum(R.values()) == 1
# Reference: conditioning on a future pool alone cannot change the
# schedule posterior after seeing current pool and current spot.
rfull = aggregate(R, lambda a: (a[0], a[1], a[2], a[3]))
rpast = aggregate(R, lambda a: (a[0], a[1], a[3]))
for (w,z,u,j), mass in rfull.items():
    assert mass * 2**q == rpast[w,z,j]
# Plant: with selected inputs and a past label known, ghosts and both
# locations are ancillary. Use y1=w XOR x1 as the past label.
def obs(a):
    w,z,u,j,k = a
    return (z[j], u[k], z[j]^w)
po = aggregate(P, lambda a: (a[0], obs(a)))
for a, mass in P.items():
    assert mass * q*q * 2**(2*(q-1)) == po[a[0], obs(a)]
print("exact states:", len(P), "TV:", sum(abs(P[a]-R[a]) for a in P)/2)
