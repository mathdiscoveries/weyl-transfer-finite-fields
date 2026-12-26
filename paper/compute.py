"""Exact finite-field counts, independent small enumerations and kernel-source statistics."""

# Standard Library
from fractions import Fraction
import itertools
import json
from pathlib import Path
import random

# First Party
from ouropen_emit import Emitter


def prime_power_parts(q):
    """Return (p, k) if q = p^k with p prime and k >= 1; else raise."""
    assert isinstance(q, int) and q >= 2, f'not a prime power: {q}'
    d = 2
    n = q
    while d * d <= n:
        if n % d == 0:
            k = 0
            while n % d == 0:
                n //= d
                k += 1
            assert n == 1, f'not a prime power: {q}'
            return d, k
        d += 1
    return q, 1


def is_prime(p):
    if not isinstance(p, int) or p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def delta_twist(p):
    """delta(p) = prod_{i=0}^{p-1} (-1)^i * i! mod p."""
    assert is_prime(p) and p >= 3, f'odd prime required: {p}'
    prod = 1
    fact = 1
    for i in range(p):
        if i >= 1:
            fact *= i
        sign = -1 if (i & 1) else 1
        prod = (prod * sign * fact) % p
    return prod


def delta_twist_raw(p):
    """Integer product prod_{i=0}^{p-1} (-1)^i * i! (before mod p)."""
    assert is_prime(p) and p >= 3, f'odd prime required: {p}'
    prod = 1
    fact = 1
    for i in range(p):
        if i >= 1:
            fact *= i
        sign = -1 if (i & 1) else 1
        prod *= sign * fact
    return prod


# --------------------------------------------------------------- finite fields


class Field:
    """GF(p^k) represented by integer codes 0..q-1 with exact lookup tables."""

    def __init__(self, p, k, modulus):
        self.p, self.k, self.q = p, k, p ** k
        self.modulus = modulus
        q = self.q
        digits = [self._digits(x) for x in range(q)]
        self.add = [
            [self._code([(a + b) % p for a, b in zip(da, db)])
             for db in digits]
            for da in digits
        ]
        self.neg = [self._code([(-a) % p for a in da]) for da in digits]
        self.mul = [
            [self._polymul(da, db) for db in digits] for da in digits
        ]
        self.inv = [None] * q
        for a in range(1, q):
            hits = [b for b in range(1, q) if self.mul[a][b] == 1]
            assert len(hits) == 1, 'reducible modulus'
            self.inv[a] = hits[0]

    def _digits(self, x):
        out = []
        for _ in range(self.k):
            x, r = divmod(x, self.p)
            out.append(r)
        return out

    def _code(self, digits):
        out = 0
        for d in reversed(digits):
            out = out * self.p + d
        return out

    def _polymul(self, da, db):
        p, k = self.p, self.k
        prod = [0] * (2 * k - 1)
        for i, a in enumerate(da):
            for j, b in enumerate(db):
                prod[i + j] = (prod[i + j] + a * b) % p
        for d in range(2 * k - 2, k - 1, -1):
            c = prod[d]
            if c:
                for i in range(k + 1):
                    prod[d - k + i] = (
                        prod[d - k + i] - c * self.modulus[i]
                    ) % p
        return self._code(prod[:k])

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def power(self, a, e):
        out = 1
        while e:
            if e & 1:
                out = self.mul[out][a]
            a = self.mul[a][a]
            e >>= 1
        return out

    def scalar(self, n):
        return n % self.p


_FIELD_CACHE = {}


def get_field(q):
    if q in _FIELD_CACHE:
        return _FIELD_CACHE[q]
    table = {
        2: (2, 1, [0, 1]),
        3: (3, 1, [0, 1]),
        4: (2, 2, [1, 1, 1]),
        5: (5, 1, [0, 1]),
        8: (2, 3, [1, 1, 0, 1]),
        7: (7, 1, [0, 1]),
        9: (3, 2, [1, 0, 1]),
        16: (2, 4, [1, 1, 0, 0, 1]),
        25: (5, 2, [2, 0, 1]),
    }
    assert q in table, f'unsupported field order: {q}'
    p, k, mod = table[q]
    F = Field(p, k, mod)
    _FIELD_CACHE[q] = F
    return F


# --------------------------------------------------------------- matrix algebra


def mat_mul(F, A, B):
    n, r, c = len(A), len(B), len(B[0])
    add, mul = F.add, F.mul
    out = []
    for i in range(n):
        row = []
        Ai = A[i]
        for j in range(c):
            s = 0
            for t in range(r):
                s = add[s][mul[Ai[t]][B[t][j]]]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def mat_add(F, A, B):
    return tuple(
        tuple(F.add[a][b] for a, b in zip(ra, rb)) for ra, rb in zip(A, B)
    )


def mat_sub(F, A, B):
    return tuple(
        tuple(F.sub(a, b) for a, b in zip(ra, rb)) for ra, rb in zip(A, B)
    )


def mat_scale(F, c, A):
    return tuple(tuple(F.mul[c][a] for a in row) for row in A)


def identity(n):
    return tuple(
        tuple(1 if i == j else 0 for j in range(n)) for i in range(n)
    )


def zero_mat(n):
    return tuple(tuple(0 for _ in range(n)) for _ in range(n))


def transpose(A):
    return tuple(zip(*A))


def mat_pow(F, A, e):
    out = identity(len(A))
    while e:
        if e & 1:
            out = mat_mul(F, out, A)
        A = mat_mul(F, A, A)
        e >>= 1
    return out


def all_matrices(F, n):
    for flat in itertools.product(range(F.q), repeat=n * n):
        yield tuple(tuple(flat[i * n:(i + 1) * n]) for i in range(n))


def row_reduce(F, rows, ncols):
    rows = [list(r) for r in rows]
    pivots = []
    rank = 0
    for col in range(ncols):
        hit = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if hit is None:
            continue
        rows[rank], rows[hit] = rows[hit], rows[rank]
        piv = F.inv[rows[rank][col]]
        rows[rank] = [F.mul[piv][x] for x in rows[rank]]
        for i in range(len(rows)):
            c = rows[i][col]
            if i != rank and c:
                rows[i] = [
                    F.sub(x, F.mul[c][y]) for x, y in zip(rows[i], rows[rank])
                ]
        pivots.append(col)
        rank += 1
    return rows[:rank], pivots


def nullspace(F, rows, ncols):
    red, pivots = row_reduce(F, rows, ncols)
    free = [c for c in range(ncols) if c not in pivots]
    out = []
    for f in free:
        v = [0] * ncols
        v[f] = 1
        for r, pc in zip(red, pivots):
            v[pc] = F.neg[r[f]]
        out.append(v)
    return out


def is_invertible(F, A):
    return len(row_reduce(F, A, len(A))[1]) == len(A)


def mat_inverse(F, A):
    n = len(A)
    aug = [list(row) + list(e) for row, e in zip(A, identity(n))]
    red, pivots = row_reduce(F, aug, 2 * n)
    assert pivots[:n] == list(range(n)), 'singular matrix'
    return tuple(tuple(r[n:]) for r in red)


def ad_rows(F, A):
    n = len(A)
    rows = []
    for i in range(n):
        for j in range(n):
            row = [0] * (n * n)
            for t in range(n):
                row[t * n + j] = F.add[row[t * n + j]][A[i][t]]
                row[i * n + t] = F.sub(row[i * n + t], A[t][j])
            rows.append(row)
    return rows


def centralizer(F, A):
    return nullspace(F, ad_rows(F, A), len(A) ** 2)


def conj_table(E, q):
    return [E.power(x, q) for x in range(E.q)]


def star(sigma, A):
    return tuple(tuple(sigma[a] for a in col) for col in zip(*A))


# ---------------------------------------------- exact group orders and series


def order_gl(q, n):
    prime_power_parts(q)
    assert isinstance(n, int) and n >= 0
    out = 1
    for i in range(n):
        out *= q ** n - q ** i
    return out


def order_u(q, n):
    prime_power_parts(q)
    assert isinstance(n, int) and n >= 0
    out = q ** (n * (n - 1) // 2)
    for i in range(1, n + 1):
        out *= q ** i - ((-1) ** i)
    return out


def order_o_formula(q, n):
    """Exact order of O_n(q) = {g in M_n(F_q) : g g^T = I_n} in every char."""
    p, _ = prime_power_parts(q)
    assert isinstance(n, int) and n >= 0
    if n == 0:
        return 1
    if p == 2:
        if n % 2 == 1:
            ell = n // 2
            out = q ** (ell * ell)
            for i in range(1, ell + 1):
                out *= q ** (2 * i) - 1
            return out
        ell = n // 2
        out = q ** (ell * ell)
        for i in range(1, ell):
            out *= q ** (2 * i) - 1
        return out
    if n % 2 == 1:
        ell = n // 2
        out = 2 * (q ** (ell * ell))
        for i in range(1, ell + 1):
            out *= q ** (2 * i) - 1
        return out
    ell = n // 2
    eps = -1 if ((ell % 2 == 1) and (q % 4 == 3)) else 1
    out = 2 * (q ** (ell * (ell - 1))) * (q ** ell - eps)
    for i in range(1, ell):
        out *= q ** (2 * i) - 1
    return out


def euler_factor(q, ratio, degree):
    out = [Fraction(1)]
    denom = Fraction(1)
    for k in range(1, degree + 1):
        denom *= 1 - ratio ** k
        out.append(Fraction(q ** k * denom.denominator, denom.numerator))
    return out


def series_coefficients(q, ratio, degree):
    prime_power_parts(q)
    assert isinstance(degree, int) and degree >= 0
    out = [Fraction(0)] * (degree + 1)
    out[0] = Fraction(1)
    base = euler_factor(q, ratio, degree)
    for i in range(1, degree + 1):
        factor = [Fraction(0)] * (degree + 1)
        for k, c in enumerate(base):
            if i * k <= degree:
                factor[i * k] = c
        out = [
            sum((out[a] * factor[d - a] for a in range(d + 1)), Fraction(0))
            for d in range(degree + 1)
        ]
    return out


# Displayed terms of OEIS A308088 (offset 1), consulted 2026-11-30.
OEIS_NORMAL = (
    2, 8, 80, 1472, 56192, 3934208, 557649920, 154665746432,
    83981573292032, 90656969911697408, 191663762735429058560,
    816623493449643135598592, 6807306516856330830869430272,
    114384746962912858679314227396608,
)


def jovovic_normal_counts(length):
    """Unnormalize coefficients of 1-G(u²)+(1+2u)C(u²) over Q."""
    degree = length // 2
    g = series_coefficients(2, Fraction(1, 4), degree)
    c = g.copy()
    for d in range(1, degree + 1):
        # Divide the truncated series by 1 - 4*x^d.
        for j in range(d, degree + 1):
            c[j] += 4 * c[j - d]
    counts = []
    for n in range(1, length + 1):
        m = n // 2
        coefficient = 2 * c[m] if n % 2 else c[m] - g[m]
        count = coefficient * order_o_formula(2, n)
        assert count.denominator == 1
        counts.append(count.numerator)
    return tuple(counts)


def exact_commuting_count(q, m):
    prime_power_parts(q)
    assert isinstance(m, int) and m >= 0
    ff = series_coefficients(q, Fraction(1, q), m)
    val = order_gl(q, m) * ff[m]
    assert val.denominator == 1
    return val.numerator


def exact_unormal_count(q, m):
    prime_power_parts(q)
    assert isinstance(m, int) and m >= 0
    fg = series_coefficients(q, Fraction(-1, q), m)
    val = order_u(q, m) * fg[m]
    assert val.denominator == 1
    return val.numerator


def exact_weyl_count(q, n):
    p, _ = prime_power_parts(q)
    assert isinstance(n, int) and n >= 0
    if n == 0:
        return 1
    if n % p != 0:
        return 0
    m = n // p
    val = Fraction(order_gl(q, n) * exact_commuting_count(q, m),
                   order_gl(q, m))
    assert val.denominator == 1
    return val.numerator


def exact_herm_count(q, n):
    p, _ = prime_power_parts(q)
    assert isinstance(n, int) and n >= 0
    if n == 0:
        return 1
    if n % p != 0:
        return 0
    m = n // p
    val = Fraction(order_u(q, n) * exact_unormal_count(q, m), order_u(q, m))
    assert val.denominator == 1
    return val.numerator


# ------------------------------------------------------ direct enumerators


def count_normal_direct(F, m):
    assert isinstance(m, int) and 0 <= m <= 3
    if m == 0:
        return 1
    if F.q == 2 and m == 3:
        total = 0
        for code in range(1 << 9):
            rows = [(code >> (3 * i)) & 7 for i in range(3)]
            cols = [
                sum(((rows[i] >> j) & 1) << i for i in range(3))
                for j in range(3)
            ]
            ok = True
            for i in range(3):
                for j in range(i, 3):
                    a = bin(rows[i] & rows[j]).count('1') & 1
                    b = bin(cols[i] & cols[j]).count('1') & 1
                    if a != b:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                total += 1
        return total
    assert F.q ** (m * m) <= 5000, f'direct normal range exceeded: q={F.q}, m={m}'
    return sum(
        1 for X in all_matrices(F, m)
        if mat_mul(F, X, transpose(X)) == mat_mul(F, transpose(X), X)
    )


def exact_transpose_count(q, n):
    p, _ = prime_power_parts(q)
    assert isinstance(n, int) and n >= 0
    if n == 0:
        return 1
    if n % p != 0:
        return 0
    m = n // p
    if m == 1:
        nu_m = q
    else:
        nu_m = count_normal_direct(get_field(q), m)
    val = Fraction(order_o_formula(q, n) * nu_m, order_o_formula(q, m))
    assert val.denominator == 1
    return val.numerator


def count_weyl_direct(F, n):
    assert isinstance(n, int) and 1 <= n <= 4
    total = 0
    diag = [i * n + i for i in range(n)]
    for A in all_matrices(F, n):
        if A[0][0]:
            continue
        basis = centralizer(F, A)
        ok = True
        for z in basis:
            s = 0
            for d in diag:
                s = F.add[s][z[d]]
            if s:
                ok = False
                break
        if ok:
            total += F.q ** len(basis)
    return total * F.q


def count_weyl_bits(n):
    assert isinstance(n, int) and 1 <= n <= 4
    nn = n * n
    ident = sum(1 << (i * n + i) for i in range(n))
    total = 0
    for code in range(1 << nn):
        if code & 1:
            continue
        A = [[(code >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]
        basis = {}
        for k in range(n):
            for ll in range(n):
                v = 0
                for i in range(n):
                    if A[i][k]:
                        v ^= 1 << (i * n + ll)
                for j in range(n):
                    if A[ll][j]:
                        v ^= 1 << (k * n + j)
                while v:
                    h = v.bit_length()
                    if h in basis:
                        v ^= basis[h]
                    else:
                        basis[h] = v
                        break
        v = ident
        while v:
            h = v.bit_length()
            if h not in basis:
                break
            v ^= basis[h]
        if not v:
            total += 1 << (nn - len(basis))
    return total * 2


def count_transpose_direct(F, n):
    assert isinstance(n, int) and 1 <= n <= 3
    ident = identity(n)
    return sum(
        1 for A in all_matrices(F, n)
        if mat_sub(F, mat_mul(F, A, transpose(A)),
                   mat_mul(F, transpose(A), A)) == ident
    )


def count_transpose_bits(n):
    assert isinstance(n, int) and 1 <= n <= 4
    total = 0
    for code in range(1 << (n * n)):
        rows = [(code >> (i * n)) & ((1 << n) - 1) for i in range(n)]
        cols = [
            sum(((rows[i] >> j) & 1) << i for i in range(n))
            for j in range(n)
        ]
        ok = True
        for i in range(n):
            for j in range(i, n):
                lhs = (bin(rows[i] & rows[j]).count('1')
                       + bin(cols[i] & cols[j]).count('1')) & 1
                if lhs != (1 if i == j else 0):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            total += 1
    return total


def count_hermitian_direct(E, sigma, n):
    assert isinstance(n, int) and 1 <= n <= 2
    ident = identity(n)
    return sum(
        1 for A in all_matrices(E, n)
        if mat_sub(E, mat_mul(E, A, star(sigma, A)),
                   mat_mul(E, star(sigma, A), A)) == ident
    )


def count_commuting_direct(F, m):
    return sum(F.q ** len(centralizer(F, A)) for A in all_matrices(F, m))


def count_unormal_direct(E, sigma, m):
    """Count normal matrices by comparing row and column Gram matrices."""
    vectors = list(itertools.product(range(E.q), repeat=m))
    index = {vector: i for i, vector in enumerate(vectors)}

    def inner(v, w):
        out = 0
        for x, y in zip(v, w):
            out = E.add[out][E.mul[x][sigma[y]]]
        return out

    gram = [[inner(v, w) for w in vectors] for v in vectors]
    upper = tuple(itertools.combinations_with_replacement(range(m), 2))
    total = 0
    for rows in itertools.product(range(len(vectors)), repeat=m):
        cols = [index[v] for v in zip(*(vectors[i] for i in rows))]
        # AA* and A*A are Hermitian; the column product conjugates on the left.
        if all(gram[rows[i]][rows[j]] == gram[cols[j]][cols[i]]
               for i, j in upper):
            total += 1
    return total


def count_orthonormal_frames(F, n):
    """|O_n(q)| as the number of ordered orthonormal frames of F^n.

    Independent of order_o_formula: rows of g with g g^T = I_n are exactly
    the ordered orthonormal frames, counted here by depth-first search.
    """
    assert isinstance(n, int) and 1 <= n <= 6 and F.q ** n <= 750
    add, mul = F.add, F.mul

    def dot(u, v):
        s = 0
        for a, b in zip(u, v):
            s = add[s][mul[a][b]]
        return s

    units = [v for v in itertools.product(range(F.q), repeat=n)
             if dot(v, v) == 1]

    def rec(cands, depth):
        if depth == n - 1:
            return len(cands)
        return sum(rec([w for w in cands if dot(v, w) == 0], depth + 1)
                   for v in cands)

    return rec(units, 0)


def count_orthogonal_householder(F, n):
    """Direct |O_n(q)| for odd q via exhaustive unit vectors + explicit reflections.

    Verifies constructively that every unit vector u in F^n is reached from e_1
    by an explicit orthogonal matrix R in O_n(q) (with R^T R = I_n), then
    multiplies |{v : v.v = 1}| by the direct frame count |O_{n-1}(q)|.
    """
    assert F.p % 2 == 1 and 2 <= n <= 6 and F.q ** n <= 3500
    add, mul = F.add, F.mul
    neg_two = F.neg[F.scalar(2)]

    def dot(u, v):
        s = 0
        for a, b in zip(u, v):
            s = add[s][mul[a][b]]
        return s

    units = [v for v in itertools.product(range(F.q), repeat=n)
             if dot(v, v) == 1]
    e1 = (1,) + (0,) * (n - 1)
    for u in units:
        if u == e1:
            continue
        diff = tuple(F.sub(u[i], e1[i]) for i in range(n))
        d_norm = dot(diff, diff)
        sign = 1
        if d_norm == 0:
            diff = tuple(F.add[u[i]][e1[i]] for i in range(n))
            d_norm = dot(diff, diff)
            sign = F.neg[1]
        assert d_norm != 0
        inv_norm = F.inv[d_norm]
        # Construct R = sign * (I - 2 * diff * diff^T / d_norm) and verify R e_1 = u.
        coeff = F.mul[neg_two][inv_norm]
        R = []
        for i in range(n):
            row = []
            for j in range(n):
                entry = F.add[1 if i == j else 0][F.mul[coeff][F.mul[diff[i]][diff[j]]]]
                row.append(F.mul[sign][entry])
            R.append(tuple(row))
        R = tuple(R)
        assert mat_mul(F, R, transpose(R)) == identity(n)
        assert tuple(R[i][0] for i in range(n)) == u
    return len(units) * count_orthonormal_frames(F, n - 1)


def direct_o_order(q, n):
    """Compute |O_n(q)| directly from frames / Householder fibration, never formulas."""
    prime_power_parts(q)
    assert isinstance(n, int) and n >= 0
    if n == 0:
        return 1
    F = get_field(q)
    if F.q ** (n * n) <= 5000:
        return count_orthogonal_direct(F, n)
    if F.p % 2 == 1 and F.q ** n >= 700 and n >= 5:
        return count_orthogonal_householder(F, n)
    if F.q ** n <= 750 and n <= 6:
        return count_orthonormal_frames(F, n)
    return count_orthogonal_householder(F, n)


def table_direct_weyl(q, n):
    """Compute Table 1 W_n(q) from direct C_m(q) enumeration without Feit-Fine."""
    p, _ = prime_power_parts(q)
    if n % p != 0:
        return 0
    m = n // p
    cm = count_commuting_direct(get_field(q), m)
    val = Fraction(order_gl(q, n) * cm, order_gl(q, m))
    assert val.denominator == 1
    return val.numerator


def table_direct_herm(q, n):
    """Compute Table 1 H_n(q) from direct nu^U_m(q) enumeration without Fulman-Guralnick."""
    p, _ = prime_power_parts(q)
    if n % p != 0:
        return 0
    m = n // p
    E = get_field(q * q)
    num_u = count_unormal_direct(E, conj_table(E, q), m)
    val = Fraction(order_u(q, n) * num_u, order_u(q, m))
    assert val.denominator == 1
    return val.numerator


def table_direct_transpose(q, n):
    """Compute Table 1 T_n(q) from direct nu_m(q) and direct |O_n(q)|/|O_m(q)|."""
    p, _ = prime_power_parts(q)
    if n % p != 0:
        return 0
    m = n // p
    nu_m = count_normal_direct(get_field(q), m)
    val = Fraction(direct_o_order(q, n) * nu_m, direct_o_order(q, m))
    assert val.denominator == 1
    return val.numerator


def odd_orth_order_poly(q, ell):
    """2 q^(ell^2) prod_{i=1}^{ell} (q^(2i) - 1), the cited |O_{2ell+1}(q)|."""
    assert q % 2 == 1 and ell >= 1
    out = 2 * q ** (ell * ell)
    for i in range(1, ell + 1):
        out *= q ** (2 * i) - 1
    return out


def count_orthogonal_direct(F, n):
    ident = identity(n)
    return sum(
        1 for g in all_matrices(F, n)
        if mat_mul(F, g, transpose(g)) == ident
    )


# -------------------------------------------- Proposition 21 & Lemma 25 replays


def iterate_power_cycle(F, T, base, steps):
    seen = {}
    seq = []
    cur = T
    while cur not in seen:
        seen[cur] = len(seq)
        seq.append(cur)
        if len(seq) - 1 == steps:
            return cur
        cur = mat_pow(F, cur, base)
    mu = seen[cur]
    lam = len(seq) - mu
    return seq[mu + (steps - mu) % lam]


def pure_powers(F, T):
    n = len(T)
    fact = 1
    for i in range(2, n + 1):
        fact *= i
    semi = iterate_power_cycle(F, T, F.p, F.k * fact)
    root = iterate_power_cycle(F, T, F.p, 2 * F.k * fact - 1)
    return semi, root


def artin_schreier_root(F, z):
    n = len(z)
    t = zero_mat(n)
    term = z
    while term != zero_mat(n):
        t = mat_sub(F, t, term)
        term = mat_pow(F, term, F.p)
    return t


def g_weights(F, t):
    m = len(t)
    out = [identity(m)]
    for j in range(1, F.p):
        shifted = mat_sub(F, t, mat_scale(F, F.scalar(j), identity(m)))
        out.append(mat_mul(F, out[-1], shifted))
    return out


def block_matrix(blocks):
    m = next(len(b) for row in blocks for b in row if b is not None)
    size = len(blocks) * m
    out = [[0] * size for _ in range(size)]
    for bi, row in enumerate(blocks):
        for bj, b in enumerate(row):
            if b is None:
                continue
            for i in range(m):
                for j in range(m):
                    out[bi * m + i][bj * m + j] = b[i][j]
    return tuple(tuple(r) for r in out)


def inverse_p_cycle(F, C, D):
    p = F.p
    Cs, a = pure_powers(F, C)
    Ds, b = pure_powers(F, D)
    u, v = mat_sub(F, C, Cs), mat_sub(F, D, Ds)
    t = artin_schreier_root(F, mat_mul(F, u, v))
    g = g_weights(F, t)
    m = len(C)
    X = [[None] * p for _ in range(p)]
    Y = [[None] * p for _ in range(p)]
    for i in range(p - 1):
        X[i + 1][i] = identity(m)
    X[0][p - 1] = u
    for i in range(1, p):
        Y[i - 1][i] = mat_sub(F, t, mat_scale(F, F.scalar(i), identity(m)))
    Y[p - 1][0] = mat_mul(F, mat_inverse(F, g[p - 1]), v)
    diag_a = [[a if i == j else None for j in range(p)] for i in range(p)]
    diag_b = [[b if i == j else None for j in range(p)] for i in range(p)]
    return (
        mat_add(F, block_matrix(X), block_matrix(diag_a)),
        mat_add(F, block_matrix(Y), block_matrix(diag_b)),
    )


def forward_reduction(F, P, Q):
    n = len(P)
    C, D = mat_pow(F, P, F.p), mat_pow(F, Q, F.p)
    Cs, a = pure_powers(F, C)
    Ds, b = pure_powers(F, D)
    u, v = mat_sub(F, C, Cs), mat_sub(F, D, Ds)
    X, Y = mat_sub(F, P, a), mat_sub(F, Q, b)
    t = artin_schreier_root(F, mat_mul(F, u, v))
    L = mat_sub(F, mat_mul(F, X, Y), t)
    spaces = []
    for i in range(F.p):
        shifted = mat_add(F, L, mat_scale(F, F.scalar(i), identity(n)))
        spaces.append(nullspace(F, shifted, n))
    return dict(L=L, spaces=spaces)


def intertwiner_rows(F, A1, A2):
    """Rows of the linear map h -> A2 h - h A1 on n x n matrices h."""
    n = len(A1)
    rows = []
    for i in range(n):
        for j in range(n):
            row = [0] * (n * n)
            for t in range(n):
                row[t * n + j] = F.add[row[t * n + j]][A2[i][t]]
                row[i * n + t] = F.sub(row[i * n + t], A1[t][j])
            rows.append(row)
    return rows


def span_matrices(F, basis, n):
    """Every F-linear combination of the flattened n x n basis vectors."""
    for coeffs in itertools.product(range(F.q), repeat=len(basis)):
        flat = [0] * (n * n)
        for c, vec in zip(coeffs, basis):
            if c:
                flat = [F.add[x][F.mul[c][y]] for x, y in zip(flat, vec)]
        yield tuple(tuple(flat[i * n:(i + 1) * n]) for i in range(n))


def intertwiners(F, pair1, pair2):
    """All h with h A1 = A2 h and h B1 = B2 h (A, B of pair1 to pair2)."""
    n = len(pair1[0])
    rows = []
    for M1, M2 in zip(pair1, pair2):
        rows += intertwiner_rows(F, M1, M2)
    return span_matrices(F, nullspace(F, rows, n * n), n)


def aut_order(F, pair):
    """|Aut| of a pair: invertible matrices commuting with both members."""
    return sum(1 for h in intertwiners(F, pair, pair) if is_invertible(F, h))


def simultaneously_similar(F, pair1, pair2):
    """True when some invertible h conjugates pair1 onto pair2."""
    return any(is_invertible(F, h) for h in intertwiners(F, pair1, pair2))


def restrict(F, A, basis):
    """Matrix of A on the A-stable subspace spanned by the column vectors."""
    k, n = len(basis), len(A)
    cols = []
    for b in basis:
        w = [0] * n
        for i in range(n):
            for j in range(n):
                w[i] = F.add[w[i]][F.mul[A[i][j]][b[j]]]
        aug = [[basis[c][i] for c in range(k)] + [w[i]] for i in range(n)]
        red, pivots = row_reduce(F, aug, k + 1)
        assert pivots == list(range(k)), 'subspace is not A-stable'
        cols.append([red[r][k] for r in range(k)])
    return tuple(tuple(cols[j][i] for j in range(k)) for i in range(k))


def run_replays():
    """Cross-check formulas, adjoints and reconstructed cycles over explicit fields."""
    # Direct enumerations matching transfer predictions
    F2, F3, F4 = get_field(2), get_field(3), get_field(4)
    assert count_weyl_direct(F2, 2) == exact_weyl_count(2, 2)
    assert count_weyl_direct(F2, 3) == 0
    assert count_weyl_bits(4) == exact_weyl_count(2, 4)
    assert count_weyl_direct(F3, 2) == 0
    assert count_weyl_direct(F3, 3) == exact_weyl_count(3, 3)
    assert count_weyl_direct(F4, 2) == exact_weyl_count(4, 2)

    assert count_transpose_direct(F2, 2) == exact_transpose_count(2, 2)
    assert count_transpose_bits(3) == 0
    assert count_transpose_bits(4) == exact_transpose_count(2, 4)
    assert count_transpose_direct(F3, 2) == 0
    assert count_transpose_direct(F3, 3) == exact_transpose_count(3, 3)
    assert count_transpose_direct(F4, 2) == exact_transpose_count(4, 2)

    E4, E9, E16 = get_field(4), get_field(9), get_field(16)
    s4, s9, s16 = conj_table(E4, 2), conj_table(E9, 3), conj_table(E16, 4)
    assert count_hermitian_direct(E4, s4, 2) == exact_herm_count(2, 2)
    assert count_hermitian_direct(E9, s9, 2) == 0
    assert count_hermitian_direct(E16, s16, 2) == exact_herm_count(4, 2)
    assert count_unormal_direct(E4, s4, 2) == exact_unormal_count(2, 2)
    assert count_commuting_direct(F2, 2) == exact_commuting_count(2, 2)

    # Cross-check orthogonal orders by direct enumeration
    for F, n in ((F2, 1), (F2, 2), (F2, 3), (F3, 1), (F3, 2), (F4, 2)):
        assert count_orthogonal_direct(F, n) == order_o_formula(F.q, n)

    # Exhaustive check of Lemma 25 on all 2x2 matrices over F_4 and F_9
    for q in (2, 3):
        E = get_field(q * q)
        s = conj_table(E, q)
        e = next(x for x in range(E.q) if s[x] != x)
        theta = next(x for x in range(1, E.q) if s[x] == E.neg[x])
        scale = E.inv[E.sub(e, s[e])]
        for A in all_matrices(E, 2):
            As = star(s, A)
            K = mat_scale(E, scale, mat_sub(E, A, As))
            H = mat_sub(E, A, mat_scale(E, e, K))
            assert star(s, H) == H and star(s, K) == K
            lhs = mat_sub(E, mat_mul(E, A, As), mat_mul(E, As, A))
            HK = mat_sub(E, mat_mul(E, H, K), mat_mul(E, K, H))
            rhs = mat_scale(E, E.sub(s[e], e), HK)
            assert lhs == rhs
            tH = mat_scale(E, theta, H)
            assert star(s, tH) == mat_scale(E, E.neg[1], tH)

    # Round-trip witnesses for Proposition 21
    rng = random.Random(17)
    aut_orders, z_nonzero, frob_nontrivial = [], [], []
    def jordan(F, m, eig):
        return tuple(
            tuple(eig if i == j else (1 if j == i + 1 else 0)
                  for j in range(m))
            for i in range(m)
        )
    for q, C, D in (
        (2, jordan(F2, 3, 0), jordan(F2, 3, 0)),
        (3, jordan(F3, 2, 1), jordan(F3, 2, 2)),
        (4, ((2,),), ((3,),)),
    ):
        F = get_field(q)
        P, Q = inverse_p_cycle(F, C, D)
        n = len(P)
        assert mat_sub(F, mat_mul(F, P, Q), mat_mul(F, Q, P)) == identity(n)
        while True:
            g = tuple(
                tuple(rng.randrange(F.q) for _ in range(n)) for _ in range(n)
            )
            if is_invertible(F, g):
                break
        gi = mat_inverse(F, g)
        P2 = mat_mul(F, mat_mul(F, g, P), gi)
        Q2 = mat_mul(F, mat_mul(F, g, Q), gi)
        red = forward_reduction(F, P2, Q2)
        assert mat_pow(F, red['L'], F.p) == red['L']
        assert [len(sp) for sp in red['spaces']] == [len(C)] * F.p
        # Round trip: (P2^p, Q2^p) restricted to V_0 = ker(L) is
        # simultaneously similar to the starting commuting pair (C, D).
        V0 = red['spaces'][0]
        back = (restrict(F, mat_pow(F, P2, F.p), V0),
                restrict(F, mat_pow(F, Q2, F.p), V0))
        assert simultaneously_similar(F, (C, D), back)
        # Automorphism groups: |Aut(V)| of the scrambled Weyl pair equals
        # |Aut(W)| of the commuting pair (exact enumeration of both).
        aut_w = aut_order(F, (C, D))
        assert aut_order(F, (P2, Q2)) == aut_w
        aut_orders.append(aut_w)
        # Witness features of the three instances: nonzero z = uv, and a
        # Frobenius p-th root a of the semisimple part with a != C_s.
        Cs, a = pure_powers(F, C)
        Ds, _ = pure_powers(F, D)
        z = mat_mul(F, mat_sub(F, C, Cs), mat_sub(F, D, Ds))
        z_nonzero.append(z != zero_mat(len(C)))
        frob_nontrivial.append(mat_pow(F, a, F.p) == Cs and a != Cs)
    assert aut_orders == [4, 6, 3]
    assert z_nonzero == [True, False, False]
    assert frob_nontrivial == [False, False, True]
    # Negative control: the similarity test separates non-conjugate pairs.
    J1, J2 = jordan(F3, 2, 1), jordan(F3, 2, 2)
    assert not simultaneously_similar(F3, (J1, J2), (J2, J1))



def binary_witness():
    from itertools import product
    bits = (0, 1)
    mats = list(product(bits, repeat=4))
    def entry(A, B, i, j):
        return A[2*i]*B[j] ^ A[2*i+1]*B[j+2]
    def weyl(A, B):
        return all(entry(A, B, i, j) ^ entry(B, A, i, j)
                   == (i == j) for i in bits for j in bits)
    return sum(weyl(A, B) for A in mats for B in mats)


def main():
    out = Emitter()
    tb_data = json.loads(
        (Path(__file__).resolve().parent / 'trust-boundary.json').read_text()
    )
    tb_claims = tb_data['claims']
    main_claims = [claim for claim in tb_claims if claim['in_main']]
    lean = sum(claim['tier'] == 'lean_kernel' for claim in main_claims)
    written = sum(claim['tier'] == 'written' for claim in main_claims)
    lean_all = sum(claim['tier'] == 'lean_kernel' for claim in tb_claims)
    # The compared surface is pinned here and checked against the copy of
    # the Lean comparator in inputs/lean/ (else against the findings tree).
    # Without either the pin keeps the replay identical.
    compared_pin = (
        'WeylTransferFiniteFields.weylCount_eq_zero_of_not_dvd',
        'WeylTransferFiniteFields.weylCount_transfer',
        'WeylTransferFiniteFields.weylCount_char',
        'WeylTransferFiniteFields.weylCount_two_of_ringChar_eq_two',
        'WeylTransferFiniteFields.transposeWeylCount_eq_zero_of_not_dvd',
        'WeylTransferFiniteFields.transposeWeylCount_transfer',
        'WeylTransferFiniteFields.transposeWeylCount_char_of_ringChar_ne_two',
        'WeylTransferFiniteFields.transposeWeylCount_two_of_ringChar_eq_two',
        'WeylTransferFiniteFields.hermWeylCount_eq_zero_of_not_dvd',
        'WeylTransferFiniteFields.hermWeylCount_transfer',
        'WeylTransferFiniteFields.hermWeylCount_char',
        'WeylTransferFiniteFields.hermWeylCount_two_of_ringChar_eq_two',
        'WeylTransferFiniteFields.orthogonalCount_odd',
        'WeylTransferFiniteFields.transposeWeylCount_char_closed',
        'WeylTransferFiniteFields.transposeWeylCount_three',
        'WeylTransferFiniteFields.hermNormalCount_eq_skewCommutingCount',
        'WeylTransferFiniteFields.weylSeries_isProdExpansion_iff',
        'WeylTransferFiniteFields.hermSeries_isProdExpansion_iff',
        'WeylTransferFiniteFields.weyl_canonical_reduction',
        'WeylTransferFiniteFields.herm_decomp_and_skew_bijection',
        'WeylTransferFiniteFields.weyl_series_coeff',
        'WeylTransferFiniteFields.transpose_series_coeff',
        'WeylTransferFiniteFields.herm_series_coeff',
        'WeylTransferFiniteFields.weylSeries_eq_expand',
        'WeylTransferFiniteFields.transposeSeries_eq_expand',
        'WeylTransferFiniteFields.hermSeries_eq_expand',
        'WeylTransferFiniteFields.feitFineHyp_all_finite_fields',
        'WeylTransferFiniteFields.weylSeries_isProdExpansion_unconditional',
    )
    here = Path(__file__).resolve().parent
    for comparator_path in (
            here.joinpath('inputs', 'lean', 'comparator.json'),
            here.parents[2].joinpath('findings', 'weyl-transfer-finite-fields',
                                     'lean', 'comparator.json'),
    ):
        if comparator_path.is_file():
            shipped = json.loads(comparator_path.read_text())['theorem_names']
            if list(shipped) != list(compared_pin):
                raise AssertionError(
                    f'comparator pin drifted from {comparator_path}')
            break
    compared = set(compared_pin)
    comparator_count = len(compared_pin)
    claim_decls = {
        claim.get('lean_decl') or claim.get('partial_lean_decl')
        for claim in tb_claims
        if claim.get('lean_decl') or claim.get('partial_lean_decl')
    }
    out.check('comparator_covers_claims', claim_decls <= compared)
    out.check('comparator_unique', comparator_count == len(compared))
    out.check('coverage_partition', lean + written == len(main_claims))
    out.emit_ratio('coverage', lean, len(main_claims))
    out.emit('written', written)
    out.emit('lean_all', lean_all)
    out.emit('comparator_count', comparator_count)
    run_replays()
    out.check('binary_witness', binary_witness() == exact_weyl_count(2, 2))

    # Every Table 1 entry is computed via direct C_m, nu_m, nu^U_m enumerations
    # and direct frame/Householder |O_r(q)| counts, cross-checked against series.
    cases = ((2, 2), (2, 3), (2, 4), (2, 6), (3, 3), (3, 6), (4, 2), (4, 4), (5, 5))
    for q, n in cases:
        w_dir = table_direct_weyl(q, n)
        t_dir = table_direct_transpose(q, n)
        h_dir = table_direct_herm(q, n)
        out.check(f'W{q}n{n}_series_match', w_dir == exact_weyl_count(q, n))
        out.check(f'T{q}n{n}_formula_match', t_dir == exact_transpose_count(q, n))
        out.check(f'H{q}n{n}_series_match', h_dir == exact_herm_count(q, n))
        out.emit(f'W{q}n{n}', w_dir)
        out.emit(f'T{q}n{n}', t_dir)
        out.emit(f'H{q}n{n}', h_dir)
    # Cross-check even-dim and char-2 orthogonal orders directly via frames / Householder.
    for q, n in ((2, 4), (2, 5), (2, 6), (4, 4), (3, 6), (5, 5)):
        o_dir = direct_o_order(q, n)
        out.check(f'O{n}q{q}_direct_order', o_dir == order_o_formula(q, n))
    # The figure also uses ordinary counts beyond the printed table.
    for q in (2, 3, 4):
        for n in range(1, 11):
            if (q, n) not in cases:
                out.emit(f'W{q}n{n}', exact_weyl_count(q, n), auxiliary=True)
    count = count_commuting_direct(get_field(2), 3)
    out.check('ordinary_centralizers', count == exact_commuting_count(2, 3))
    out.emit('commuting', count)
    field = get_field(4)
    normal = count_unormal_direct(field, conj_table(field, 2), 3)
    out.check('hermitian_gram_matrices', normal == exact_unormal_count(2, 3))
    out.emit('unitary_normal', normal)
    terms = jovovic_normal_counts(len(OEIS_NORMAL))
    out.check('jovovic_listed_terms', terms == OEIS_NORMAL)
    out.emit('oeis_terms', len(terms))
    out.emit('twist_five', delta_twist(5))
    for q, n in ((3, 3), (5, 3), (7, 3), (9, 3), (3, 5)):
        key = f'frames{n}q{q}'
        frames = count_orthonormal_frames(get_field(q), n)
        out.check(key + '_order', frames == order_o_formula(q, n))
        out.emit(key, frames)
    out.save()


if __name__ == '__main__':
    main()
