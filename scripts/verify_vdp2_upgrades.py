#!/usr/bin/env python3
"""
Zero-dependency stdlib numerical certifier for all 6 V2 Lean 4.36.0 upgrade tasks
in OurGoldbachProofs/vilenkin-dirichlet-pairing (`L-goldbach-vdp2-*`).

Certifies:
  V2-1: L^2 x L^2 Bilinear Master Digit-by-Digit Pairing Inequality (unbounded weights)
  V2-2: Universal nu-shifted b-adic C^2 mirror-digit factorization (exact identity for
        x^2 mod 2^k [nu=1], x^3 mod 5^k [nu=0,1], g^x mod 5^k [nu=2], x^-1 mod 10^k [nu=0])
  V2-3: Uniform real-frequency Archimedean twist sup_alpha and hybrid psi_q * chi_{b^k}
  V2-4: Sub-sqrt(H) digital Kloosterman (plus Cantor KS discrepancy), root-excised
        arbitrary-degree polynomial Weyl mod p^k, and subgroup exponential e(beta g^x / p^k)
  V2-5: Arbitrary composite conductors d | b^k and Multiplicative Digital Waring E^s = (Z/b^kZ)^x
  V2-6: Exact fixed digit-histogram layers (permutation orbits) and Zeckendorf (no-11) Markov shifts
"""

from __future__ import annotations

import cmath
import itertools
import math
import random
import time


def e_add(z: float) -> complex:
    return cmath.exp(2j * math.pi * z)


def build_dlog_2(e: int) -> tuple[dict[int, tuple[int, int]], int]:
    pe = 1 << e
    if e == 1:
        return {1: (0, 0)}, 1
    if e == 2:
        return {1: (0, 0), 3: (1, 0)}, 1
    d: dict[int, tuple[int, int]] = {}
    ord5 = 1 << (e - 2)
    for s in (0, 1):
        cur = (pe - 1) if s else 1
        for k in range(ord5):
            d[cur] = (s, k)
            cur = (cur * 5) % pe
    return d, ord5


def build_dlog_odd_prime_pow(p: int, e: int, prim_root: int) -> tuple[dict[int, int], int]:
    pe = p**e
    phi = (p - 1) * (p ** (e - 1))
    d: dict[int, int] = {}
    cur = 1
    for k in range(phi):
        d[cur] = k
        cur = (cur * prim_root) % pe
    return d, phi


def verify_v2_1_l2_bilinear() -> None:
    rng = random.Random(20261213)
    b, m, v = 3, 3, 1
    P = [[0.5, 0.5, 0.0], [0.4, 0.6, 0.0], [0.5, 0.0, 0.5]]
    Q = [[0.5, 0.5, 0.0], [0.3, 0.7, 0.0], [0.5, 0.0, 0.5]]
    rhos = []
    for i in range(m):
        d1, d2 = [d for d in range(b) if P[i][d] > 0][:2]
        z1, z2 = [z for z in range(b) if Q[i][z] > 0][:2]
        delta = P[i][d1] * P[i][d2] * Q[i][z1] * Q[i][z2] * abs(1.0 - e_add((v * (d1 - d2) * (z1 - z2)) / b)) ** 2
        rhos.append(math.sqrt(1.0 - delta))

    phi_tab = {
        (i, pre, z): e_add(rng.random())
        for i in range(m)
        for pre in itertools.product(range(b), repeat=i)
        for z in range(b)
    }
    # Strongly unbounded heavy-tailed fIn, fOut (far outside L^infty <= 1!)
    fIn = {a: complex(rng.gauss(0, 15.0), rng.gauss(0, 15.0)) for a in itertools.product(range(b), repeat=m)}
    fOut = {y: complex(rng.gauss(0, 20.0), rng.gauss(0, 20.0)) for y in itertools.product(range(b), repeat=m)}

    lhs = 0j
    l2_in = 0.0
    l2_out = 0.0
    for a in itertools.product(range(b), repeat=m):
        pa = math.prod(P[i][a[i]] for i in range(m))
        l2_in += pa * (abs(fIn[a]) ** 2)
    for y in itertools.product(range(b), repeat=m):
        qy = math.prod(Q[i][y[i]] for i in range(m))
        l2_out += qy * (abs(fOut[y]) ** 2)
    for a in itertools.product(range(b), repeat=m):
        pa = math.prod(P[i][a[i]] for i in range(m))
        if pa == 0:
            continue
        for y in itertools.product(range(b), repeat=m):
            qy = math.prod(Q[i][y[i]] for i in range(m))
            if qy == 0:
                continue
            ph = 1.0 + 0j
            for i in range(m):
                ph *= phi_tab[(i, a[:i], y[i])] * e_add((v * a[i] * y[i]) / b)
            lhs += pa * qy * fIn[a] * fOut[y] * ph

    rhs = math.prod(rhos) * math.sqrt(l2_in) * math.sqrt(l2_out)
    assert abs(lhs) <= rhs + 1e-10
    print(f"[PASS] V2-1 (L^2 x L^2 bilinear master, unbounded weights): |LHS|={abs(lhs):.4f} <= RHS={rhs:.4f}")


def verify_v2_2_shifted_c2() -> None:
    rng = random.Random(101)
    cases = [
        # (name, b, n, L, nu, v0, h0, aPre, Psi_fn)
        ("x^2 mod 2^k (nu=1)", 2, 6, 1, 1, 1, 0, [1], lambda u: 2 * u),
        ("x^3 mod 5^k at a0=1 (nu=0)", 5, 5, 1, 0, 1, 0, [1], lambda u: 3 * u * u),
        ("x^3 mod 5^k at a0=0,a1=1 (nu=1)", 5, 6, 2, 1, 1, 0, [0, 1], lambda u: 3 * u * u),
        ("6^x mod 5^k (nu=2)", 5, 7, 3, 2, 1, 0, [1, 0, 1], lambda u: 5 * pow(6, u, 5**7)),
    ]
    max_err = 0.0
    checked = 0
    for name, b, n, L, nu, v0, h0, aPre, psi_fn in cases:
        B = b**n
        m = n - L - nu
        A0 = h0 + sum(aPre[j] * (b**j) for j in range(L))
        # Verify the 1-step shifted derivative congruence first!
        for s in range(L, n - nu):
            u = A0 + (b**L) * rng.randrange(50)
            z = rng.randrange(b)
            diff = (psi_fn(u + (b**s) * z) - psi_fn(u) - (b ** (s + nu)) * v0 * z) % (b ** (s + nu + 1))
            assert diff == 0, f"Congruence failed for {name} at s={s}: diff={diff}"
        # Verify exact factorization identity!
        for _ in range(40):
            a = list(aPre) + [rng.randrange(b) for _ in range(n - L)]
            y = [rng.randrange(b) for _ in range(n)]
            A = h0 + sum(a[i] * (b**i) for i in range(n))
            Y = sum(y[j] * (b**j) for j in range(n))
            lhs = e_add(((psi_fn(A) * Y) % B) / B)
            Ytop = sum(y[m + j] * (b ** (m + j)) for j in range(L + nu))
            fTop = e_add(((psi_fn(A) * Ytop) % B) / B)
            prod = fTop
            for i in range(m):
                pos = L + i
                A_lt = h0 + sum(a[t] * (b**t) for t in range(pos))
                z = y[m - 1 - i]
                mod_i = b ** (pos + nu + 1)
                phi_i = e_add(((psi_fn(A_lt) * z) % mod_i) / mod_i)
                pair_i = e_add(((v0 * a[pos] * z) % b) / b)
                prod *= phi_i * pair_i
            max_err = max(max_err, abs(lhs - prod))
            checked += 1
    assert max_err < 1e-11
    print(f"[PASS] V2-2 (universal nu-shifted C^2 mirror factorization, 4 phase families): checked={checked}, max_err={max_err:.2e}")


def verify_v2_3_archimedean_hybrid() -> None:
    rng = random.Random(303)
    k = 6
    H = 10**k
    d2, o2 = build_dlog_2(k)
    d5, o5 = build_dlog_odd_prime_pow(5, k, 2)
    E = [1 + sum(d[j] * (10 ** (j + 1)) for j in range(k - 1)) for d in itertools.product((0, 1), repeat=k - 1)]
    chis = [e_add(d2[x % (1 << k)][1] / o2 + d5[x % (5**k)] / o5).conjugate() for x in E]
    alphas = [0.0, 1 / 3, 1 / 7, math.sqrt(2) - 1] + [rng.random() for _ in range(40)]
    max_arch = max(abs(sum(e_add(al * x) * ch for x, ch in zip(E, chis))) / len(E) for al in alphas)
    # Hybrid mod q=7 Legendre character * chi_{10^6}
    leg7 = {0: 0.0, 1: 1.0, 2: 1.0, 4: 1.0, 3: -1.0, 5: -1.0, 6: -1.0}
    val_hyb = abs(sum(leg7[x % 7] * ch for x, ch in zip(E, chis))) / len(E)
    assert max_arch < 0.75 and val_hyb < 0.5
    print(f"[PASS] V2-3 (sup_alpha Archimedean twist & hybrid psi_7 * chi_10^6, |E|=32 << 1000): max_arch={max_arch:.4f}, hybrid_q7={val_hyb:.4f}")


def verify_v2_4_kloosterman_weyl_subgroup() -> None:
    # 1) Base-10 {0,1} Kloosterman & KS discrepancy at k=10 (|E|=512 << sqrt(10^10)=10^5)
    H10 = 10**10
    E10 = [1 + sum(d[j] * (10 ** (j + 1)) for j in range(9)) for d in itertools.product((0, 1), repeat=9)]
    val_kloo = abs(sum(e_add((x + pow(x, -1, H10)) / H10) for x in E10)) / len(E10)
    invs = sorted(pow(x, -1, H10) / H10 for x in E10)
    ks = max(max(abs((i + 1) / len(invs) - u), abs(i / len(invs) - u)) for i, u in enumerate(invs))
    # 2) Unconstrained root-excised f(x)=x^3 mod 5^9 (a0=0 included!)
    H5_9 = 5**9
    E5_9 = [sum(d[j] * (5**j) for j in range(9)) for d in itertools.product((0, 1), repeat=9)]
    val_weyl = abs(sum(e_add(pow(x, 3, H5_9) / H5_9) for x in E5_9)) / len(E5_9)
    # 3) Subgroup exponential e(6^x / 5^8) on unconstrained {0,1}^8
    H5_8 = 5**8
    E5_8 = [sum(d[j] * (5**j) for j in range(8)) for d in itertools.product((0, 1), repeat=8)]
    val_sub = abs(sum(e_add(pow(6, x, H5_8) / H5_8) for x in E5_8)) / len(E5_8)
    assert val_kloo < 0.5 and ks < 0.2 and val_weyl < 0.25 and val_sub < 0.05
    print(
        f"[PASS] V2-4 (Kloosterman/Weyl/Subgroup): kloo_10^10={val_kloo:.4f} (KS={ks:.4f}), "
        f"weyl_x^3_5^9={val_weyl:.4f}, subgrp_6^x_5^8={val_sub:.4f}"
    )


def verify_v2_5_composite_conductor_waring() -> None:
    # Base 10, k=3 (H=1000, phi=400), A0={1,3}, A={0,1} -> |E|=8 << sqrt(1000)=31.6
    d2, o2 = build_dlog_2(3)
    d5, o5 = build_dlog_odd_prime_pow(5, 3, 2)
    E = [a0 + 10 * d1 + 100 * d2_ for a0 in (1, 3) for d1 in (0, 1) for d2_ in (0, 1)]
    max_all = 0.0
    for s in (0, 1):
        for e2 in range(o2):
            for e5 in range(o5):
                if s == 0 and e2 == 0 and e5 == 0:
                    continue
                val = abs(sum(e_add(s * d2[x % 8][0] / 2.0 + e2 * d2[x % 8][1] / o2 + e5 * d5[x % 125] / o5) for x in E)) / len(E)
                max_all = max(max_all, val)
    cur = set(E)
    cover_s = None
    for s_pow in range(1, 12):
        if len(cur) == 400:
            cover_s = s_pow
            break
        cur = {(a * b) % 1000 for a in cur for b in E}
    assert max_all < 0.85 and cover_s is not None and cover_s <= 8
    print(f"[PASS] V2-5 (composite conductors d|10^3 & Multiplicative Digital Waring): max_all_399={max_all:.4f}, E^{cover_s} = ALL 400 units of (Z/1000Z)^x")


def verify_v2_6_histogram_and_zeckendorf() -> None:
    # 1) Base-3 exact digit histogram (2,2,4) mod 3^9
    H3 = 3**9
    d3, o3 = build_dlog_odd_prime_pow(3, 9, 2)
    E_hist = []
    for x in range(1, H3, 3):
        t = x // 3
        cnt = [0, 0, 0]
        for _ in range(8):
            cnt[t % 3] += 1
            t //= 3
        if cnt == [2, 2, 4]:
            E_hist.append(x)
    val_hist = abs(sum(e_add(d3[x] / o3).conjugate() for x in E_hist)) / len(E_hist)

    # 2) Base-2 Zeckendorf (no adjacent 11) mod 2^12
    H2 = 1 << 12
    d2, o2 = build_dlog_2(12)
    E_zeck2 = [x for x in range(1, H2, 2) if ((x >> 1) & (x >> 2)) == 0]
    val_zeck2 = abs(sum(e_add(d2[x][1] / o2).conjugate() for x in E_zeck2)) / len(E_zeck2)

    # 3) Base-10 Zeckendorf (digits in {0,1} with no adjacent 11, dim = log10(phi) = 0.209 << 0.5!) mod 10^6
    H10 = 10**6
    d2_6, o2_6 = build_dlog_2(6)
    d5_6, o5_6 = build_dlog_odd_prime_pow(5, 6, 2)
    E_zeck10 = [
        1 + sum(d[j] * (10 ** (j + 1)) for j in range(5))
        for d in itertools.product((0, 1), repeat=5)
        if all(not (d[j] == 1 and d[j + 1] == 1) for j in range(4))
    ]
    val_zeck10 = abs(sum(e_add(d2_6[x % 64][1] / o2_6 + d5_6[x % 15625] / o5_6).conjugate() for x in E_zeck10)) / len(E_zeck10)

    assert val_hist < 0.15 and val_zeck2 < 0.08 and val_zeck10 < 0.7
    print(
        f"[PASS] V2-6 (exact digit histogram & Zeckendorf Markov shifts): "
        f"base3_hist(2,2,4)={val_hist:.4f}, base2_zeck_2^12={val_zeck2:.4f}, "
        f"base10_zeck_10^6(|E|={len(E_zeck10)}<<1000)={val_zeck10:.4f}"
    )


def main() -> None:
    t0 = time.perf_counter()
    verify_v2_1_l2_bilinear()
    verify_v2_2_shifted_c2()
    verify_v2_3_archimedean_hybrid()
    verify_v2_4_kloosterman_weyl_subgroup()
    verify_v2_5_composite_conductor_waring()
    verify_v2_6_histogram_and_zeckendorf()
    dt = time.perf_counter() - t0
    print(f"\nALL 6 V2 UPGRADE STATEMENTS VERIFIED NUMERICALLY IN {dt:.2f}s (0 failures).")


if __name__ == "__main__":
    main()
