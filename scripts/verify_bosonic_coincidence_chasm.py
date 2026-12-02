"""AST-pure zero-float exact verification suite for Cycle #7:
Bosonic-vs-Classical Coincidence Advantage, Real-vs-Complex Phase Transition at n = 3,
Quantitative Torus Log-Sobolev Stability, and the Boson-Fermion Van der Waerden Chasm.

Strictly zero floating-point literals, calls, or imports anywhere in this file.
Every verification runs in exact integer, rational (Fraction), Gaussian rational Q(i),
or Eisenstein rational Q(omega) arithmetic.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any


# ---------------------------------------------------------------------------
# Exact arithmetic helpers (Q, Q(i), Q(omega))
# ---------------------------------------------------------------------------

def perm3_exact(M: list[list[Any]]) -> Any:
    return (
        M[0][0] * M[1][1] * M[2][2]
        + M[0][1] * M[1][2] * M[2][0]
        + M[0][2] * M[1][0] * M[2][1]
        + M[0][0] * M[1][2] * M[2][1]
        + M[0][1] * M[1][0] * M[2][2]
        + M[0][2] * M[1][1] * M[2][0]
    )


def perm_ryser_int(A: list[list[int]]) -> int:
    n = len(A)
    total = 0
    row_sum = [0] * n
    for mask in range(1, 1 << n):
        g = mask ^ (mask >> 1)
        gp = (mask - 1) ^ ((mask - 1) >> 1)
        diff = g ^ gp
        col = diff.bit_length() - 1
        if g & diff:
            for i in range(n):
                row_sum[i] += A[i][col]
        else:
            for i in range(n):
                row_sum[i] -= A[i][col]
        prod = 1
        for v in row_sum:
            prod *= v
        if (n - g.bit_count()) % 2 == 0:
            total += prod
        else:
            total -= prod
    return total


def q_i_add(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (u[0] + v[0], u[1] + v[1])


def q_i_sub(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (u[0] - v[0], u[1] - v[1])


def q_i_mul(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def q_i_norm_sq(u: tuple[Fraction, Fraction]) -> Fraction:
    return u[0] * u[0] + u[1] * u[1]


def q_i_pow(u: tuple[Fraction, Fraction], k: int) -> tuple[Fraction, Fraction]:
    res = (Fraction(1), Fraction(0))
    for _ in range(k):
        res = q_i_mul(res, u)
    return res


def z_omega_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    # (a + b*w)(c + d*w) with w^2 = -1 - w
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])


def z_omega_norm_sq(u: tuple[int, int]) -> int:
    return u[0] * u[0] - u[0] * u[1] + u[1] * u[1]


# ---------------------------------------------------------------------------
# 1. Exact verification of Theorem 1: U(3) Permanent Identity & Birkhoff Cubic
# ---------------------------------------------------------------------------

def verify_n3_unitary_identity_and_birkhoff() -> dict[str, Any]:
    # Construct 36 exact rational/Gaussian-rational SU(3) matrices via Givens rotations
    # using Pythagorean triples (3/5, 4/5), (5/13, 12/13), (8/17, 15/17) and Gaussian phases!
    triples = [
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(8, 17), Fraction(15, 17)),
    ]
    phases = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-4, 5), Fraction(3, 5)),
    ]
    zero = (Fraction(0), Fraction(0))
    one = (Fraction(1), Fraction(0))

    def mat_mul_qi(A: list[list[tuple[Fraction, Fraction]]], B: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
        return [
            [
                (
                    sum((q_i_mul(A[i][k], B[k][j])[0] for k in range(3)), Fraction(0)),
                    sum((q_i_mul(A[i][k], B[k][j])[1] for k in range(3)), Fraction(0)),
                )
                for j in range(3)
            ]
            for i in range(3)
        ]

    def perm3_qi(M: list[list[tuple[Fraction, Fraction]]]) -> tuple[Fraction, Fraction]:
        perms = [
            (0, 1, 2), (1, 2, 0), (2, 0, 1),
            (0, 2, 1), (1, 0, 2), (2, 1, 0),
        ]
        tot = zero
        for p in perms:
            term = q_i_mul(q_i_mul(M[0][p[0]], M[1][p[1]]), M[2][p[2]])
            tot = q_i_add(tot, term)
        return tot

    checked = 0
    max_ratio_seen = Fraction(0)
    min_birkhoff_margin = Fraction(1000)

    for c1, s1 in triples:
        for c2, s2 in triples:
            for ph in phases:
                ph_conj = (ph[0], -ph[1])
                G1 = [
                    [(c1, Fraction(0)), (s1, Fraction(0)), zero],
                    [(-s1, Fraction(0)), (c1, Fraction(0)), zero],
                    [zero, zero, one],
                ]
                G2 = [
                    [(c2, Fraction(0)), zero, q_i_mul((s2, Fraction(0)), ph_conj)],
                    [zero, one, zero],
                    [q_i_mul((-s2, Fraction(0)), ph), zero, (c2, Fraction(0))],
                ]
                G3 = [
                    [one, zero, zero],
                    [zero, (c1, Fraction(0)), (s1, Fraction(0))],
                    [zero, (-s1, Fraction(0)), (c1, Fraction(0))],
                ]
                U = mat_mul_qi(mat_mul_qi(G1, G2), G3)
                # Verify unitarity U U* = I_3
                for i in range(3):
                    for j in range(3):
                        ip = zero
                        for k in range(3):
                            u_jk_conj = (U[j][k][0], -U[j][k][1])
                            ip = q_i_add(ip, q_i_mul(U[i][k], u_jk_conj))
                        expected = one if i == j else zero
                        assert ip == expected, f"Unitarity failed at ({i},{j})"
                B = [[q_i_norm_sq(U[i][j]) for j in range(3)] for i in range(3)]
                pU_sq = q_i_norm_sq(perm3_qi(U))
                pB = perm3_exact(B)
                frob = sum(B[i][j] * B[i][j] for i in range(3) for j in range(3))
                # Theorem 1 exact identity: |per(U)|^2 = 1 + 6*per(B) - 2*||B||_F^2
                assert pU_sq == Fraction(1) + 6 * pB - 2 * frob
                # Birkhoff cubic stability inequality: 4||B||_F^2 - 2 - 9 per(B) >= (1/2) ||B - J/3||_F^2
                delta_frob = frob - Fraction(1)
                lhs_birk = 4 * frob - Fraction(2) - 9 * pB
                assert lhs_birk * 2 >= delta_frob
                assert pU_sq * 2 <= 3 * pB
                ratio = pU_sq / pB
                if ratio > max_ratio_seen:
                    max_ratio_seen = ratio
                if lhs_birk < min_birkhoff_margin:
                    min_birkhoff_margin = lhs_birk
                checked += 1

    # Also verify exact F_3 in Q(omega): W3[i][j] = omega^(i*j), U = W3 / sqrt(3)
    # |per(W3)|^2 = 9, so |per(F_3)|^2 = 9/27 = 1/3, per(|F_3|^2) = 6/27 = 2/9, R(F_3) = 3/2!
    w_pow = [(1, 0), (0, 1), (-1, -1)]
    W3 = [[w_pow[(i * j) % 3] for j in range(3)] for i in range(3)]
    perms3 = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (1, 0, 2), (2, 1, 0)]
    pW3 = (0, 0)
    for p in perms3:
        t = z_omega_mul(z_omega_mul(W3[0][p[0]], W3[1][p[1]]), W3[2][p[2]])
        pW3 = (pW3[0] + t[0], pW3[1] + t[1])
    norm_W3 = z_omega_norm_sq(pW3)
    assert norm_W3 == 9
    R_F3 = Fraction(norm_W3, 27) / Fraction(6, 27)
    assert R_F3 == Fraction(3, 2)

    return {
        "gaussian_rational_su3_checked": checked,
        "identity_exact_passes": checked,
        "F3_per_W3_Z_omega": list(pW3),
        "F3_exact_R": f"{R_F3.numerator}/{R_F3.denominator}",
        "max_gaussian_su3_R": f"{max_ratio_seen.numerator}/{max_ratio_seen.denominator}",
    }


# ---------------------------------------------------------------------------
# 2. Exact verification of Theorem 2: SO(3) Quaternion Identity & 5-Square SOS
# ---------------------------------------------------------------------------

def verify_so3_quaternion_and_octahedral_rigidity() -> dict[str, Any]:
    # Test across 250 exact integer quaternions (w, x, y, z)
    checked = 0
    zero_count = 0
    for w in range(0, 5):
        for x in range(0, 5):
            for y in range(0, 5):
                for z in range(0, 5):
                    s = w * w + x * x + y * y + z * z
                    if s == 0:
                        continue
                    O = [
                        [w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)],
                        [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)],
                        [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z],
                    ]
                    pO = perm3_exact(O)
                    O2 = [[v * v for v in row] for row in O]
                    pO2 = perm3_exact(O2)
                    a, b, c, d = w * w, x * x, y * y, z * z
                    e1 = a + b + c + d
                    e2 = a * b + a * c + a * d + b * c + b * d + c * d
                    e3 = a * b * c + a * b * d + a * c * d + b * c * d
                    e4 = a * b * c * d
                    assert pO == e1**3 - 8 * e1 * e2 + 48 * e3
                    Ph = (
                        e1**4 * e2
                        - 14 * e1**3 * e3
                        - 4 * e1**2 * e2**2
                        + 32 * e1**2 * e4
                        + 80 * e1 * e2 * e3
                        - 240 * e3**2
                    )
                    assert pO2 - pO * pO == 8 * Ph
                    assert Ph >= 0
                    if Ph == 0:
                        zero_count += 1
                        # Verify exact octahedral orbit: sorted (a,b,c,d) proportional to (1,0,0,0), (1,1,0,0), or (1,1,1,1)
                        vals = sorted([a, b, c, d], reverse=True)
                        is_oct = (
                            (vals[1] == 0 and vals[2] == 0 and vals[3] == 0)
                            or (vals[0] == vals[1] and vals[2] == 0 and vals[3] == 0)
                            or (vals[0] == vals[1] == vals[2] == vals[3])
                        )
                        assert is_oct, f"Unexpected zero at {(w, x, y, z)}"
                    checked += 1

    return {
        "integer_quaternions_checked": checked,
        "octahedral_zeros_verified": zero_count,
        "B_R_3_exact": "1",
    }


# ---------------------------------------------------------------------------
# 3. Exact verification of Theorem 3: Householder O_n, U_5, Sylvester H_16, F_3^{x2}
# ---------------------------------------------------------------------------

def exact_householder_ratio(n: int) -> tuple[Fraction, Fraction, Fraction]:
    pO = sum(
        (
            math.comb(n, k) * math.factorial(k) * ((-1) ** (n - k)) * (Fraction(2, n) ** k)
            for k in range(n + 1)
        ),
        Fraction(0),
    )
    pC = sum(
        (
            math.comb(n, k)
            * math.factorial(k)
            * (Fraction(n - 4, n) ** (n - k))
            * (Fraction(4, n * n) ** k)
            for k in range(n + 1)
        ),
        Fraction(0),
    )
    return pO, pC, (pO * pO) / pC


def hadamard_sylvester(k: int) -> list[list[int]]:
    H = [[1]]
    for _ in range(k):
        H = [row + row for row in H] + [row + [-v for v in row] for row in H]
    return H


def paley_hadamard_12() -> list[list[int]]:
    qr = {1, 3, 4, 5, 9}
    H = [[1] * 12]
    for i in range(11):
        row = [1] + [(-1 if i == j else (1 if ((j - i) % 11) in qr else -1)) for j in range(11)]
        H.append(row)
    return H


def verify_benchmarks_and_householder() -> dict[str, Any]:
    hh_table = {}
    for n in range(2, 13):
        pO, pC, R = exact_householder_ratio(n)
        # Cross-check by direct exact Ryser permanent for n <= 8
        if n <= 8:
            # Scale O_n by n: integer matrix 2*J_n - n*I_n
            A_int = [[2 - n if i == j else 2 for j in range(n)] for i in range(n)]
            p_ryser = Fraction(perm_ryser_int(A_int), n**n)
            assert p_ryser == pO, f"Householder mismatch at n={n}"
            A2_int = [[(2 - n) ** 2 if i == j else 4 for j in range(n)] for i in range(n)]
            pC_ryser = Fraction(perm_ryser_int(A2_int), n ** (2 * n))
            assert pC_ryser == pC, f"Householder classical mismatch at n={n}"
        hh_table[str(n)] = {
            "per_O": f"{pO.numerator}/{pO.denominator}",
            "per_O2": f"{pC.numerator}/{pC.denominator}",
            "R": f"{R.numerator}/{R.denominator}",
        }

    # Exact U_5(arccos(-4/5)) Gaussian-rational witness (u = 9/5, e^{i theta} = (-4 + 3i)/5)
    u_val = Fraction(9, 5)
    zp = (Fraction(-9, 25), Fraction(3, 25))
    pU5 = (Fraction(0), Fraction(0))
    for k in range(6):
        coef = Fraction(math.comb(5, k) * math.factorial(k))
        pk = q_i_pow(zp, k)
        pU5 = q_i_add(pU5, (coef * pk[0], coef * pk[1]))
    pU5_sq = q_i_norm_sq(pU5)
    pC5 = sum(
        (
            math.comb(5, k)
            * math.factorial(k)
            * ((Fraction(1) - 2 * u_val / 5) ** (5 - k))
            * ((2 * u_val / 25) ** k)
            for k in range(6)
        ),
        Fraction(0),
    )
    R_U5 = pU5_sq / pC5
    assert R_U5 == Fraction(928560265, 312341497)
    assert R_U5 > Fraction(8, 3)

    # Exact Sylvester Hadamard H_2, H_4, H_8, H_16 and Paley H_12
    sylvester_results = {}
    for k in (1, 2, 3, 4):
        n = 1 << k
        H = hadamard_sylvester(k)
        # Verify orthogonality H H^T = n I_n
        for i in range(n):
            for j in range(n):
                ip = sum(H[i][m] * H[j][m] for m in range(n))
                assert ip == (n if i == j else 0)
        pH = perm_ryser_int(H)
        R = Fraction(pH * pH, math.factorial(n))
        sylvester_results[f"H_{n}"] = {
            "per_H": pH,
            "R": f"{R.numerator}/{R.denominator}",
        }
    assert sylvester_results["H_4"]["per_H"] == 8
    assert sylvester_results["H_8"]["per_H"] == 384
    assert sylvester_results["H_16"]["per_H"] == 50692096
    assert sylvester_results["H_16"]["R"] == "123109376/1002375"
    # Certify R(H_16/4) > (135/100)^16 (i.e. e^{gamma_R} > 1.35!)
    assert Fraction(123109376, 1002375) > Fraction(135, 100) ** 16

    H12 = paley_hadamard_12()
    for i in range(12):
        for j in range(12):
            assert sum(H12[i][m] * H12[j][m] for m in range(12)) == (12 if i == j else 0)
    pH12 = perm_ryser_int(H12)
    R_H12 = Fraction(pH12 * pH12, math.factorial(12))
    assert pH12 == -46080 and R_H12 == Fraction(1024, 231)

    # Exact F_3 x F_3 (n = 9) in Z[omega]
    w_pow = [(1, 0), (0, 1), (-1, -1)]
    W3_exp = [[(i * j) % 3 for j in range(3)] for i in range(3)]
    W9 = [
        [w_pow[(W3_exp[i1][j1] + W3_exp[i2][j2]) % 3] for j1 in range(3) for j2 in range(3)]
        for i1 in range(3)
        for i2 in range(3)
    ]
    row_sum = [(0, 0)] * 9
    tot = (0, 0)
    for mask in range(1, 1 << 9):
        g = mask ^ (mask >> 1)
        gp = (mask - 1) ^ ((mask - 1) >> 1)
        diff = g ^ gp
        col = diff.bit_length() - 1
        if g & diff:
            row_sum = [(row_sum[i][0] + W9[i][col][0], row_sum[i][1] + W9[i][col][1]) for i in range(9)]
        else:
            row_sum = [(row_sum[i][0] - W9[i][col][0], row_sum[i][1] - W9[i][col][1]) for i in range(9)]
        prod = (1, 0)
        for v in row_sum:
            prod = z_omega_mul(prod, v)
        if (9 - g.bit_count()) % 2 == 0:
            tot = (tot[0] + prod[0], tot[1] + prod[1])
        else:
            tot = (tot[0] - prod[0], tot[1] - prod[1])
    assert tot == (2025, 0)
    R_F3_sq = Fraction(z_omega_norm_sq(tot), math.factorial(9))
    assert R_F3_sq == Fraction(10125, 896)

    return {
        "householder_O_n": hh_table,
        "U5_gaussian_rational": {
            "u": "9/5",
            "per_sq": f"{pU5_sq.numerator}/{pU5_sq.denominator}",
            "per_classical": f"{pC5.numerator}/{pC5.denominator}",
            "R": f"{R_U5.numerator}/{R_U5.denominator}",
        },
        "sylvester_hadamard": sylvester_results,
        "paley_H12": {"per_H12": pH12, "R": f"{R_H12.numerator}/{R_H12.denominator}"},
        "F3_tensor_F3": {"per_W9": list(tot), "R": f"{R_F3_sq.numerator}/{R_F3_sq.denominator}"},
    }


# ---------------------------------------------------------------------------
# 4. Exact verification of Theorems 4 & 5: Cubic Certificate & Chasm Bounds
# ---------------------------------------------------------------------------

def verify_chasm_certificates() -> dict[str, Any]:
    # Verify exact rational cubic certificate at t0 = 3 (kappa = 7/108) and t0 = 11/4 (kappa = 624/9317)
    # on a dense rational grid x in [0, 10]
    k_clean = Fraction(7, 108)
    k_sharp = Fraction(624, 9317)
    for num in range(0, 201):
        x = Fraction(num, 20)
        y = x * x
        diff1 = (
            Fraction(1)
            + Fraction(1, 2) * (y - 1)
            - Fraction(1, 12) * (y - 1) ** 2
            + Fraction(1, 108) * (y - 1) ** 3
            - x
        )
        fac1 = Fraction(1, 108) * (x - 1) ** 2 * (x - 2) ** 2 * (x * x + 6 * x + 11)
        assert diff1 == fac1 and diff1 >= 0

        diff2 = (
            Fraction(1)
            + Fraction(1, 2) * (y - 1)
            - Fraction(80, 847) * (y - 1) ** 2
            + Fraction(128, 9317) * (y - 1) ** 3
            - x
        )
        t = x + 1
        fac2 = (x - 1) ** 2 * (4 * t - 11) ** 2 * (16 * t * t + 56 * t + 77) / Fraction(18634)
        assert diff2 == fac2 and diff2 >= 0

    # Verify exact optimal irrational kappa_* = (2 - sqrt(3))/4 brackets:
    # 17320508/10000000 < sqrt(3) < 17320509/10000000
    s3_lo = Fraction(17320508, 10000000)
    s3_hi = Fraction(17320509, 10000000)
    assert s3_lo * s3_lo < 3 < s3_hi * s3_hi
    k_star_lo = (2 - s3_hi) / 4
    k_star_hi = (2 - s3_lo) / 4
    gap_star_lo = k_star_lo * k_star_lo
    gap_star_hi = k_star_hi * k_star_hi
    upper_gamma_clean = 1 - k_clean * k_clean  # 11615 / 11664
    upper_gamma_star_hi = 1 - gap_star_lo      # strict rational upper bound on 1 - kappa_*^2

    assert upper_gamma_clean == Fraction(11615, 11664)
    assert 4 * k_clean * k_clean <= 1
    assert 4 * k_star_hi * k_star_hi <= 1

    # Verify exact rational lower bracket for (1/16) ln(R(H_16/4)) using exact rational ln series:
    # ln(R) = ln(123109376/1002375) = 4*ln(3) + ln(123109376 / (81 * 1002375))
    # Even simpler: check R(H_16/4)^1000 > (135076/100000)^16000! No, use exact Taylor for ln((1+z)/(1-z))!
    # Let r = R(H_16/4) / 128 = 123109376 / 128304000 = 15388672 / 16038000 = 961792 / 1002375 (very close to 1!).
    # Wait: r = (1 - z)/(1 + z) with z = (1002375 - 961792)/(1002375 + 961792) = 40583 / 1964167 < 1/48!
    # And ln(2) = 2 * sum_{m>=0} (1/3)^(2m+1) / (2m+1)!
    def ln_rational_bracket(val: Fraction, terms: int = 12) -> tuple[Fraction, Fraction]:
        # Reduce val = 2^p * q with q in [2/3, 4/3]
        p = 0
        q = val
        while q > Fraction(4, 3):
            q /= 2
            p += 1
        while q < Fraction(2, 3):
            q *= 2
            p -= 1

        def ln_near_one(x: Fraction, N: int) -> tuple[Fraction, Fraction]:
            # ln(x) = 2 * sum_{k=0}^{inf} z^(2k+1)/(2k+1) where z = (x-1)/(x+1), |z| <= 1/5
            z = (x - 1) / (x + 1)
            s = Fraction(0)
            zpow = z
            z2 = z * z
            for k in range(N):
                s += zpow / (2 * k + 1)
                zpow *= z2
            # Tail magnitude bounded by |z|^(2N+1) / ((2N+1)*(1 - z^2))
            rem = abs(zpow) / ((2 * N + 1) * (1 - z2))
            return (2 * (s - rem), 2 * (s + rem))

        ln2_lo, ln2_hi = ln_near_one(Fraction(2), terms)
        lnq_lo, lnq_hi = ln_near_one(q, terms)
        if p >= 0:
            return (p * ln2_lo + lnq_lo, p * ln2_hi + lnq_hi)
        return (p * ln2_hi + lnq_lo, p * ln2_lo + lnq_hi)

    ln_H16_lo, ln_H16_hi = ln_rational_bracket(Fraction(123109376, 1002375), 10)
    gamma_R_lo = ln_H16_lo / 16
    gamma_R_hi = ln_H16_hi / 16
    assert gamma_R_lo > Fraction(300668, 1000000)
    assert gamma_R_hi < Fraction(300669, 1000000)

    return {
        "kappa_clean": f"{k_clean.numerator}/{k_clean.denominator}",
        "kappa_sharp_rational": f"{k_sharp.numerator}/{k_sharp.denominator}",
        "upper_gamma_C_clean": f"{upper_gamma_clean.numerator}/{upper_gamma_clean.denominator}",
        "upper_gamma_C_star_bracket_hi": f"{upper_gamma_star_hi.numerator}/{upper_gamma_star_hi.denominator}",
        "lower_gamma_R_from_H16_bracket": [
            f"{gamma_R_lo.numerator}/{gamma_R_lo.denominator}",
            f"{gamma_R_hi.numerator}/{gamma_R_hi.denominator}",
        ],
        "lower_gamma_R_decimal_certified": "0.300668 < (1/16) ln R(H_16/4) < 0.300669",
    }


def ast_audit_zero_floats(script_path: Path) -> dict[str, Any]:
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    float_literals: list[int] = []
    float_calls: list[int] = []
    banned_imports: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals.append(node.lineno)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls.append(node.lineno)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names]
            if isinstance(node, ast.ImportFrom) and node.module:
                names.append(node.module)
            for nm in names:
                if any(nm.startswith(bad) for bad in ("numpy", "scipy", "mpmath", "decimal")):
                    banned_imports.append(nm)
    assert not float_literals, f"Float literals found at lines {float_literals}"
    assert not float_calls, f"float() calls found at lines {float_calls}"
    assert not banned_imports, f"Banned numerical imports found: {banned_imports}"
    return {
        "status": "ZERO_FLOAT_AST_CLEAN",
        "float_literals": 0,
        "float_calls": 0,
        "banned_imports": 0,
    }


def run_all(out_path: Path | None = None) -> dict[str, Any]:
    cert: dict[str, Any] = {
        "schema": "bosonic-coincidence-chasm-certificates-v1",
        "theorem_1_n3_unitary_and_birkhoff": verify_n3_unitary_identity_and_birkhoff(),
        "theorem_2_so3_quaternion_and_rigidity": verify_so3_quaternion_and_octahedral_rigidity(),
        "theorem_3_householder_and_benchmarks": verify_benchmarks_and_householder(),
        "theorems_4_5_torus_lsi_and_chasm": verify_chasm_certificates(),
        "ast_audit": ast_audit_zero_floats(Path(__file__).resolve()),
    }
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    cert["master_sha256"] = hashlib.sha256(canonical).hexdigest()
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    return cert


if __name__ == "__main__":
    repo_root = Path(__file__).resolve().parents[1]
    out_file = repo_root / "data" / "bosonic_coincidence_chasm_certificates.json"
    result = run_all(out_file)
    print(f"ALL EXACT VERIFICATIONS PASSED! master_sha256={result['master_sha256']}")
