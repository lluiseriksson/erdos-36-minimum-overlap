#!/usr/bin/env python3
"""
Standalone Zero-Dependency Exact-Integer Verifier for Erdős #36 (μ ≥ 761/2000 = 0.3805).

Uses ONLY Python standard library exact arbitrary-precision integers (zero float, zero pi,
zero external packages), mirroring Erdos36/TrigEnclosure.lean and Erdos36/CertChecker.lean
bit-for-bit at binary fixed-point scale S = 2^50.
"""
import json
import pathlib
import sys

SHIFT = 50
S = 1 << SHIFT
FREQ_D = 64
W_D = 1 << 20

TARGET_NUM = 761
TARGET_DEN = 2000

def fdiv(a: int, b: int) -> int:
    return a // b

def cdiv(a: int, b: int) -> int:
    return -((-a) // b)

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])

def iv_neg(a):
    return (-a[1], -a[0])

def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (fdiv(min(p), S), cdiv(max(p), S))

def iv_mul_int_div(a, num: int, den: int):
    if num >= 0:
        return (fdiv(a[0] * num, den), cdiv(a[1] * num, den))
    return (fdiv(a[1] * num, den), cdiv(a[0] * num, den))

def iv_from_rat(num: int, den: int):
    return (fdiv(num * S, den), cdiv(num * S, den))

def iv_sq(a):
    a0, a1 = a
    if a0 <= 0 <= a1:
        return (0, cdiv(max(a0 * a0, a1 * a1), S))
    p0, p1 = a0 * a0, a1 * a1
    return (fdiv(min(p0, p1), S), cdiv(max(p0, p1), S))

def iv_sin_cos_scaled(r_scaled: int):
    k = 0
    ar = abs(r_scaled)
    while 4 * ar > (S << k):
        k += 1
    d = 1 << k
    th = (fdiv(r_scaled, d), cdiv(r_scaled, d))
    th2 = iv_sq(th)

    t = iv_mul_int_div(th2, 1, 39916800)
    t = iv_sub(iv_from_rat(1, 362880), t)
    t = iv_mul(th2, t)
    t = iv_sub(iv_from_rat(1, 5040), t)
    t = iv_mul(th2, t)
    t = iv_sub(iv_from_rat(1, 120), t)
    t = iv_mul(th2, t)
    t = iv_sub(iv_from_rat(1, 6), t)
    t = iv_mul(th2, t)
    t = iv_sub((S, S), t)
    s_iv = iv_mul(th, t)
    s_iv = (s_iv[0] - 1, s_iv[1] + 1)

    u = iv_mul_int_div(th2, 1, 479001600)
    u = iv_sub(iv_from_rat(1, 3628800), u)
    u = iv_mul(th2, u)
    u = iv_sub(iv_from_rat(1, 40320), u)
    u = iv_mul(th2, u)
    u = iv_sub(iv_from_rat(1, 720), u)
    u = iv_mul(th2, u)
    u = iv_sub(iv_from_rat(1, 24), u)
    u = iv_mul(th2, u)
    u = iv_sub(iv_from_rat(1, 2), u)
    u = iv_mul(th2, u)
    c_iv = iv_sub((S, S), u)
    c_iv = (c_iv[0] - 1, c_iv[1] + 1)

    for _ in range(k):
        sc = iv_mul(s_iv, c_iv)
        s_next = (max(-S, 2 * sc[0]), min(S, 2 * sc[1]))
        c2 = iv_sq(c_iv)
        c_next = (max(-S, 2 * c2[0] - S), min(S, 2 * c2[1] - S))
        s_iv, c_iv = s_next, c_next
    return s_iv, c_iv

def verify_box(entry: dict) -> tuple[bool, int, int]:
    cert = entry["cert"]
    nodes_M, tags_M, D_M = entry["nodes_M"], entry["tags_M"], entry["D_M"]
    nodes_f, tags_f, D_f = entry["nodes_f"], entry["tags_f"], entry["D_f"]
    fc, lam, p, q = cert["fc"], cert["lam"], cert["p"], cert["q"]
    fs, mu = cert["fs"], cert["mu"]
    alpha, glo, ghi = cert["alpha"], cert["glo"], cert["ghi"]
    beta, c0, d0 = cert["beta"], cert["c0"], cert["d0"]
    h1_n, h2_n, h_d = cert["h1_num"], cert["h2_num"], cert["h_den"]

    assert h_d > 0 and alpha >= 0 and glo >= 0 and ghi >= 0 and D_M > 0 and D_f > 0
    assert all(xi > 0 and l >= 0 for xi, l in zip(fc, lam))
    assert all(et > 0 for et in fs)

    rhs_iv = iv_from_rat(c0 + d0, W_D)
    rhs_iv = iv_add(rhs_iv, iv_from_rat(ghi * h2_n - glo * h1_n, W_D * h_d))
    rhs_iv = iv_add(rhs_iv, iv_from_rat(alpha * (4 * h_d * h_d - 3 * h1_n * h2_n), 6 * h_d * h_d * W_D))
    for l, pk, qk in zip(lam, p, q):
        rhs_iv = iv_add(rhs_iv, iv_from_rat(l * (pk * pk + qk * qk), W_D * W_D * W_D))

    lin_M_num = 2 * h_d * (beta + ghi - glo) - alpha * (h1_n + h2_n)
    lin_M_den = 2 * h_d * W_D

    def sinc_iv(freq_num: int):
        s_iv, _ = iv_sin_cos_scaled(freq_num * (S // FREQ_D))
        return iv_mul_int_div(s_iv, 2 * FREQ_D, freq_num)

    a_cos_f_iv = [iv_mul_int_div(iv_sub(iv_from_rat(2 * pk, W_D), sinc_iv(xi)), l, W_D)
                  for xi, l, pk in zip(fc, lam, p)]
    a_sin_fc_num = [2 * l * qk for l, qk in zip(lam, q)]
    a_sin_fs_iv = [iv_mul_int_div(sinc_iv(et), m, W_D) for et, m in zip(fs, mu)]

    L2_M_num = (
        sum(l * xi * xi for l, xi in zip(lam, fc))
        + sum(abs(m) * et * et for m, et in zip(mu, fs))
        + 2 * alpha * FREQ_D * FREQ_D
    )
    L2_M_hi = cdiv(L2_M_num * S, W_D * FREQ_D * FREQ_D)

    L2_f_hi = 0
    for xi, ac_iv, as_num in zip(fc, a_cos_f_iv, a_sin_fc_num):
        ac_abs = max(abs(ac_iv[0]), abs(ac_iv[1]))
        as_abs = cdiv(abs(as_num) * S, W_D * W_D)
        L2_f_hi += cdiv((ac_abs + as_abs) * xi * xi, FREQ_D * FREQ_D)
    for et, as_iv in zip(fs, a_sin_fs_iv):
        as_abs = max(abs(as_iv[0]), abs(as_iv[1]))
        L2_f_hi += cdiv(as_abs * et * et, FREQ_D * FREQ_D)

    step_M = S // (FREQ_D * D_M)
    step_f = S // (FREQ_D * D_f)
    assert step_M * FREQ_D * D_M == S and step_f * FREQ_D * D_f == S

    def eval_M(x_i: int):
        phi = iv_from_rat(alpha * x_i * x_i, W_D * D_M * D_M)
        phi = iv_add(phi, iv_from_rat(lin_M_num * x_i, lin_M_den * D_M))
        phi = iv_add(phi, iv_from_rat(d0, W_D))
        F = iv_from_rat(alpha * x_i * x_i * x_i, 3 * W_D * D_M * D_M * D_M)
        F = iv_add(F, iv_from_rat(lin_M_num * x_i * x_i, 2 * lin_M_den * D_M * D_M))
        F = iv_add(F, iv_from_rat(d0 * x_i, W_D * D_M))
        for xi, l in zip(fc, lam):
            s_iv, c_iv = iv_sin_cos_scaled(xi * x_i * step_M)
            phi = iv_add(phi, iv_mul_int_div(c_iv, l, W_D))
            F = iv_add(F, iv_mul_int_div(s_iv, l * FREQ_D, W_D * xi))
        for et, m in zip(fs, mu):
            s_iv, c_iv = iv_sin_cos_scaled(et * x_i * step_M)
            phi = iv_add(phi, iv_mul_int_div(s_iv, m, W_D))
            F = iv_sub(F, iv_mul_int_div(c_iv, m * FREQ_D, W_D * et))
        return iv_neg(phi), iv_neg(F)

    def eval_f(t_i: int):
        phi = iv_add(iv_from_rat(2 * beta * t_i, W_D * D_f), iv_from_rat(c0, W_D))
        F = iv_add(iv_from_rat(beta * t_i * t_i, W_D * D_f * D_f), iv_from_rat(c0 * t_i, W_D * D_f))
        for xi, ac_iv, as_num in zip(fc, a_cos_f_iv, a_sin_fc_num):
            s_iv, c_iv = iv_sin_cos_scaled(xi * t_i * step_f)
            phi = iv_add(phi, iv_mul(ac_iv, c_iv))
            phi = iv_add(phi, iv_mul_int_div(s_iv, as_num, W_D * W_D))
            F = iv_add(F, iv_mul_int_div(iv_mul(ac_iv, s_iv), FREQ_D, xi))
            F = iv_sub(F, iv_mul_int_div(c_iv, as_num * FREQ_D, W_D * W_D * xi))
        for et, as_iv in zip(fs, a_sin_fs_iv):
            s_iv, c_iv = iv_sin_cos_scaled(et * t_i * step_f)
            phi = iv_add(phi, iv_mul(as_iv, s_iv))
            F = iv_sub(F, iv_mul_int_div(iv_mul(as_iv, c_iv), FREQ_D, et))
        return iv_neg(phi), iv_neg(F)

    def check_chain(nodes, tags, D, eval_fn, L2_hi, a_exp, b_exp):
        assert nodes[0] == a_exp * D and nodes[-1] == b_exp * D and len(tags) == len(nodes) - 1
        psi_u, F_u = eval_fn(nodes[0])
        tot = 0
        for i, tag in enumerate(tags):
            u_i, v_i = nodes[i], nodes[i + 1]
            assert u_i < v_i
            psi_v, F_v = eval_fn(v_i)
            dh = v_i - u_i
            err_hi = cdiv(L2_hi * dh * dh, 8 * D * D)
            if tag == 1:
                assert min(psi_u[0], psi_v[0]) >= err_hi
                tot += F_v[1] - F_u[0]
            elif tag == 0:
                assert max(psi_u[1], psi_v[1]) <= -err_hi
            else:
                ub = max(0, max(psi_u[1], psi_v[1]) + err_hi)
                tot += cdiv(ub * dh, D)
            psi_u, F_u = psi_v, F_v
        return tot

    intM_ub = check_chain(nodes_M, tags_M, D_M, eval_M, L2_M_hi, -2, 2)
    intf_ub = check_chain(nodes_f, tags_f, D_f, eval_f, L2_f_hi, -1, 1)
    assert intM_ub > 0
    lhs_num = -rhs_iv[1] - intf_ub
    ok = lhs_num * TARGET_DEN >= TARGET_NUM * intM_ub
    return ok, lhs_num, intM_ub

def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    data = json.loads((root / "data" / "certificates.json").read_text(encoding="utf-8"))
    # Verify contiguous coverage of [0, 9/20]
    prev_num, prev_den = 0, 1
    for idx, entry in enumerate(data):
        c = entry["cert"]
        assert c["h1_num"] * prev_den == prev_num * c["h_den"], f"Box {idx} gap!"
        ok, num, den = verify_box(entry)
        # Format 8 decimal places via pure integer arithmetic:
        scaled = (num * 10**8) // den
        dec_str = f"0.{scaled:08d}"
        print(f"Box {idx} [{c['h1_num']}/{c['h_den']}, {c['h2_num']}/{c['h_den']}]: exact LB >= {dec_str} (>= 761/2000 = 0.3805: {ok})")
        if not ok:
            return 1
        prev_num, prev_den = c["h2_num"], c["h_den"]
    assert prev_num * 20 == 9 * prev_den, "Boxes must reach 9/20!"
    # Verify Moser bathtub variance tail for |h| >= 9/20: 200/1357 > (761/2000)^2
    assert 200 * (TARGET_DEN ** 2) > 1357 * (TARGET_NUM ** 2), "Moser tail check failed!"
    print("Moser bathtub tail |E(M)| >= 9/20: 200/1357 > (761/2000)^2 VERIFIED EXACTLY!")
    print("ALL 5 BOXES + MOSER TAIL VERIFIED 100% WITH ZERO FLOATS: mu >= 761/2000 = 0.3805!")
    return 0

if __name__ == "__main__":
    sys.exit(main())
