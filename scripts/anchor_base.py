# -*- coding: utf-8 -*-
"""
Numerical anchor base: independent recomputation (mpmath).
Recomputes independently (from documented formulas only):
  (1) E3 identity core:  diag_P(s0) = D_N(0.2) + K_N(s0, conj s0) + T_N,
      s0 = 0.6+5i (sigma0=0.1, t0=5), N in {210,2310,30030,510510}.
  (2) Cprime scale factor S_N(T): selfadj / Riesz-Thorin fallback / 4*asinh(T).
  (3) trK of the probe operator (d=105=N/2 of 210, d=1155=N/2 of 2310).
Writes incremental partial results (anchor_e3.json, anchor_trk.json) so a later
stage cannot wipe out an expensive earlier stage.
Usage:
  python anchor_base.py                 # full recompute -> data/anchor_computed.json
  python anchor_base.py --check         # also compare with the reference values, print PASS/FAIL
  python anchor_base.py --check --N 210 30030
"""
import sys, os, math, time, json, argparse
import numpy as np
import mpmath as mp
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

DPS = 50
mp.mp.dps = DPS

C2 = mp.mpf('0.6601618158468695739278121100145557784326233602847334133194484233354056423044952771437596474411033471')
S0 = mp.mpc(0.6, 5.0)
SIGMA0 = mp.mpf('0.1')
T0 = 5.0
W = mp.mpf('0.2')
HD = mp.mpf('1e-13')
NMAX_D = 48
PMAX_PROD = 2_000_000

def mobius(n):
    x, out, d = n, 1, 2
    while d*d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0:
                return 0
            out = -out
        d += 1
    if x > 1:
        out = -out
    return out

def distinct_prime_factors(n):
    fs, d = [], 2
    while d*d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs

def euler_phi(n):
    out = n
    for p in distinct_prime_factors(n):
        out = out // p * (p-1)
    return out

def primes_upto(n):
    if n < 2:
        return np.zeros(0, dtype=np.int64)
    sieve = np.ones(n+1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n**0.5)+1):
        if sieve[i]:
            sieve[i*i::i] = False
    return np.nonzero(sieve)[0]

def primitive_root(p):
    phi = p - 1
    fac, m, d = set(), phi, 2
    while d*d <= m:
        if m % d == 0:
            fac.add(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.add(m)
    for g in range(2, p):
        if all(pow(g, phi//f, p) != 1 for f in fac):
            return g
    raise ValueError("no primitive root mod %d" % p)

def dlog_table(p):
    g = primitive_root(p)
    tab = [-1]*p
    x = 1
    for e in range(p-1):
        tab[x] = e
        x = (x*g) % p
    return tab

_primzeta = {}
def prime_zeta(s):
    key = str(s)
    if key in _primzeta:
        return _primzeta[key]
    out = mp.mpf(0)
    for m in range(1, 41):
        mu = mobius(m)
        if mu == 0:
            continue
        out += mp.mpf(mu)/m * mp.log(mp.zeta(m*s))
    _primzeta[key] = out
    return out

def lminus_over_l_odd(s, N, h=HD):
    """Return (g, phi) where g = L'/L(s, chi) for every odd chi mod N."""
    odd_primes = [p for p in distinct_prime_factors(N) if p > 2]
    shape = tuple(p-1 for p in odd_primes)
    phi = 1
    for p in odd_primes:
        phi *= (p-1)
    tabs = {p: dlog_table(p) for p in odd_primes}
    farr = np.zeros(shape, dtype=complex)
    farrp = np.zeros(shape, dtype=complex)
    sh = s + h
    sm = s - h
    for a in range(1, N):
        if math.gcd(a, N) != 1:
            continue
        idx = tuple(tabs[p][a % p] for p in odd_primes)
        frac = mp.mpf(a)/N
        z = mp.zeta(s, frac)
        zp = (mp.zeta(sh, frac) - mp.zeta(sm, frac)) / (2*h)
        farr[idx] = complex(z)
        farrp[idx] = complex(zp)
    F = np.fft.fftn(farr)
    Fp = np.fft.fftn(farrp)
    idxs = np.stack(np.unravel_index(np.arange(phi), shape), axis=1)
    parity = idxs.sum(axis=1) % 2 == 1
    qs = complex(N**(-s))
    L = qs * F.ravel()
    Lp = -math.log(N)*L + qs * Fp.ravel()
    g = Lp / L
    return g[parity], phi

def diag_P(s, N):
    g, phi = lminus_over_l_odd(s, N)
    return (2.0/phi) * float(np.sum(np.abs(g)**2)), phi, int(len(g))

def _c_n(n):
    return sum(d*mobius(d) for d in range(1, n+1) if n % d == 0)

def D_N(N, w=W):
    s = 1 + w
    out = mp.mpf(0)
    for n in range(1, NMAX_D+1):
        c = _c_n(n)
        if c == 0:
            continue
        z = mp.mpf(n)*s
        zeta = mp.zeta(z)
        z1 = mp.diff(lambda t: mp.zeta(t), z)
        z2 = mp.diff(lambda t: mp.zeta(t), z, 2)
        out += mp.mpf(c) * (z2/zeta - (z1/zeta)**2)
    for p in distinct_prime_factors(N):
        lp = mp.log(mp.mpf(p))
        ps = mp.mpf(p)**(-s)
        out -= lp*lp*ps/(1-ps)
    return out

def singular_series(N):
    S = 2.0*float(C2)
    for p in distinct_prime_factors(N):
        if p > 2:
            S *= (p-1)/(p-2)
    return S

_prod_cache = {}
def log_G0(w=W):
    if 'v' in _prod_cache:
        return _prod_cache['v']
    ps = primes_upto(PMAX_PROD)
    ps = ps[ps > 2]
    fp = ps.astype(float)
    tot = float(np.sum(np.log1p(fp**(-float(w))/(fp - 2.0))))
    def psum(s):
        return float(np.sum(fp**(-float(s))))
    def Pgt(s):
        return prime_zeta(s) - mp.mpf(2)**(-s) - mp.mpf(psum(s))
    tail = (Pgt(1+w) + 2*Pgt(2+w) - mp.mpf('0.5')*Pgt(2+2*w)
            + 4*Pgt(3+w) - 2*Pgt(3+2*w))
    _prod_cache['v'] = mp.mpf(tot) + tail
    return _prod_cache['v']

def S_N(N, w=W):
    S = singular_series(N)
    G = mp.exp(log_G0(w))
    for p in distinct_prime_factors(N):
        if p > 2:
            G /= (1 + mp.mpf(p)**(-w)/(p-2))
    return mp.mpf(S) * mp.zeta(w) * G

def beta(a, b):
    return mp.gamma(a)*mp.gamma(b)/mp.gamma(a+b)

def kminus(s, z, w=W):
    return beta(mp.mpf('0.5')-s, w) + beta(mp.mpf('0.5')-z, w) - beta(mp.mpf('0.5')-s, mp.mpf('0.5')-z)

def K_N(N, s, z, w=W):
    return mp.mpf(N)**(-w) * S_N(N, w) * kminus(s, z, w)

def asinh(x):
    return mp.log(x + mp.sqrt(x*x + 1))

def S_selfadj(N, T):
    aN = 1/mp.log(N)
    b = mp.mpf(9)/8
    mu1 = 2*(asinh(T/(1+aN)) + asinh(T/b))
    return mu1/(1+aN)

def S_fallback(N, T):
    aN = 1/mp.log(N)
    b = mp.mpf(9)/8
    mu1 = 2*(asinh(T/(1+aN)) + asinh(T/b))
    mu3 = 2*T*((1+aN)**(-2)/mp.sqrt((1+aN)**2 + T**2) + b**(-2)/mp.sqrt(b**2 + T**2))
    return mp.sqrt(mp.sqrt(b**2 + T**2) * mu3 * mu1 / (1+aN))

def trK_F2(d, N, tgrid):
    """tr K = (2/phi) sum_{odd chi} sum_j |(L'/L)(1/2 + i t_j, chi)|^2."""
    phi = euler_phi(N)
    tot = mp.mpf(0)
    for t in tgrid:
        s = mp.mpc(0.5, t)
        g, _ = lminus_over_l_odd(s, N)
        for x in g:
            tot += mp.mpf(x.real)**2 + mp.mpf(x.imag)**2
    return float((2.0/phi) * tot)

def run_e3(Ns):
    res = {}
    for N in Ns:
        t0 = time.time()
        dp, phi, n_odd = diag_P(S0, N)
        dn = D_N(N, W)
        kn = K_N(N, mp.mpc(SIGMA0, T0), mp.mpc(SIGMA0, -T0))
        tn = dp - float(dn) - float(kn.real)
        res[str(N)] = dict(phi=phi, n_odd=n_odd,
                           diag_P=dp, D_N=float(dn), K_N=float(kn.real),
                           T_N=tn, residual=dp - float(dn) - float(kn.real) - tn,
                           secs=round(time.time()-t0, 1))
        print("E3 N=%d diag_P=%.12f D_N=%.12f K_N=%.12f T_N=%.12f (%.1fs)" % (
            N, dp, float(dn), float(kn.real), tn, time.time()-t0), flush=True)
    return res

def run_cprime(Ns, Ts):
    out = {"selfadj": {}, "fallback": {}, "asinh": {}}
    for N in Ns:
        for T in Ts:
            out["selfadj"]["%d_%d" % (N, T)] = float(S_selfadj(N, T))
            out["fallback"]["%d_%d" % (N, T)] = float(S_fallback(N, T))
    for T in [20, 40, 60, 160]:
        out["asinh"][str(T)] = float(4*asinh(T))
    return out

def run_trK():
    t0 = time.time()
    d105 = trK_F2(105, 105, [0.5+j for j in range(10)])
    print("trK d=105: %.12f (%.1fs)" % (d105, time.time()-t0), flush=True)
    t0 = time.time()
    d1155 = trK_F2(1155, 1155, [0.5+2*j for j in range(6)])
    print("trK d=1155: %.12f (%.1fs)" % (d1155, time.time()-t0), flush=True)
    return {"d105": d105, "d1155": d1155}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--N', type=int, nargs='*', default=[210, 2310, 30030, 510510])
    args = ap.parse_args()
    os.makedirs('data', exist_ok=True)

    out = {}
    out["e3"] = run_e3(args.N)
    with open('data/anchor_e3.json', 'w', encoding='utf-8') as f:
        json.dump(out["e3"], f, indent=1)
    out["cprime"] = run_cprime([30030, 510510], [20, 40, 60])
    out["trK"] = run_trK()
    with open('data/anchor_trk.json', 'w', encoding='utf-8') as f:
        json.dump(out["trK"], f, indent=1)

    out["meta"] = dict(
        tool="calc-anchor independent recompute (mpmath dps=%d Hurwitz+fftn / Moebius D_N / Gamma K_N / Euler product S_N)" % DPS,
        at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
        precision="mpmath dps=%d, L'/L central diff h=1e-13" % DPS,
        s0="0.6+5i", sigma0=0.1, t0=5, w=0.2,
    )

    with open('data/anchor_computed.json', 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print("WROTE data/anchor_computed.json", flush=True)

    if args.check:
        check(out, args.N)

def check(out, Ns):
    print("\n===== CHECK vs reference values =====", flush=True)
    ref7 = {
        210:  dict(diag_P=8.30419227878247,  D=22.524919995025485, K=12.373047816634054, rigidity=1.847679899608961),
        2310: dict(diag_P=13.283471983323539, D=22.18203811699301,  K=7.962808044516454, rigidity=0.9357580891530164),
        30030:dict(diag_P=17.05528122545408,  D=21.86442253132781,  K=4.932299041115377, rigidity=0.12315773524164708),
        510510:dict(diag_P=18.681171275652463,D=21.58724168900351,  K=2.87648922911917, rigidity=0.02958118423187539),
    }
    print("E3 (reference values):  |diag_P|, |D_N|, ||K_N||, ||T_N||", flush=True)
    fail = 0
    for N in Ns:
        r = out["e3"][str(N)]
        rf = ref7[N]
        d_diag = abs(r["diag_P"] - rf["diag_P"])
        d_d = abs(r["D_N"] - rf["D"])
        d_k = abs(abs(r["K_N"]) - rf["K"])
        d_t = abs(abs(r["T_N"]) - rf["rigidity"])
        ok = max(d_diag, d_d, d_k, d_t) < 1e-9
        fail += 0 if ok else 1
        print("N=%d  diag_P %.3e  D_N %.3e  K_N %.3e  T_N %.3e  -> %s" % (
            N, d_diag, d_d, d_k, d_t, "PASS" if ok else "FAIL"), flush=True)
    print("Cprime S_N vs Cprime_S.json midpoints:", flush=True)
    cert = json.load(open('certs/Cprime_S.json', encoding='utf-8'))
    cpmax = 0.0
    for kind, fn in [('selfadj', S_selfadj), ('fallback', S_fallback)]:
        for e in cert[kind]:
            N, T = e['N'], e['T']
            v = float(fn(N, T))
            cpmax = max(cpmax, abs(v - e['mid']))
    for e in cert['asinh']:
        cpmax = max(cpmax, abs(float(4*asinh(e['T'])) - e['mid']))
    print("max |mpmath - cert| = %.2e  -> %s" % (cpmax, "PASS" if cpmax < 1e-9 else "FAIL"), flush=True)
    fail += 0 if cpmax < 1e-9 else 1
    tr_ref = {"d105": 18476.618730679245, "d1155": 224079.90515544653}
    print("trK vs PSD_F2.json trace interval:", flush=True)
    for d in ["d105", "d1155"]:
        dd = abs(out["trK"][d] - tr_ref[d])
        print("  %s  computed=%.10f  ref=%.10f  |d|=%.3e  -> %s" % (
            d, out["trK"][d], tr_ref[d], dd, "PASS" if dd < 1e-5 else "FAIL"), flush=True)
        fail += 0 if dd < 1e-5 else 1
    print("\nOVERALL:", "ALL PASS" if fail == 0 else ("%d FAIL" % fail), flush=True)

if __name__ == '__main__':
    main()
