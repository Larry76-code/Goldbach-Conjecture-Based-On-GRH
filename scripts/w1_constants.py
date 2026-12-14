#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Recompute the constants of the fixed-h relative bound W1 and compare them with
the interval certificate certs/W1_H0.json.

The weight is phi(u) = c0 exp(-1/((u-1/3)(2/3-u))) on [1/3,2/3], normalised by
int phi = 1.  With Phi(u)=sqrt(u)phi(u), V=Phi-u Phi', one has
    C_Q = (e^2/2pi) int_0^1 (phi/2 - u phi')^2 du,  H0 = 2 C_Q / c_phi,
    c = 1/(sqrt(3) H0).

Requires python-flint.  Usage:  python3 scripts/w1_constants.py [--prec BITS]
"""
import argparse, io, json, os, sys

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--prec', type=int, default=256)
    args = ap.parse_args()
    from flint import arb, acb, ctx
    ctx.prec = args.prec
    T = arb(4); A = arb(36)
    U = A*(2*T).exp()/2
    t0 = (-A*(2*T).exp()/4).exp()/(A*(2*T).exp()/4)
    t1 = (-U).exp()/U
    tIC = 8*(A+1)**2/(3*A**3)*(-U).exp()*(U*U+2*U+2)
    f0 = lambda z,_: (-A*z.cosh()**2).exp()/(z.cosh()**2)
    f1 = lambda z,_: (-2*A*z.cosh()**2).exp()/(z.cosh()**2)
    def fC(z,_):
        sh=z.sinh(); ch=z.cosh()
        br = arb(1)/2 + 2*A*sh*(sh+3*ch)*ch*ch
        return (-2*A*ch*ch).exp()*br*br/(ch*ch)
    J0 = acb.integral(f0, acb(-T), acb(T), rel_tol=arb('1e-70')).real + arb(0,t0)
    J1 = acb.integral(f1, acb(-T), acb(T), rel_tol=arb('1e-70')).real + arb(0,t1)
    IC = acb.integral(fC, acb(-T), acb(T), rel_tol=arb('1e-70')).real + arb(0,tIC)
    IC = IC/6
    c0 = arb(6)/J0
    cphi = 6*J1/(J0*J0)
    CQ = (arb(1).exp()**2/(2*arb.pi()))*(c0*c0)*IC
    H0 = 2*CQ/cphi
    c = 1/(arb(3).sqrt()*H0)
    vals = {'c_phi':cphi,'C_Q':CQ,'H0':H0,'c':c}
    cert_path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'certs','W1_H0.json')
    cert = json.load(io.open(cert_path, encoding='utf-8'))
    by = {e['name']: e for e in cert['entries']}
    ok = True
    print('precision: %d bits' % args.prec)
    for name in ['c_phi','C_Q','H0','c']:
        v = vals[name]; e = by[name]
        inside = abs(arb(str(e['mid'])) - v) <= arb(str(e['rad'])) + v.rad()
        ok = ok and bool(inside)
        print('%-6s computed=%s  rad=%s  cert_mid=%s  contains=%s' % (name, v.mid(), v.rad(), e['mid'], bool(inside)))
    # structural identities
    id1 = abs(2*CQ/cphi - H0) <= (2*CQ/cphi).rad() + H0.rad()
    id2 = abs(1/(arb(3).sqrt()*H0) - c) <= (1/(arb(3).sqrt()*H0)).rad() + c.rad()
    print('H0 = 2*C_Q/c_phi :', bool(id1))
    print('c = 1/(sqrt(3) H0):', bool(id2))
    ok = ok and bool(id1) and bool(id2)
    print('RESULT:', 'PASS' if ok else 'FAIL')
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
