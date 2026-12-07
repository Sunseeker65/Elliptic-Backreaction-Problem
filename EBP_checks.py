#!/usr/bin/env python3
"""Independent EBP checks, v1.0. Not a proof of the general finite-gap or Hadamard theorems.
Conventions and normalization follow EBP.lean AX69. No Lean output is used as numerical input.
"""
import hashlib
from pathlib import Path
import sys
import traceback
import numpy as np
import sympy as s
import mpmath as mp
from scipy.integrate import solve_ivp, quad
from scipy.linalg import eigh_tridiagonal

mp.mp.dps = 100
passed = 0
failed = 0

def check(name, residual, tol=0):
    global passed, failed
    if isinstance(residual, s.Basic):
        residual = s.simplify(residual)
        ok = residual == 0
    else:
        residual = abs(residual)
        ok = bool(mp.isfinite(residual) and residual <= tol)
    print(f"  {'PASS' if ok else 'FAIL'} {name}: residual={residual}, tolerance={tol}", flush=True)
    if ok: passed += 1
    else: failed += 1


def area1():
    a,B,C,l,K,x,y = s.symbols('a B C l K x y', positive=True)
    v2=C-K*a**2-l*a**4; w=-K*a-2*l*a**3
    X=(v2+K*a**2)/a**4; Y=(a*w-v2)/a**4
    check('background_X', X-(C/a**4-l)); check('background_Y',Y-(-C/a**4-l))
    check('constant Ricci',6*(X+Y)+12*l)
    anomaly=B*(C**2/a**8-l**2)
    check('Euler anomaly',anomaly+B*X*Y)
    check('two-radius trace obstruction',anomaly-anomaly.subs(a,2*a)-255*B*C**2/(256*a**8))
    check('strict decrease derivative',s.diff(anomaly,a)+8*B*C**2/a**9)
    rho=s.symbols('D')/a**4+B*C**2/(4*a**8)+B*l**2/4
    p=s.symbols('D')/(3*a**4)+5*B*C**2/(12*a**8)-B*l**2/4
    check('stress trace',-rho+3*p-anomaly)
    check('stress conservation',a*s.diff(rho,a)+3*(rho+p))


def area2():
    t=s.symbols('t', real=True); V=2*s.tanh(t)**2-2
    # Stationary KdV test case, not the general all-orders exclusion.
    check('one-soliton stationary KdV',s.diff(V,t,3)-6*V*s.diff(V,t)-4*s.diff(V,t))
    f=s.Function('f')(t); W=s.Function('V')(t); psi=s.Function('psi')(t)
    L=lambda q:-s.diff(q,t,2)+W*q
    A=lambda q:f*s.diff(q,t)-s.diff(f,t)*q/2
    rhs=-2*s.diff(f,t)*s.diff(psi,t,2)+(s.diff(f,t,3)/2-f*s.diff(W,t))*psi
    check('differential Lax commutator',L(A(psi))-A(L(psi))-rhs)
    # Third order squared-eigenfunction identity on an exact free solution.
    k=s.symbols('k', positive=True); E=k**2; P=s.cos(k*t)*s.sin(k*t)
    check('squared eigenfunction ODE',s.diff(P,t,3)+4*E*s.diff(P,t))


def area3():
    # Flat, Lambda=0, conformal time: u=a², z=a'/a, C=1.
    g=.03; C=1.; u0=4.
    def z(u): return np.sqrt(2*C/(u+np.sqrt(u*u-4*g*C)))
    sol=solve_ivp(lambda t,U:[2*U[0]*z(U[0])],(0,1),[u0],rtol=2e-12,atol=2e-13,dense_output=True)
    if not sol.success: raise RuntimeError(sol.message)
    for t in np.linspace(0,1,9):
        u=sol.sol(t)[0]; zz=z(u); X=zz**2/u
        # Differentiated conic: (2g z²-u) z' = u z².
        zp=u*zz**2/(2*g*zz**2-u); Y=zp/u
        check(f'Friedmann t={t:.3f}',g*X*X-X+C/u**2,1e-12)
        check(f'trace Einstein t={t:.3f}',6*(X+Y)-12*g*X*Y,1e-12)
        kappa=12*g; B=1.; rho0=3*C/kappa
        rho=rho0/u**2+B*X**2/4; p=(rho-B*X*Y)/3
        check(f'energy Einstein t={t:.3f}',3*X-kappa*rho,1e-12)
        check(f'spatial Einstein t={t:.3f}',-(2*Y+X)-kappa*p,1e-12)
    # Independent integration of the differentiated second-order system.
    sol2=solve_ivp(lambda t,U:[2*U[0]*U[1],U[0]*U[1]**2/(2*g*U[1]**2-U[0])],(0,1),[u0,z(u0)],rtol=2e-12,atol=2e-13,dense_output=True)
    if not sol2.success: raise RuntimeError(sol2.message)
    check('independent ODE trajectory',np.max(np.abs(sol.sol(np.linspace(0,1,41))[0]-sol2.sol(np.linspace(0,1,41))[0])),2e-10)


def area4():
    C=mp.mpf(1); u=mp.mpf(4)
    for n in (2,8,16,32,64):
        g=mp.mpf(10)**(-n); z2=2*C/(u+mp.sqrt(u*u-4*g*C)); x=z2/u
        check(f'weak branch 10^-{n}',g*x*x-x+C/u**2,mp.mpf('1e-95'))
        eta=mp.mpf(10)**(-n)
        check(f'0<gX<eta 10^-{n}',0 if 0<g*x<eta else 1)
        check(f'classical limit 10^-{n}',(x-C/u**2)/g,mp.mpf('0.005'))


def area5():
    t=s.symbols('t', real=True); a=s.exp(t+t*t/5); z=s.diff(a,t)/a
    check('geometric tensor potential',s.diff(a,t,2)/a-s.diff(z,t)-z**2)
    q=s.Function('q')(t); f=s.Function('f')(t)
    check('Darboux factorization',(-s.diff(s.diff(f,t)-q*f,t)-q*(s.diff(f,t)-q*f))-(-s.diff(f,t,2)+(s.diff(q,t)+q**2)*f))


def area6():
    t,k=s.symbols('t k', real=True); a=s.exp(t+t*t/5); phi=s.Function('phi')(t); z=s.diff(a,t)/a
    check('conformal rescaling',s.diff(a*phi,t,2)+k*k*a*phi-a*(s.diff(phi,t,2)+2*z*s.diff(phi,t)+(k*k+z*z+s.diff(z,t))*phi))
    kk=1.7
    aa=lambda t:np.exp(t+t*t/5); zz=lambda t:1+2*t/5
    p=solve_ivp(lambda t,y:[y[1],-2*zz(t)*y[1]-(kk**2+zz(t)**2+.4)*y[0]],(0,2),[1.,-.7],rtol=2e-12,atol=2e-13,dense_output=True)
    m=solve_ivp(lambda t,y:[y[1],-kk**2*y[0]],(0,2),[1.,.3],rtol=2e-12,atol=2e-13,dense_output=True)
    grid=np.linspace(0,2,41)
    check('independent conformal mode integration',np.max(np.abs(aa(grid)*p.sol(grid)[0]-m.sol(grid)[0])),2e-10)


def monodromy(V,E,T=np.pi,rtol=2e-11):
    def rhs(t,y): return (np.array([[0.,1.],[V(t)-E,0.]])@y.reshape(2,2)).ravel()
    sol=solve_ivp(rhs,(0,T),np.eye(2).ravel(),rtol=rtol,atol=rtol/20,dense_output=True)
    if not sol.success: raise RuntimeError(sol.message)
    return sol.y[:,-1].reshape(2,2),sol


def area7():
    T=np.pi
    for E in (-1.,0.,.3,1.,3.,4.):
        M,_=monodromy(lambda t:0.,E)
        exact=2*np.cosh(T*np.sqrt(-E)) if E<0 else 2*np.cos(T*np.sqrt(E))
        check(f'free discriminant E={E}',np.trace(M)-exact,2e-8)
        check(f'Wronskian E={E}',np.linalg.det(M)-1,2e-8)
    # Mathieu potential, independent Fourier diagonalization at band edges.
    q=.35; V=lambda t:2*q*np.cos(2*t)
    for phase in (0,1):
        modes=2*np.arange(-35,36)+phase
        edges=eigh_tridiagonal(modes.astype(float)**2,np.full(len(modes)-1,q),select='i',select_range=(0,3))[0]
        for j,E in enumerate(edges):
            M,_=monodromy(V,E)
            check(f'Mathieu edge phase={phase} n={j}',np.trace(M)-2*(-1)**phase,2e-8)
    M,sol=monodromy(V,1.)
    check('Mathieu first open gap',0 if abs(np.trace(M))>2 else 1)
    vals,vecs=np.linalg.eig(M); i=np.argmin(abs(vals)); j=1-i
    p0=vecs[:,j]; q0=vecs[:,i]; W=np.linalg.det(np.column_stack((p0,q0)))
    check('reciprocal gap multipliers',vals[i]*vals[j]-1,2e-9)
    check('Green derivative jump',(-p0[0]*q0[1]+p0[1]*q0[0])/W+1,1e-12)
    # Periodic gap Green kernel, evaluate Bloch solutions via cell reduction.
    def state(t,v,m):
        n=int(np.floor(t/T)); r=t-n*T
        return (sol.sol(r).reshape(2,2)@v)*m**n
    def G(x,y): return -state(min(x,y),p0,vals[j])[0]*state(max(x,y),q0,vals[i])[0]/W
    def F(y): return (1-y*y)**3 if abs(y)<1 else 0.
    def U(x): return quad(lambda y:G(x,y)*F(y),-1,1,points=[x] if -1<x<1 else None,epsabs=2e-10)[0]
    for x in (-1.5,-.5,0.,.5,1.5):
        h=2e-4; d2=(U(x+h)-2*U(x)+U(x-h))/h**2
        check(f'periodic Green forced equation x={x}',-d2+(V(x)-1)*U(x)-F(x),2e-5)
    # Exact free negative-energy Green kernel: Schur marginal and forced equation.
    for alpha in (.4,1.,2.):
        row=2*quad(lambda r:np.exp(-alpha*r)/(2*alpha),0,np.inf,epsabs=1e-11)[0]
        check(f'free Green Schur marginal alpha={alpha}',row-1/alpha**2,1e-9)


def area8():
    x,y,b=s.symbols('x y b', real=True)
    # Independent orthonormal-frame contraction (FLRW).
    eta=[-1,1,1,1]; R={}
    for i in range(4):
        for j in range(i+1,4):
            v=-y if i==0 else x
            R[i,j,i,j]=v; R[j,i,i,j]=-v; R[i,j,j,i]=-v; R[j,i,j,i]=v
    Ric=[sum(eta[i]*R.get((i,j,i,j),0) for i in range(4)) for j in range(4)]
    scalar=sum(eta[j]*Ric[j] for j in range(4)); ric2=sum(v*v for v in Ric)
    rm2=sum(eta[i]*eta[j]*eta[k]*eta[l]*v*v for (i,j,k,l),v in R.items())
    check('frame scalar',scalar-6*(x+y)); check('frame Ricci square',ric2-12*(x*x+x*y+y*y))
    check('frame Riemann square',rm2-12*(x*x+y*y)); check('Weyl square',rm2-2*ric2+scalar**2/3)
    check('Euler contraction',rm2-4*ric2+scalar**2-24*x*y)
    check('normalized anomaly',(rm2-ric2+b)/(720*4*s.pi**2)+24*x*y/(360*(4*s.pi)**2)-b/(2880*s.pi**2))
    # Only algebraic coincidence reduction, not geometric Hadamard wavefront equality.
    v1=(rm2-ric2+b)/720; PV0=-(rm2-ric2+b)/180
    check('coincidence transport algebra',4*v1+PV0)


def area9():
    k,r=s.symbols('k r', positive=True); bare=-2*s.cos(k*r)/r
    tail=16*((k*k*r*r-3)*s.cos(k*r)-3*k*r*s.sin(k*r))/r**5
    check('retarded tail derivative jets',s.diff(bare,r,4)+2*k*k*s.diff(bare,r,2)+k**4*bare-tail)
    check('zero momentum tail',tail.subs(k,0)+48/r**5)
    b=1/(120*(4*s.pi)**2); ss=s.symbols('s', real=True)
    check('spin-2 normalization',(ss/4)**2/(60*s.pi**2)-2*b*ss**2)
    for kk in (0.,1.,10.):
        lo=.02/(1+kk); hi=.2/(1+kk)
        def bump(t):
            z=(t-lo)/(hi-lo)
            return np.exp(-1/(z*(1-z))) if 0<z<1 else 0.
        def kernel(t): return 16*((kk*kk*t*t-3)*np.cos(kk*t)-3*kk*t*np.sin(kk*t))/t**5
        I=quad(lambda t:kernel(t)*bump(t),lo,hi,epsabs=1e-8,epsrel=1e-10)[0]
        check(f'nonzero separated history k={kk}',0 if I<0 else 1)
        check(f'local source vanishes k={kk}',bump(0.))


if __name__=='__main__':
    print('EBP computational verification v1.0 | independent finite checks')
    source=Path('EBP.lean')
    if source.exists(): print('Lean source SHA256:',hashlib.sha256(source.read_bytes()).hexdigest())
    else: print('Lean source not present; standalone computational run')
    areas=[('Elliptic obstruction',area1),('Stationary KdV',area2),('Background dynamics',area3),('Weak backreaction',area4),('Tensor potential',area5),('Conformal modes',area6),('Finite-gap / operators',area7),('Hadamard / renormalization algebra',area8),('Nonlocal response',area9)]
    for i,(name,fn) in enumerate(areas,1):
        print(f'\nAREA {i}: {name}',flush=True)
        try: fn()
        except Exception:
            failed+=1; traceback.print_exc()
    print(f'\nTOTAL: {passed} passed, {failed} failed',flush=True)
    print('Scope: finite examples and algebraic identities; no general spectral, microlocal or QFT closure claimed.')
    sys.exit(1 if failed else 0)
