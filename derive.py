import sympy as s
T,R=s.symbols('t r'); A,B,C,D=s.symbols('A B C D'); pars=[A,B,C,D]
a=1+A*T+B*T**2+C*T**3+D*T**4
u=s.expand(a*a)
z=s.series(s.diff(a,T)/a,T,0,4).removeO().expand()
p=s.series(s.diff(a,T,2)/a,T,0,3).removeO().expand()
def part(f,n):
 return s.expand(sum(c*T**i*R**j for (i,j),c in s.Poly(s.expand(f),T,R).terms() if i+2*j==n))
def trunc(f,n):return s.expand(sum(part(f,k) for k in range(n+1)))
def grad(f,g):return -s.diff(f,T)*s.diff(g,T)+4*R*s.diff(f,R)*s.diff(g,R)
def box(f):return -s.diff(f,T,2)-2*z*s.diff(f,T)+6*s.diff(f,R)+4*R*s.diff(f,R,2)
def P(f):return box(f)-p*f
sigma=(-T*T+R)/2
for n in range(3,7):
 # linear term 2(n-1) sigma_n from grad - 2u sigma
 f=part(grad(sigma,sigma)-2*u*sigma,n)
 sigma+=-f/(2*(n-1))
 sigma=s.expand(sigma)
 print('sigma',n,part(sigma,n))
assert trunc(grad(sigma,sigma)-2*u*sigma,6)==0
U=s.Integer(1)
for n in range(1,5):
 f=part(2*grad(sigma,U)+(box(sigma)-4*u)*U,n)
 U=s.expand(U-f/(2*n))
 print('U',n,part(U,n))
assert trunc(2*grad(sigma,U)+(box(sigma)-4*u)*U,4)==0
V=s.Integer(0)
for n in range(3):
 f=part(2*grad(sigma,V)+(box(sigma)-2*u)*V+P(U),n)
 V=s.expand(V-f/(2*(n+1)))
 print('V',n,part(V,n))
assert trunc(2*grad(sigma,V)+(box(sigma)-2*u)*V+P(U),2)==0
v1=-part(P(V),0)/4
print('z',z,'p',p,'v1',s.factor(v1))
# curvature scalar Rsc=6 a''/a^3, box Rsc = -a^-2 (Rsc''+2z Rsc')
Rsc=s.series(6*s.diff(a,T,2)/a**3,T,0,3).removeO().expand()
bxR=part(box(Rsc),0)
x=A*A;y=2*B-A*A
expected=(-12*x*y+bxR)/720
print('boxR',bxR,'expected',s.expand(expected),'difference',s.expand(v1-expected))
