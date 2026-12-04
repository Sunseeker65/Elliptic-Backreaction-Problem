import sympy as s
C,K,l,a,v,w,B,D,E,g,L,x,y,q=s.symbols('C K lambda a v w B D E gamma L x y q',real=True)
X=(v**2+K*a**2)/a**4; Y=(a*w-v**2)/a**4
R=lambda x,y:6*(x+y)
Euler=lambda x,y:24*x*y
Ric=lambda x,y:12*(x*x+x*y+y*y)
Riem=lambda x,y:12*(x*x+y*y)
rho=D/a**4+B*C**2/(4*a**8)+B*l**2/4
p=D/(3*a**4)+5*B*C**2/(12*a**8)-B*l**2/4
A=B*(C**2/a**8-l**2)
F=g*x*x-x+L+C/a**4
P=g*(y*y+K*a*a)**2-a**4*(y*y+K*a*a)+L*a**8+C*a**4
Q=g*((y/a)**2+K)**2-a*a*((y/a)**2+K)+L*a**4+C
checks={
'background X':X.subs(v**2,C-K*a*a-l*a**4)-(C/a**4-l),
'background Y':Y.subs({v**2:C-K*a*a-l*a**4,w:-K*a-2*l*a**3})-(-C/a**4-l),
'Ricci':R(q-l,-q-l)+12*l,
'Euler':Euler(q-l,-q-l)-24*(l*l-q*q),
'Ricci squared':Ric(q-l,-q-l)-(36*l*l+12*q*q),
'Riemann squared':Riem(q-l,-q-l)-24*(l*l+q*q),
'Weyl squared':Riem(x,y)-2*Ric(x,y)+R(x,y)**2/3,
'Gauss Bonnet':Riem(x,y)-4*Ric(x,y)+R(x,y)**2-Euler(x,y),
'anomaly':-B/24*Euler(C/a**4-l,-C/a**4-l)-A,
'even anomaly':A.subs(a,-a)-A,
'stress trace':-rho+3*p-A,
'stress difference':rho-rho.subs(D,E)-(D-E)/a**4,
'stress derivative':s.diff(rho,a)-(-4*D/a**5-2*B*C**2/a**9),
'conservation':a*s.diff(rho,a)+3*(rho+p),
'discriminant':(1-2*g*x)**2-(1-4*g*(L+C/a**4))-4*g*F,
'quotient':P-a**4*Q,
}
for name,expr in checks.items():
    residual=s.cancel(expr)
    assert residual==0,(name,residual)
    print(f'{name}: residual = {residual}')
print(f'{len(checks)}/{len(checks)} symbolic residual checks passed; not a Lean verification.')
