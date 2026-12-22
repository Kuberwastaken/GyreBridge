"""Plot the original parametric trefoil mark as vector linework."""
from math import sin,cos,tau,hypot
from pathlib import Path
def center(t):
    x,y=sin(t)+2*sin(2*t),cos(t)-2*cos(2*t)
    a=.32
    return x*cos(a)-y*sin(a), x*sin(a)+y*cos(a),-sin(3*t)
def section(t):
    x,y,z=center(t)
    a,b,_=center(t+.0001)
    u,v=a-x,b-y
    s=(.44+.09*z)/hypot(u,v)
    return [(x+v*s*cos(i*tau/44),y-u*s*cos(i*tau/44)) for i in range(23)]
N=480
points=[section(i*tau/N) for i in range(N+1)]
xs,ys=zip(*(p for row in points for p in row))
def line(path):
    return ' '.join('%.2f,%.2f'%((x-min(xs))*90+4,(y-min(ys))*90+4) for x,y in path)
svg=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %.2f %.2f" fill="none" stroke="#214ddd" stroke-width="1.25">'%((max(xs)-min(xs))*90+8,(max(ys)-min(ys))*90+8)]
for n in sorted(range(24),key=lambda i:center((i+.5)*tau/24)[2]):
    rows=points[n*20:n*20+21]
    outer=[r[0] for r in rows]+[r[-1] for r in rows[::-1]]
    svg.append('<polygon points="'+line(outer)+'" fill="#f9f9f4" stroke="none"/>')
    svg.append('<path d="'+' '.join('M'+line(col) for col in zip(*rows))+'"/>')
    for row in rows[::5]:svg.append('<polyline stroke-width=".55" points="'+line(row)+'"/>')
svg.append('</svg>')
(Path(__file__).resolve().parents[1]/'docs/assets/knot.svg').write_text(''.join(svg))
