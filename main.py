import json,os,urllib.request as u
S=[-1]*128
for q in range(32):
 r=q>>2;f=(q&3)*2+(r&1)
 for d in range(4):
  a=1 if d<2 else-1;b=-1 if d%2==0 else 1
  x,y=r+a,f+b
  if 0<=x<8 and 0<=y<8:S[q*4+d]=x*4+(y>>1)
CW=15;CB=CW<<28
F="abcdefgh";A=[0,0,2,4,7,11,16,0]
MP=[0]*32;KP=[0]*32
for q in range(32):
 r=q>>2;f=(q&3)*2+(r&1);m=A[r]
 if 2<=r<=5 and 2<=f<=5:m+=3
 if f==0 or f==7:m-=1
 if r==0:m+=[0,8,4,8][f//2]
 MP[q]=m;KP[q]=min(f,7-f)+min(r,7-r)
MV=100;KV=130;MT=100000
def N(s):
 r=s>>2;return F[(s&3)*2+(r&1)]+str(r+1)
def E(b,w,k,sd):
 m=p=0;z=b|w
 while z:
  l=z&-z;s=l.bit_length()-1;z^=l
  if(b>>s)&1:
   if(k>>s)&1:m+=KV;p+=KP[s]
   else:m+=MV;p+=MP[s]
  else:
   if(k>>s)&1:m-=KV;p-=KP[31-s]
   else:m-=MV;p-=MP[31-s]
 return m+p if sd==0 else-m-p
def G(b,w,k,sd):
 u_=b if sd==0 else w;t=w if sd==0 else b;o=b|w;c=CB if sd==0 else CW;O=[]
 def H(st,s,kg,a,e,oc,th,tk,pa):
  an=False
  for d in range(a,e+1):
   md=S[s*4+d]
   if md<0 or not(th>>md)&1:continue
   ln=S[md*4+d]
   if ln<0 or(oc>>ln)&1:continue
   an=True;tt=tk|(1<<md);np=pa+N(ln)
   if(not kg)and(c&(1<<ln)):O.append((st,ln,tt,True,np))
   else:H(st,ln,kg,a,e,oc^(1<<md),th^(1<<md),tt,np)
  if not an and tk:O.append((st,s,tk,False,pa))
 z=u_
 while z:
  l=z&-z;s=l.bit_length()-1;z^=l;kg=(k>>s)&1
  a,e=(0,3)if kg else((0,1)if sd==0 else(2,3))
  H(s,s,kg,a,e,o^l,t,0,N(s))
 if O:return O
 z=u_
 while z:
  l=z&-z;s=l.bit_length()-1;z^=l;kg=(k>>s)&1
  a,e=(0,3)if kg else((0,1)if sd==0 else(2,3))
  for d in range(a,e+1):
   to=S[s*4+d]
   if to<0 or(o>>to)&1:continue
   O.append((s,to,0,(not kg)and(c&(1<<to)),N(s)+N(to)))
 return O
class R:
 def __init__(s,b,w,k,sd,q):
  s.b=b;s.w=w;s.k=k;s.sd=sd;s.q=q;s.n=0;s.l=0;s.ab=False;s.t={};s.kl=[None]*128;s.h={}
 def neg(s,d,al,be,pl):
  s.n+=1
  if s.l and s.n>=s.l:s.ab=True;return 0
  if s.q>=40:return 0
  b,w,k,sd=s.b,s.w,s.k,s.sd
  M=G(b,w,k,sd)
  if not M:return-MT+pl
  if pl>=128 or(d<=0 and not M[0][2]):return E(b,w,k,sd)
  key=(b,w,k,sd,s.q);T=s.t;e=T.get(key);tm=None
  if e and e[0]>=d:
   v,fl,tm=e[1],e[2],e[3]
   if fl==1 or(fl==2 and v>=be)or(fl==3 and v<=al):return v
  O=s._o(M,pl,tm);a0=al;best=-MT-1;bm=O[0]
  for mv in O:
   sv=(s.b,s.w,s.k,s.sd,s.q);s._m(mv)
   sc=-s.neg(d-1,-be,-al,pl+1)
   s.b,s.w,s.k,s.sd,s.q=sv
   if s.ab:return 0
   if sc>best:best=sc;bm=mv
   if sc>al:al=sc
   if al>=be:
    if mv[2]==0 and not mv[3]:
     s.kl[pl]=mv;h=(sd,mv[0],mv[1]);s.h[h]=s.h.get(h,0)+d*d+1
    break
  fl=3 if best<=a0 else(2 if best>=be else 1)
  T[key]=(d,best,fl,bm);return best
 def _m(s,mv):
  fr,to,cp,cr,_=mv;ub=s.sd==0;wk=(s.k>>fr)&1
  if ub:s.w&=~cp;s.b^=(1<<fr)|(1<<to)
  else:s.b&=~cp;s.w^=(1<<fr)|(1<<to)
  s.k&=~cp
  if wk:s.k^=(1<<fr)|(1<<to)
  elif cr:s.k|=1<<to
  s.q=0 if cp else s.q+1;s.sd^=1
 def _o(s,M,pl,tm):
  kl=s.kl[pl];h=s.h;sd=s.sd
  def K(mv):
   if mv==tm:return(6,0)
   if mv[2]:return(5,mv[2].bit_count())
   if mv[3]:return(4,0)
   if mv==kl:return(3,0)
   return(0,h.get((sd,mv[0],mv[1]),0))
  return sorted(M,key=K,reverse=True)
 def root(s,d,n):
  M=G(s.b,s.w,s.k,s.sd)
  if len(M)==1:return M[0]
  best=M[0];bs=0
  for dd in range(1,d+1):
   s.l=0 if dd==1 else n;s.ab=False;al=-MT-1;SC=[]
   for mv in M:
    sv=(s.b,s.w,s.k,s.sd,s.q);s._m(mv)
    v=-s.neg(dd-1,-MT-1,-al,1)
    s.b,s.w,s.k,s.sd,s.q=sv
    if s.ab:break
    SC.append((v,mv))
    if v>al:al=v
   if s.ab:break
   SC.sort(reverse=True);bs,best=SC[0];M=[mv for _,mv in SC]
  return best
def P(t):
 q,sd,qu=t.split();b=w=k=0
 for i,ch in enumerate(q):
  if ch in'bB':b|=1<<i
  if ch in'wW':w|=1<<i
  if ch in'BW':k|=1<<i
 return b,w,k,sd!='b',int(qu)
def PO(url,bo):
 with u.urlopen(url,json.dumps(bo).encode())as r:return json.load(r)
def main():
 e=os.getenv("MAKEFUN_ENV_URL")
 d=int(os.getenv("ENGINE_DEPTH",64));n=int(os.getenv("ENGINE_NODES",18000))
 while True:
  g=PO(e+"/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   b,w,k,sd,q=P(g["position"]);s=R(b,w,k,sd,q);be=s.root(d,n)
   g=PO(e+"/move",{"game":g["game"],"move":be[4]})
 print("done",g["wins"],g["draws"],g["losses"])
if __name__=="__main__":main()
