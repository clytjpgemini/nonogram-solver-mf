import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join}from'node:path';
const F=Float64Array,I=Int32Array,U=Uint8Array,B=Int8Array,A=Math.abs,N0=Math.min,X0=Math.max;
const sig=x=>x>30?1-1e-13:x<-30?1e-13:1/(1+Math.exp(-x));
const lgt=p=>p<=1e-13?-30:p>=1-1e-13?30:Math.log(p/(1-p));
const clp=(x,m)=>x>m?m:x<-m?-m:x;
function solve(W,H,rows,cols){
const N=W*H,M=W>H?W:H,L0=H+W;
let mK=1;for(const c of rows)if(c.length>mK)mK=c.length;for(const c of cols)if(c.length>mK)mK=c.length;
const lL=new I(L0),lK=new I(L0),lS=new I(L0),lC=[],lMn=[],lMx=[];
for(let i=0;i<L0;i++){
const L=i<H?W:H,c=i<H?rows[i]:cols[i-H],k=c.length;
lL[i]=L;lK[i]=k;lC[i]=I.from(c);
let s=0;for(let j=0;j<k;j++)s+=c[j];lS[i]=s;
const sl=L-(k?s+k-1:0),mn=new I(k+1),mx=new I(k+1);
for(let j=1;j<=k;j++)mn[j]=mn[j-1]+c[j-1]+(j>1?1:0);
for(let j=0;j<=k;j++)mx[j]=mn[j]+sl;
lMn[i]=mn;lMx[i]=mx;
}
const W1=M+1,W2=M+2,pE=new I(W1),pF=new I(W1),lb=new B(M),fB=new U((mK+1)*W1),bB=new U((mK+1)*W2),cE=new U(M),fD=new I(W1);
const pS=new F(M),qS=new F(M),fP=new F((mK+1)*W1),bP=new F((mK+1)*W2),dP=new F(W1),pW=new F(W1),dp=new F((mK+1)*W1),tk=new U((mK+1)*W1);
const G=new B(N),tr=new I(N),inQ=new U(L0),qB=new I(L0*2),lU=new I(L0);
for(let y=0;y<H;y++)lU[y]=W;for(let x=0;x<W;x++)lU[H+x]=H;
let tL=0,uC=N,wk=0;
const put=(i,v)=>{G[i]=v;tr[tL++]=i;uC--;const y=(i/W)|0;lU[y]--;lU[H+i-y*W]--;};
const und=m=>{while(tL>m){const i=tr[--tL];G[i]=0;uC++;const y=(i/W)|0;lU[y]++;lU[H+i-y*W]++;}};
const sol=(li,qp)=>{
wk++;const r=li<H,L=lL[li],c=lC[li],k=lK[li],b=r?li*W:li-H,st=r?1:W;
let pe=0,pf=0;pE[0]=pF[0]=0;
for(let i=0;i<L;i++){const v=G[b+i*st];lb[i]=v;if(v===2)pe++;else if(v===1)pf++;pE[i+1]=pe;pF[i+1]=pf;}
if(pf>lS[li]||L-pe<lS[li])return 0;
if(!k){for(let i=0;i<L;i++)if(!lb[i]){put(b+i*st,2);qp(r?H+i:i);}return 1;}
const mn=lMn[li],mx=lMx[li],w1=L+1,w2=L+2;
for(let i=0;i<=mx[0];i++)fB[i]=pF[i]?0:1;
for(let j=1;j<=k;j++){
const ln=c[j-1],lo=mn[j],hi=mx[j],cO=j*w1,pO=cO-w1;let po=0,any=0;
for(let i=lo;i<=hi;i++){
let ok=po&&lb[i-1]!==1?1:0;
if(!ok){const s=i-ln;if(pE[i]===pE[s])ok=j===1?(pF[s]?0:1):(lb[s-1]!==1&&fB[pO+s-1]?1:0);}
fB[cO+i]=ok;po=ok;any|=ok;
}
if(!any)return 0;
}
if(!fB[k*w1+L])return 0;
const k2=k*w2;for(let i=L;i>=mn[k];i--)bB[k2+i]=pF[L]===pF[i]?1:0;
for(let j=k-1;j>=0;j--){
const ln=c[j],lo=j?mn[j]+1:0,hi=mx[j+1]-ln,cO=j*w2,nO=cO+w2;let no=0;
for(let i=hi;i>=lo;i--){
let ok=no&&lb[i]!==1?1:0;
if(!ok){const e=i+ln;if(pE[e]===pE[i])ok=j===k-1?(pF[L]===pF[e]?1:0):(lb[e]!==1&&bB[nO+e+1]?1:0);}
bB[cO+i]=ok;no=ok;
}
}
cE.fill(0,0,L);fD.fill(0,0,L+1);
for(let j=0;j<=k;j++){
const lo=mn[j],hi=j===k?L-1:mx[j+1]-c[j]-1,fO=j*w1,bO=j*w2;
for(let i=lo;i<=hi;i++)if(lb[i]!==1&&fB[fO+i]&&bB[bO+i+1])cE[i]=1;
}
for(let j=0;j<k;j++){
const ln=c[j],lo=j?mn[j]+1:0,hi=mx[j+1]-ln,fO=j*w1,bO=(j+1)*w2;
for(let s=lo;s<=hi;s++){
const e=s+ln;if(pE[e]!==pE[s])continue;
if(!(j?lb[s-1]!==1&&fB[fO+s-1]:!pF[s]))continue;
if(!(j===k-1?pF[L]===pF[e]:lb[e]!==1&&bB[bO+e+1]))continue;
fD[s]++;fD[e]--;
}
}
let rn=0;
for(let i=0;i<L;i++){rn+=fD[i];const f=rn>0,e=cE[i]===1;if(!f&&!e)return 0;if(!lb[i]&&f!==e){put(b+i*st,f?1:2);qp(r?H+i:i);}}
return 1;
};
const prop=(init,bud)=>{
let hd=0,tl=0;const qp=li=>{if(!inQ[li]){inQ[li]=1;qB[tl++]=li;if(tl===qB.length)tl=0;}};
for(let i=0;i<init.length;i++)qp(init[i]);
while(hd!==tl){
const li=qB[hd++];if(hd===qB.length)hd=0;inQ[li]=0;
if(wk>=bud||!sol(li,qp)){const ok=wk>=bud?1:0;while(hd!==tl){inQ[qB[hd++]]=0;if(hd===qB.length)hd=0;}return ok;}
}
return uC?1:2;
};
const marg=(li,pI,out)=>{
const L=lL[li],c=lC[li],k=lK[li];if(!k){out.fill(0,0,L);return 1;}
for(let i=0;i<L;i++){const pi=pI[i],qi=1-pi,m=pi>qi?pi:qi;pS[i]=pi/m;qS[i]=qi/m;}
const mn=lMn[li],mx=lMx[li],w1=L+1,w2=L+2;let ac=1;fP[0]=1;
for(let i=0;i<mx[0];i++){ac*=qS[i];fP[i+1]=ac;}
for(let j=1;j<=k;j++){
const ln=c[j-1],lo=mn[j],hi=mx[j],cO=j*w1,pO=cO-w1;let pv=0;
for(let i=lo;i<=hi;i++){
let v=pv*qS[i-1];const s=i-ln,bs=j===1?fP[s]:fP[pO+s-1]*qS[s-1];
if(bs>0){let bp=1;for(let t=s;t<i;t++){bp*=pS[t];if(!bp)break;}v+=bs*bp;}
fP[cO+i]=v;pv=v;
}
}
const Z=fP[k*w1+L];if(!(Z>0))return 0;
const k2=k*w2;ac=1;bP[k2+L]=1;for(let i=L-1;i>=mn[k];i--){ac*=qS[i];bP[k2+i]=ac;}
for(let j=k-1;j>=0;j--){
const ln=c[j],lo=j?mn[j]+1:0,hi=mx[j+1]-ln,cO=j*w2,nO=cO+w2;let nx=0;
for(let i=hi;i>=lo;i--){
let v=nx*qS[i];const e=i+ln,bs=j===k-1?bP[k2+e]:bP[nO+e+1]*qS[e];
if(bs>0){let bp=1;for(let t=i;t<e;t++){bp*=pS[t];if(!bp)break;}v+=bs*bp;}
bP[cO+i]=v;nx=v;
}
}
dP.fill(0,0,L+1);
for(let j=0;j<k;j++){
const ln=c[j],lo=j?mn[j]+1:0,hi=mx[j+1]-ln,fO=j*w1,bO=(j+1)*w2;
for(let s=lo;s<=hi;s++){
const e=s+ln,lf=j?fP[fO+s-1]*qS[s-1]:fP[s];if(!lf)continue;
const rt=j===k-1?bP[k2+e]:bP[bO+e+1]*qS[e];if(!rt)continue;
let bp=1;for(let t=s;t<e;t++){bp*=pS[t];if(!bp)break;}if(!bp)continue;
const w=lf*bp*rt;dP[s]+=w;dP[e]-=w;
}
}
const iZ=1/Z;let rn=0;for(let i=0;i<L;i++){rn+=dP[i];const pr=rn*iZ;out[i]=pr<0?0:pr>1?1:pr;}
return 1;
};
const proj=(li,xA,st,off,out)=>{
const L=lL[li],c=lC[li],k=lK[li];if(!k){for(let i=0;i<L;i++)out[off+i*st]=0;return;}
pW[0]=0;for(let i=0;i<L;i++)pW[i+1]=pW[i]+2*xA[off+i*st]-1;
const mn=lMn[li],mx=lMx[li],w1=L+1;for(let i=0;i<=mx[0];i++)dp[i]=0;
for(let j=1;j<=k;j++){
const ln=c[j-1],lo=mn[j],hi=mx[j],cO=j*w1,pO=cO-w1;let pv=-1e18;
for(let i=lo;i<=hi;i++){
let bs=pv,t=0;const s=i-ln,bv=(j===1?0:dp[pO+s-1])+pW[i]-pW[s];
if(bv>bs){bs=bv;t=1;}dp[cO+i]=bs;tk[cO+i]=t;pv=bs;
}
}
for(let i=0;i<L;i++)out[off+i*st]=0;
let i=L;for(let j=k;j>=1;j--){const cO=j*w1,ln=c[j-1];while(!tk[cO+i])i--;const s=i-ln;for(let t=s;t<i;t++)out[off+t*st]=1;i=s-1;}
};
const dfs=(sc,bud)=>{
let ok=0;
const go=()=>{
if(ok||wk>=bud)return;
let bL=-1,bU=1e9;for(let i=0;i<L0;i++){const u=lU[i];if(u>0&&u<bU){bU=u;bL=i;}}
if(bL<0){ok=1;return;}
const r=bL<H,L=lL[bL];let cl=-1,bC=-1;
for(let i=0;i<L;i++){const ix=r?bL*W+i:i*W+bL-H;if(!G[ix]){const d=A(sc[ix]-.5);if(d>bC){bC=d;cl=ix;}}}
const v1=sc[cl]>=.5?1:2;
for(const v of[v1,3-v1]){
const m=tL;put(cl,v);const y=(cl/W)|0,pr=prop([y,H+cl-y*W],bud);
if(pr===2){ok=1;return;}if(pr===1){go();if(ok)return;}
und(m);if(wk>=bud)return;
}
};
go();return ok;
};
const allL=Array.from({length:L0},(_,i)=>i);
if(prop(allL,5e4)===2)return G;
const rM=tL,post=new F(N).fill(.5);
if(uC<=60&&dfs(post,5e4))return G;
const y1=new U(N),y2=new U(N),r1=new F(N),bY1=new U(N),bY2=new U(N),dr=new U(H),dc=new U(W);
const rrr=(ix,mI)=>{
const x=ix.slice();let bD=N;
for(let it=0;it<mI;it++){
for(let y=0;y<H;y++)proj(y,x,1,y*W,y1);
for(let i=0;i<N;i++)r1[i]=2*y1[i]-x[i];
for(let c=0;c<W;c++)proj(H+c,r1,W,c,y2);
let df=0;for(let i=0;i<N;i++){const d=y2[i]-y1[i];if(d){df++;x[i]+=.25*d;}}
if(!df){const g=new B(N);for(let i=0;i<N;i++)g[i]=y1[i]?1:2;return g;}
if(df<bD){bD=df;bY1.set(y1);bY2.set(y2);}
}
if(bD<=8){
dr.fill(0);dc.fill(0);
for(let y=0;y<H;y++)for(let c=0;c<W;c++)if(bY1[y*W+c]!==bY2[y*W+c]){dr[y]=1;dc[c]=1;}
und(rM);for(let y=0;y<H;y++)for(let c=0;c<W;c++){const i=y*W+c;if(!G[i]&&!dr[y]&&!dc[c])put(i,bY1[i]?1:2);}
const pr=prop(allL,wk+2e4);if(pr===2||(pr===1&&uC<=350&&dfs(ix,wk+3e4)))return G;
und(rM);
}
return null;
};
const mR=new F(N),mC=new F(N),h=new F(N),bI=new F(M),bO=new F(M);
const pBP=(its,rst)=>{
const E=1e-6,cl=v=>v<E?E:v>1-E?1-E:v;
for(let i=0;i<N;i++){const g=G[i];if(g)mR[i]=mC[i]=g===1?1:0;else if(rst)mR[i]=mC[i]=.5;}
for(let it=0;it<its;it++){
let mD=0;
for(let li=0;li<L0;li++){
if(!lU[li])continue;
const r=li<H,L=lL[li],b=r?li*W:li-H,st=r?1:W,sr=r?mC:mR,ds=r?mR:mC;
for(let i=0;i<L;i++){const ix=b+i*st,g=G[ix];bI[i]=g===1?1:g===2?0:sr[ix];}
if(!marg(li,bI,bO))return 0;
for(let i=0;i<L;i++){
const ix=b+i*st;if(G[ix])continue;
const m=bO[i],p=bI[i],ms=m<=1e-12?E:m>=1-1e-12?1-E:cl(m*(1-p)/(m*(1-p)+(1-m)*p));
const nx=.5*(ds[ix]+ms),d=A(nx-ds[ix]);if(d>mD)mD=d;ds[ix]=nx;
}
}
if(it>=4&&mD<1e-4)break;
}
for(let i=0;i<N;i++){const g=G[i];if(g)post[i]=g===1?1:0;else{const a=mR[i]*mC[i];post[i]=a/(a+(1-mR[i])*(1-mC[i]));}}
return 1;
};
if(pBP(60,1)){
for(const th of[.4999,.499,.49,.45]){
const m1=tL,tc=[];
for(let i=0;i<N;i++)if(!G[i]){const d=post[i]-.5;if(A(d)>=th){put(i,d>=0?1:2);const y=(i/W)|0;tc.push(y,H+i-y*W);}}
if(tc.length){const pr=prop(tc,wk+15e3);if(pr===2||(pr===1&&uC<=400&&dfs(post,wk+25e3)))return G;}
und(m1);
}
const g1=rrr(post,350);if(g1)return g1;
let ds=0;
for(let st=0;st<30&&uC>0;st++){
if(st&&!pBP(18,0))break;
const cs=[];for(let i=0;i<N;i++)if(!G[i])cs.push([A(post[i]-.5),i]);
cs.sort((a,b)=>b[0]-a[0]||a[1]-b[1]);if(!cs.length)break;
let bt=cs[0][0]>.499?N0(50,cs.length):cs[0][0]>.45?N0(10,cs.length):1,ok=0;
while(bt>=1){
const mB=tL,tc=[];
for(let b=0;b<bt;b++){const i=cs[b][1];if(!G[i]){put(i,post[i]>=.5?1:2);const y=(i/W)|0;tc.push(y,H+i-y*W);}}
const pr=prop(tc,wk+1e4);if(pr===2)return G;if(pr===1){ok=1;break;}
und(mB);
if(bt===1){const i=cs[0][1];put(i,post[i]>=.5?2:1);const y=(i/W)|0,p2=prop([y,H+i-y*W],wk+1e4);if(p2===2)return G;if(p2===1)ok=1;break;}
bt=X0(1,bt>>2);
}
if(!ok)break;ds++;if(uC<=160&&dfs(post,wk+2e4))return G;
}
if(ds>=2){const g2=rrr(post,350);if(g2)return g2;}
}
const upd=(li,sr,ds,dm,al)=>{
if(!lU[li])return 1;
const r=li<H,L=lL[li],b=r?li*W:li-H,st=r?1:W;
for(let i=0;i<L;i++){const ix=b+i*st,g=G[ix];bI[i]=g===1?1:g===2?0:sig(sr[ix]+h[ix]);}
if(!marg(li,bI,bO))return 0;
for(let i=0;i<L;i++){const ix=b+i*st;if(!G[ix])ds[ix]=dm*ds[ix]+(1-dm)*clp(lgt(bO[i])-sr[ix]-h[ix],14)*al;}
return 1;
};
for(const[mI,a0,rm,hS,g0,hM,dm,sd,ns]of[[200,1,1,25,.008,4,.55,0,0],[220,.6,100,105,.008,4,.55,1,.1],[220,1,1,20,.012,2.5,.55,2,.15],[220,.55,110,115,.006,4,.6,3,.5]]){
und(rM);mR.fill(0);mC.fill(0);h.fill(0);
if(ns){let s=(sd*2654435761+W*31+H*131)>>>0;for(let i=0;i<N;i++)if(!G[i]){s=(Math.imul(s,1664525)+1013904223)>>>0;h[i]=(s/4294967296-.5)*ns;}}
const oR=(sd*7)%H,oC=(sd*11)%W;
for(let it=0;it<mI;it++){
const al=a0+(1-a0)*N0(1,it/rm);let ok=1;
for(let t=0;t<M;t++){
if(t<H&&!upd((t+oR)%H,mC,mR,dm,al)){ok=0;break;}
if(t<W&&!upd(H+(t+oC)%W,mR,mC,dm,al)){ok=0;break;}
}
if(!ok)break;
for(let i=0;i<N;i++){const lp=G[i]===1?30:G[i]===2?-30:mR[i]+mC[i]+h[i];post[i]=sig(lp);if(!G[i]&&it>=hS)h[i]=clp(h[i]+g0*Math.tanh(lp*.5),hM);}
if(it===120||it===mI-1){const gr=rrr(post,it===mI-1?750:450);if(gr)return gr;}
}
}
return G;
}
const IN=process.env.MAKEFUN_INPUT_DIR??'/input',OU=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const pC=l=>l.trim()==='0'||!l.trim()?[]:l.trim().split(/\s+/).map(Number);
for(const id of rd(IN).sort()){
const ls=rf(join(IN,id,'puzzle.txt'),'utf8').trim().split(/\r?\n/),[W,H]=ls[0].trim().split(/\s+/).map(Number);
const g=solve(W,H,ls.slice(1,1+H).map(pC),ls.slice(1+H,1+H+W).map(pC)),out=[];
for(let y=0;y<H;y++){let s='';for(let x=0;x<W;x++)s+=g[y*W+x]===1?'#':'.';out.push(s);}
mk(join(OU,id),{recursive:true});wf(join(OU,id,'solution.txt'),out.join('\n')+'\n');
}
