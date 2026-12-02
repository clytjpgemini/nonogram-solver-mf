import*as Z from'node:fs';
const M=Math,A=M.abs,F=n=>new Float64Array(n),I=n=>new Int32Array(n),U=n=>new Uint8Array(n),
S=x=>x>30?1-1e-13:x<-30?1e-13:1/(1+M.exp(-x)),T=p=>p<=1e-13?-30:p>=1-1e-13?30:M.log(p/(1-p)),K=(x,m)=>x>m?m:x<-m?-m:x;
function solve(W,H,C){
let N=W*H,Q=W>H?W:H,V=H+W,mK=1,i,j,s,a=0,u=N,w=0,J=[],X=[];
for(i=0;i<V;i++){let L=i<H?W:H,c=C[i],k=c.length;if(k>mK)mK=k;for(s=j=0;j<k;j++)s+=c[j];let z=L-(k?s+k-1:0),m=I(k+1),x=I(k+1);for(j=1;j<=k;j++)m[j]=m[j-1]+c[j-1]+(j>1);for(j=0;j<=k;j++)x[j]=m[j]+z;J[i]=m;X[i]=x;}
let W1=Q+1,K1=mK+1,cE=U(Q),pS=F(Q),qS=F(Q),fP=F(K1*W1),bP=F(K1*(Q+2)),dP=F(W1),pW=F(W1),D=F(K1*W1),E=U(K1*W1),G=U(N),tr=I(N),qF=U(V),qB=I(V*2),lU=I(V),B=F(Q),O=F(Q);
lU.fill(W,0,H);lU.fill(H,H);
let pt=(i,v)=>{G[i]=v;tr[a++]=i;u--;lU[i/W|0]--;lU[H+i%W]--;},
un=m=>{for(;a>m;){let i=tr[--a];G[i]=0;u++;lU[i/W|0]++;lU[H+i%W]++;}},
bp=(s,e)=>{let r=1;for(;s<e;)r*=pS[s++];return r;},
mg=(l,p,o,m)=>{
let L=l<H?W:H,c=C[l],k=c.length,i,j,s,e;
if(!k){if(m)for(i=0;i<L;i++)if(p[i]==1)return 0;o.fill(m?2:0,0,L);return 1;}
for(i=0;i<L;i++){let x=p[i],y=1-x,z=x>y?x:y;pS[i]=x/z;qS[i]=y/z;}
let mn=J[l],mx=X[l],w1=L+1,w2=L+2,k2=k*w2,z=1;
for(fP[0]=1,i=0;i<mx[0];i++)fP[i+1]=z*=qS[i];
for(j=1;j<=k;j++){let n=c[j-1],d=j*w1,b=d-w1,v=0;for(i=mn[j];i<=mx[j];i++){let r=v*qS[i-1],t=j>1?fP[b+(s=i-n)-1]*qS[s-1]:fP[s=i-n];if(t)r+=t*bp(s,i);fP[d+i]=v=m?+(r>0):r;}}
let g=fP[k*w1+L];if(!(g>0))return 0;
for(z=bP[k2+L]=1,i=L-1;i>=mn[k];i--)bP[k2+i]=z*=qS[i];
for(j=k-1;j>=0;j--){let n=c[j],b=j?mn[j]+1:0,d=j*w2,f=d+w2,v=0;for(i=mx[j+1]-n;i>=b;i--){let r=v*qS[i],t=j<k-1?bP[f+(e=i+n)+1]*qS[e]:bP[k2+(e=i+n)];if(t)r+=t*bp(i,e);bP[d+i]=v=m?+(r>0):r;}}
dP.fill(0,0,w1);
for(j=0;j<k;j++){let n=c[j],d=j*w1,f=(j+1)*w2;for(s=j?mn[j]+1:0,z=mx[j+1]-n;s<=z;s++){let b=j?fP[d+s-1]*qS[s-1]:fP[s],r=b?(j<k-1?bP[f+(e=s+n)+1]*qS[e]:bP[k2+(e=s+n)]):0;if(r){let t=b*r*bp(s,e);dP[s]+=t;dP[e]-=t;}}}
if(m){cE.fill(0,0,L);for(j=0;j<=k;j++)for(i=mn[j],e=j<k?mx[j+1]-c[j]-1:L-1;i<=e;i++)if(qS[i]&&fP[j*w1+i]&&bP[j*w2+i+1])cE[i]=1;for(s=i=0;i<L;i++){s+=dP[i];let f=s>0,q=cE[i];if(!(f|q))return 0;o[i]=f^q?2-f:0;}return 1;}
for(s=i=0,z=1/g;i<L;i++){s+=dP[i];let x=s*z;o[i]=x<0?0:x>1?1:x;}return 1;
},
pp=(it,bd)=>{
let h=0,t=0,q=l=>{if(!qF[l])qF[l]=1,qB[t++]=l,t%=V*2;};
for(let l of it)q(l);
for(;h!=t;){
let l=qB[h++];h%=V*2;qF[l]=0;
if(w<bd){w++;let r=l<H,L=r?W:H,b=r?l*W:l-H,s=r?1:W,i;for(i=0;i<L;i++){let g=G[b+i*s];B[i]=g?+(g==1):.5;}if(mg(l,B,O,1)){for(i=0;i<L;i++)if(!G[b+i*s]&&O[i])pt(b+i*s,O[i]),q(r?H+i:i);continue;}}
for(;h!=t;)qF[qB[h++]]=0,h%=V*2;return +(w>=bd);
}
return u?1:2;
},
pj=(l,x,s,f,o)=>{
let L=l<H?W:H,c=C[l],k=c.length,i,j;if(!k){for(i=0;i<L;i++)o[f+i*s]=0;return;}
for(pW[0]=i=0;i<L;i++)pW[i+1]=pW[i]+2*x[f+i*s]-1;
let mn=J[l],mx=X[l],w1=L+1;
for(i=0;i<=mx[0];i++)D[i]=0;
for(j=1;j<=k;j++){let n=c[j-1],d=j*w1,p=d-w1,v=-1e18;for(i=mn[j];i<=mx[j];i++){let b=v,t=0,q=i-n,r=(j>1?D[p+q-1]:0)+pW[i]-pW[q];if(r>b)b=r,t=1;D[d+i]=v=b;E[d+i]=t;}}
for(i=0;i<L;i++)o[f+i*s]=0;
for(i=L,j=k;j>=1;j--){let d=j*w1,n=c[j-1];for(;!E[d+i];)i--;let q=i-n;for(let t=q;t<i;t++)o[f+t*s]=1;i=q-1;}
},
df=(c,d)=>{
let ok=0,go=()=>{
if(ok||w>=d)return;
let l=-1,m=1e9,i;for(i=0;i<V;i++)if(lU[i]>0&&lU[i]<m)m=lU[l=i];
if(l<0){ok=1;return;}
let r=l<H,L=r?W:H,z=-1,b=-1;for(i=0;i<L;i++){let x=r?l*W+i:i*W+l-H;if(!G[x]){let v=A(c[x]-.5);if(v>b)b=v,z=x;}}
let v1=c[z]>=.5?1:2;
for(let v of[v1,3-v1]){let m=a;pt(z,v);let p=pp([z/W|0,H+z%W],d);if(p==2){ok=1;return;}if(p==1){go();if(ok)return;}un(m);if(w>=d)return;}
};return go(),ok;
};
if(pp(lU.keys(),5e4)==2)return G;
let rM=a,P=F(N).fill(.5);
if(u<=60&&df(P,5e4))return G;
let y1=U(N),y2=U(N),r1=F(N),
rr=(x,m)=>{
x=x.slice();
for(let t=0,i;t<m;t++){for(i=0;i<H;i++)pj(i,x,1,i*W,y1);for(i=0;i<N;i++)r1[i]=2*y1[i]-x[i];for(i=0;i<W;i++)pj(H+i,r1,W,i,y2);let f=0;for(i=0;i<N;i++){let d=y2[i]-y1[i];if(d)f++,x[i]+=.25*d;}if(!f)return y1;}
},
R=F(N),Y=F(N),h=F(N),
pb=(m,z)=>{
let e=1e-6,t,i,l;
for(i=0;i<N;i++){let g=G[i];if(g)R[i]=Y[i]=+(g==1);else if(z)R[i]=Y[i]=.5;}
for(t=0;t<m;t++){
let D=0;
for(l=0;l<V;l++){if(!lU[l])continue;let r=l<H,L=r?W:H,b=r?l*W:l-H,s=r?1:W,S0=r?Y:R,T0=r?R:Y;for(i=0;i<L;i++){let x=b+i*s,g=G[x];B[i]=g?+(g==1):S0[x];}if(!mg(l,B,O,0))return 0;for(i=0;i<L;i++){let x=b+i*s;if(G[x])continue;let q=O[i],p=B[i],v=q*(1-p),c=q<=1e-12?e:q>=1-1e-12?1-e:(v/=v+(1-q)*p)<e?e:v>1-e?1-e:v,n=.5*(T0[x]+c),d=A(n-T0[x]);if(d>D)D=d;T0[x]=n;}}
if(t>=4&&D<1e-4)break;
}
for(i=0;i<N;i++){let g=G[i];if(g)P[i]=+(g==1);else{let v=R[i]*Y[i];P[i]=v/(v+(1-R[i])*(1-Y[i]));}}return 1;
};
if(pb(60,1)){
for(let z of[.4999,.499,.49,.45]){let m=a,q=[];for(i=0;i<N;i++)if(!G[i]){let d=P[i]-.5;if(A(d)>=z)pt(i,d>=0?1:2),q.push(i/W|0,H+i%W);}if(q.length){let p=pp(q,w+15e3);if(p==2||(p==1&&u<=400&&df(P,w+25e3)))return G;}un(m);}
let g=rr(P,350),d=0;if(g)return g;
for(let t=0;t<30&&u;t++){
if(t&&!pb(18,0))break;
let c=[];for(i=0;i<N;i++)if(!G[i])c.push(i);c.sort((x,y)=>A(P[y]-.5)-A(P[x]-.5)||x-y);
let z=A(P[c[0]]-.5),b=z>.499?M.min(50,c.length):z>.45?M.min(10,c.length):1,ok=0;
for(;b>=1;){let m=a,q=[];for(i=0;i<b;i++){let x=c[i];if(!G[x])pt(x,P[x]>=.5?1:2),q.push(x/W|0,H+x%W);}let p=pp(q,w+1e4);if(p==2)return G;if(p==1){ok=1;break;}un(m);if(b==1){let x=c[0];pt(x,P[x]>=.5?2:1);p=pp([x/W|0,H+x%W],w+1e4);if(p==2)return G;if(p==1)ok=1;break;}b=b>>2||1;}
if(!ok)break;d++;if(u<=160&&df(P,w+2e4))return G;
}
if(d>=2&&(g=rr(P,350)))return g;
}
let up=(l,S0,T0,z)=>{if(!lU[l])return 1;let r=l<H,L=r?W:H,b=r?l*W:l-H,s=r?1:W,i;for(i=0;i<L;i++){let x=b+i*s,g=G[x];B[i]=g?+(g==1):S(S0[x]+h[x]);}if(!mg(l,B,O,0))return 0;for(i=0;i<L;i++){let x=b+i*s;if(!G[x])T0[x]=.55*T0[x]+(1-.55)*K(T(O[i])-S0[x]-h[x],14)*z;}return 1;};
for(let[m,a0,rm,hS,g0,hM,sd,ns]of[[200,1,1,25,.008,4,0,0],[220,.6,100,105,.008,4,1,.1],[220,1,1,20,.012,2.5,2,.15]]){
un(rM);R.fill(0);Y.fill(0);h.fill(0);
if(ns){s=(sd*2654435761+W*31+H*131)>>>0;for(i=0;i<N;i++)if(!G[i])s=(M.imul(s,1664525)+1013904223)>>>0,h[i]=(s/2**32-.5)*ns;}
let oR=sd*7%H,oC=sd*11%W;
for(let t=0;t<m;t++){
let z=a0+(1-a0)*M.min(1,t/rm),ok=1;
for(j=0;j<Q;j++){if(j<H&&!up((j+oR)%H,Y,R,z)){ok=0;break;}if(j<W&&!up(H+(j+oC)%W,R,Y,z)){ok=0;break;}}
if(!ok)break;
for(i=0;i<N;i++){let p=G[i]==1?30:G[i]==2?-30:R[i]+Y[i]+h[i];P[i]=S(p);if(!G[i]&&t>=hS)h[i]=K(h[i]+g0*M.tanh(p*.5),hM);}
if(t==120||t==m-1){let g=rr(P,t==m-1?750:450);if(g)return g;}
}
}
return G;
}
let E=process.env,IN=E.MAKEFUN_INPUT_DIR??'/input',OU=E.MAKEFUN_OUTPUT_DIR??'/output',p=l=>(l=l.trim())&&l!='0'?l.split(/\s+/).map(Number):[];
for(let d of Z.readdirSync(IN).sort()){
let l=Z.readFileSync(IN+'/'+d+'/puzzle.txt','utf8').trim().split(/\r?\n/),[W,H]=p(l[0]),g=solve(W,H,l.slice(1,1+H+W).map(p)),o='';
for(let y=0;y<H;y++){for(let x=0;x<W;x++)o+=g[y*W+x]==1?'#':'.';o+='\n';}
Z.mkdirSync(OU+'/'+d,{recursive:!0});Z.writeFileSync(OU+'/'+d+'/solution.txt',o);
}