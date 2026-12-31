"use strict";
// Node.js, no dependencies. Deterministic stress tests, not proofs.
// Complex numbers are pairs [real, imaginary].
const Z=[0,0], O=[1,0], I=[0,1], c=x=>[x,0], conj=([a,b])=>[a,-b],
 add=([a,b],[x,y])=>[a+x,b+y], sub=([a,b],[x,y])=>[a-x,b-y],
 mul=([a,b],[x,y])=>[a*x-b*y,a*y+b*x], sc=(s,[a,b])=>[s*a,s*b],
 sq=([a,b])=>a*a+b*b, inv=z=>sc(1/sq(z),conj(z)),
 vec=(n,fn)=>Array.from({length:n},(_,i)=>fn(i)),
 mat=(n,fn)=>vec(n,i=>vec(n,j=>fn(i,j))),
 sum=a=>a.reduce(add,Z), norm=a=>a.reduce((s,z)=>s+sq(z),0),
 dot=(a,b)=>sum(a.map((x,j)=>mul(x,b[j]))),
 mv=(m,a)=>m.map(row=>dot(row,a)), adj=m=>mat(m.length,(i,j)=>conj(m[j][i])),
 at=(a,i)=>a.map(row=>row[i]);
function invert(A) {
 const n=A.length, M=A.map((row,i)=>row.concat(vec(n,j=>i===j?O:Z)));
 for(let j=0;j<n;j++){
   let k=j;
   for(let i=j+1;i<n;i++)if(sq(M[i][j])>sq(M[k][j]))k=i;
   [M[k],M[j]]=[M[j],M[k]];
   let d=inv(M[j][j]); M[j]=M[j].map(z=>mul(z,d));
   for(let i=0;i<n;i++)if(i!==j){
     let b=M[i][j]; M[i]=M[i].map((z,l)=>sub(z,mul(b,M[j][l])));
   }
 }
 return M.map(row=>row.slice(n));
}
let count=0; const err={};
function check(tag,z,y,tol=2e-7){
 let e=Math.sqrt(sq(sub(z,y)))/(1+Math.sqrt(sq(y)));
 if(!(e<tol))throw Error(JSON.stringify({tag,z,y,e,tol}));
 count++; err[tag]=Math.max(e,err[tag]||0);
}
function assert(x,tag){if(!x)throw Error(tag);count++;}
const n=8, f=vec(n,i=> (i&1)-0.3*((i>>1)&1)+0.4*(i>>2)),
 edge=(i,j)=>[1,2,4].includes(i^j), near=x=>[x^1,x^2,x^4];
let seed=12345;
function uniform(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed+0.5)/4294967296;}
function gaussian(){return Math.sqrt(-2*Math.log(uniform()))*Math.cos(2*Math.PI*uniform());}
function calc(v,E,D,x,delta=0,t=0,r=0,h=0){
 const P=vec(n,i=>D+(i===x?delta:0)), mask=vec(n,i=>+edge(i,x));
 const G=invert(mat(n,(i,j)=> i===j?[v[i]-E+r*mask[i]+(i===x?h:0),-P[i]-t*mask[i]]:c(-maskEdge(i,j))));
 function maskEdge(i,j){return +edge(i,j);}
 const S=mat(n,(i,j)=>add(i===j?O:Z,sc(2*Math.sqrt(P[i]*P[j]),mul(I,G[i][j]))));
 let Q=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)Q+=0.5*sq(S[i][j])*(f[i]-f[j])**2;
 const U=i=>at(G,i).map(z=>sc(Math.sqrt(D),z)), u=U(x), F=u.map((z,i)=>sc(f[i]-f[x],z));
 const B=dot(F,mv(adj(S),F)), M=norm(F), m=dot(u.map(conj),F)[0], z=G[x][x];
 const W=sum(near(x).map(y=>{let b=dot(U(y).map(conj),F);return mul(b,b);}));
 return {G,S,Q,B,M,m,W,z,u};
}
for(let trial=0;trial<48;trial++){
 const v=vec(n,()=>0.65*gaussian()), E=gaussian(), D=0.04+0.5*uniform(),x=trial%n;
 const C=calc(v,E,D,x), h=2*gaussian(), k=mul(c(h),inv(add(O,sc(h,C.z))));
 const change=calc(v,E,D,x,0,0,0,h).Q-C.Q;
 check("real jump",c(change),c(4*mul(mul(I,k),C.B)[0]-4*sq(k)*C.m*C.m),1e-10);
 const eps=1e-6;
 check("local damping",c((calc(v,E,D,x,eps).Q-calc(v,E,D,x,-eps).Q)/(2*eps)),c(4*C.B[0]));
 let total=0;for(let i=0;i<n;i++)total+=calc(v,E,D,i).M;
 check("Q normalization",c(C.Q),c(2*D*total),1e-11);
 const t=0.8*uniform()/(1+Math.abs(v[x]-E));
 const R=calc(v,E,D,x,0,t);
 check("deformed Ward",c(R.z[1]),c(norm(R.u)+t*near(x).reduce((a,j)=>a+sq(R.G[j][x]),0)),1e-10);
 assert(Math.sqrt(sq(R.z))>=t/24,"all-neighbor shift");
 // Analytic test multiplier independent of the Cauchy quadrature.
 const b=(dt,dr)=>{let a=calc(v,E,D,x,0,t+dt,dr);return mul(a.B,inv(add(O,sc(2,a.z))));};
 const dt=sc(0.5/eps,sub(b(eps,0),b(-eps,0))), dr=sc(0.5/eps,sub(b(0,eps),b(0,-eps)));
 check("contour derivative",add(dt,mul(I,dr)),sc(-4,mul(R.W,inv(add(O,sc(2,R.z))))),3e-6);
}
// Independent quadrature with a C1 shoulder. Symmetrize ±u at the origin.
const integ=(fun,l,r,N=2048)=>{
 let val=add(fun(l),fun(r));
 for(let k=1;k<N;k++)val=add(val,sc(k%2?4:2,fun(l+(r-l)*k/N)));
 return sc((r-l)/(3*N),val);
};
const core=x=>(1-x)**2*(1+2*x), bump=x=>x*x*(1-x)**2;
const slope=(.5+integ(x=>c((1-core(x))/(1+x)**2),0,1)[0])/integ(x=>c(bump(x)/(1+x)**2),0,1)[0];
const w=x=>core(x)+slope*bump(x);
check("tail moment",c(.5+integ(x=>c((1-w(x))/(1+x)**2),0,1)[0]),Z,1e-11);
function L(z){
 let k=u=>sc(-2/Math.PI,mul(z,inv(sub(O,sc(u*u,mul(z,z))))));
 return sub(O,mul(I,add(integ(k,0,1,16384),integ(x=>sc(w(x),k(1+x)),0,1))));
}
let ratios=[];
for(let r of [2,4,8,16,32,64]){
 let z=[0.6*r,0.8*r], a=L(z), scaled=r**3*Math.sqrt(sq(a));
 ratios.push([r,scaled]);assert(scaled<2,"cubic decay sample");
}
// Test the time-kernel normalization on an independent two-level system.
for(let gap of [0.2,1.3,4]){
 let eta=0.4;
 const q=integ(E=>c(2*eta**2/((E*E+eta**2)*((E-gap)**2+eta**2))),-200,200,65536);
 check("gap integral",q,c(4*Math.PI*eta/(4*eta**2+gap*gap)),8e-8);
}
console.log(JSON.stringify({checks:count,maximumScaledErrors:err,shoulder:slope,scaledMultiplier:ratios},null,2));
