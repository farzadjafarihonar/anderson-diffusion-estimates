"use strict";
// Exact Gaussian rational arithmetic. A triple (a,b,c) represents (a+i b)/c.
// No random seed, packages, files, subprocesses or external libraries.
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r;}return a;}
function z(a,b=0n,c=1n){
  if(c===0n)throw Error("zero denominator");
  const q=(c<0n?-1n:1n)*gcd(gcd(a,b),c);
  return [a/q,b/q,c/q];
}
const O=z(1n), Z=z(0n), M=z(-1n), I=z(0n,1n), N=k=>z(BigInt(k)),
 p=k=>k>=0?z(1n<<BigInt(k)):z(1n,0n,1n<<BigInt(-k)),
 add=([a,b,c],[d,e,f])=>z(a*f+c*d,b*f+c*e,c*f),
 neg=([a,b,c])=>[-a,-b,c], sub=(x,y)=>add(x,neg(y)),
 mul=([a,b,c],[d,e,f])=>z(a*d-b*e,b*d+a*e,c*f),
 inv=([a,b,c])=>z(a*c,-b*c,a*a+b*b),
 div=(x,y)=>mul(x,inv(y)), sq=x=>mul(x,x), conj=([a,b,c])=>[a,-b,c],
 norm2=x=>mul(x,conj(x)), re=([a,b,c])=>z(a,0n,c), im=([a,b,c])=>z(b,0n,c),
 eq=(x,y)=>x.every((a,i)=>a===y[i]), le=([a,b,c],[d,e,f])=>{if(b||e)throw Error("complex order");return a*f<=d*c;},
 vec=(n,fn)=>Array.from({length:n},(_,i)=>fn(i)), mat=(n,fn)=>vec(n,i=>vec(n,j=>fn(i,j))),
 sum=v=>v.reduce(add,Z), dot=(v,w)=>sum(v.map((x,j)=>mul(x,w[j]))), norm=v=>sum(v.map(norm2)),
 at=(a,j)=>a.map(row=>row[j]), mv=(a,x)=>a.map(row=>dot(row,x)),
 minor=(a,ix)=>ix.map(i=>ix.map(j=>a[i][j]));
let checks=0;
function test(b,label){if(!b)throw Error(label);checks++;}
function solve(A){
 const n=A.length, W=A.map((row,i)=>row.concat(vec(n,j=>i===j?O:Z)));
 let det=O;
 for(let j=0;j<n;j++){
   const h=W[j][j]; det=mul(det,h);
   W[j]=W[j].map(u=>div(u,h));
   for(let i=0;i<n;i++)if(i!==j){
     const x=W[i][j];
     W[i]=W[i].map((u,k)=>sub(u,mul(x,W[j][k])));
   }
 }
 return {G:W.map(row=>row.slice(n)),det};
}
function star(v,D,t){
 return mat(v.length,(i,j)=>i===j ? sub(v[i],mul(I,i===0?D:add(D,t))) : i*j===0?M:Z);
}
function weight(G,B,C){return sum(B.map(j=>norm(mv(C,at(G,j)))));}
const results=[];
for(let nLeaves=1;nLeaves<=6;nLeaves++)for(let mode=0;mode<=(nLeaves<=3?1:0);mode++){
 const n=1+nLeaves, ix=vec(n,i=>i), B=ix.slice(1), t=p(-500), D=p(mode?-710:-500);
 const v=ix.map(i=>mode?(i===0?N(1):mul(N(i%3-1),p(-504))):Z);
 const H=star(v,D,t), {G,det}=solve(H);
 test(le(norm2(G[0][0]),p(-996)),"target event");
 for(let i of ix)for(let j of ix)test(eq(dot(H[i],at(G,j)),i===j?O:Z),"exact inverse");
 let T=Z;
 for(let i of B)for(let j of B)if(le(T,norm2(G[i][j])))T=norm2(G[i][j]);
 // Pick the principal minor using complementary minors of H.
 let best=Z,J=[];
 for(let mask=0;mask<2**nLeaves;mask++){
   let K=B.filter(i=>mask&(1<<(i-1))), rest=ix.filter(i=>!K.includes(i));
   const score=mul(norm2(div(solve(minor(H,rest)).det,det)),p(-750*K.length));
   if(le(best,score)){best=score;J=K;}
 }
 const C=mat(n,(i,j)=>z(BigInt((i*3+j*5)%7-3),BigInt((i+j)%3-1)));
 const W=weight(G,B,C);
 if(le(T,p(980))){
    test(nLeaves===1,"case I");
    const weights=[M,O].map(sign=>{
      const u=v.slice();u[1]=add(u[1],mul(sign,p(-495)));
      const G2=solve(star(u,D,t)).G;
      test(eq(sub(G2[0][0],G[0][0]),neg(mul(sub(u[1],v[1]),mul(G[0][1],G2[0][1])))),"diameter identity");
      return weight(G2,B,C);
    });
    test(le(W,sum(weights)),"case I comparison");
    results.push({leaves:nLeaves,mode,branch:"I"});continue;
 }
 test(J.length===nLeaves-1,"rank");
 const R=ix.filter(i=>!J.includes(i)), K=minor(G,J), F=solve(K).G, B0=solve(minor(H,R)).G;
 const G0=mat(n,(i,j)=>J.includes(i)||J.includes(j)?Z:B0[R.indexOf(i)][R.indexOf(j)]);
 const A=ix.map(i=>J.map(j=>J.includes(i)?(i===j?O:Z):neg(dot(G0[i],at(H,j)))));
 for(let i of ix)for(let j of ix)test(eq(G[i][j],add(G0[i][j],dot(A[i],mv(K,A[j])))),"Schur identity");
 for(let row of F)for(let f of row)test(le(norm2(f),p(-749)),"pivot inverse");
 for(let k of B.filter(i=>!J.includes(i)))for(let j=0;j<J.length;j++){
    const replaced=J.slice();replaced[j]=k;
    test(eq(div(solve(minor(G,replaced)).det,solve(K).det),add(sq(A[k][j]),mul(G0[k][k],F[j][j]))),"exchange");
    test(le(norm2(A[k][j]),N(2)),"exchange bound");
 }
 if(J.length===1){
   const y=J[0], k=R[1], a=at(A,0), pole=sub(v[y],inv(K[0][0]));
   test(le(norm2(G0[0][0]),mul(N(16),p(-972))),"deleted diagonal");
   test(le(div(O,N(144)),norm2(G0[0][k])),"second neighbor");
   const tests=[];
   for(let sign of [M,O]){
     const h=mul(sign,p(-435)), u=v.slice();u[k]=add(u[k],h);
     const G1=solve(star(u,D,t)).G, a1=at(G1,y).map(b=>div(b,G1[y][y]));
     const pole1=sub(u[y],inv(G1[y][y]));
     const den=add(O,mul(h,G0[k][k]));
     test(eq(pole1,sub(pole,div(mul(h,sq(a[k])),den))),"moving pole");
     for(let i of ix)test(eq(a1[i],sub(a[i],div(mul(h,mul(a[k],G0[i][k])),den))),"moving column");
     test(eq(im(pole1),sum(ix.map(i=>mul(i?add(D,t):D,norm2(a1[i]))))),"width identity");
     test(le(im(pole1),mul(N(36),p(-490))),"width estimate");
     test(le(p(-880),norm2(sub(pole1,pole))),"large motion");
     u[y]=add(re(pole1),p(-490));
     const moved=solve(star(u,D,t)).G;
     tests.push(weight(moved,B,C));
   }
   test(le(mul(p(-28),W),sum(tests)),"recentered two-sided test");
   results.push({leaves:nLeaves,mode,branch:"III",rank:J.length});
 }else{
   const norms=J.map((j,i)=>norm(mv(C,at(A,i))));
   let q=0;for(let i=1;i<J.length;i++)if(le(norms[q],norms[i]))q=i;
   const u=v.slice(); J.forEach((j,i)=>u[j]=add(v[j],i===q?p(-375):p(-50)));
   const G1=solve(star(u,D,t)).G, col=at(minor(G1,J),q);
   test(le(p(746),norm2(col[q])),"large moved column");
   test(le(mul(p(740),sum(norms)),norm(mv(C,at(G1,J[q])))),"cluster competing box");
   results.push({leaves:nLeaves,mode,branch:"II",rank:J.length});
 }
}
console.log(JSON.stringify({arithmetic:"exact rational real and imaginary parts",checks,results},null,2));
