// SPDX-License-Identifier: MIT
"use strict";
// Integer-only replay, no modules. Run with node scripts/check_primitive_orbits.cjs.
function requireTrue(b){ if (!b) throw new Error("check failed") }
const range = n => Array.from({length:n}, (_,i)=>i);
const pow = [1], log = [-1,0];
for (let i=1; i<15; ++i){
  const v=(pow[i-1]<<1)^(pow[i-1]&8 ? 19:0);
  pow.push(v); log[v]=i;
}
requireTrue(new Set(pow).size===15);
const mul=range(16).map(x=>range(16).map(y=>x && y ? pow[(log[x]+log[y])%15]:0));
const inv=log.map(i=>i===-1 ? 0:pow[(15-i)%15]);
const theta=pow[5], theta2=pow[10], lambda=range(5).map(i=>pow[3*i]);
const digit=(x,i)=>(x>>>(4*i))&15;
const scale = range(16).map(z=>range(4096).map(x=>
  mul[z][x&15] ^ (mul[z][(x>>4)&15]<<4) ^ (mul[z][x>>8]<<8)));
function dot(x,y){
  return mul[x&15][y&15]^mul[(x>>4)&15][(y>>4)&15]^mul[x>>8][y>>8];
}
function norm(x){
  let j=0;
  while(!digit(x,j)) ++j;
  let a=inv[digit(x,j)];
  return scale[a][x&4095]^(mul[a][x>>12]<<12);
}
const normal=new Uint16Array(65536);
for(let x=1;x<normal.length;++x)normal[x]=norm(x);
const points=range(4096).filter(x=>x && x===normal[x]);
const U=[1,16,256,2|(4<<4)|(8<<8)]; // Fixed quotient by (2,4,8,1).
function full(xs){
  const piv=[];
  for(let x of xs){
    while(x){
      const j=31-Math.clz32(x);
      if(!piv[j]){piv[j]=x; break}
      x^=piv[j];
    }
    if(!x)return false;
  }
  return true;
}
function balancedBases(mask,noDC){
  const piv=[], terms=[];
  for (let s=mask;s;s=(s-1)&mask){
    let row=0, col=0, R=[0,0,0];
    for(let r=0;r<3;r++)for(let j=0;j<5;j++)if((s>>(5*r+j))&1){
      row^=1<<r; col^=1<<j; R[r]^=lambda[j];
    }
    if(!((row===0&&col===0)||(noDC&&row===7&&col===31)))continue;
    let z=s;
    while(z){
      let k=31-Math.clz32(z);
      if(!piv[k]){piv[k]=z; terms.push([R[2],R[1]^R[2]]);break}
      z^=piv[k];
    }
  }
  return terms;
}
function rowPairs(mask){
  const res=[];
  for(let r=0;r<3;r++){
    let j0=-1;
    for(let j=0;j<5;j++)if((mask>>(5*r+j))&1){
      if(j0<0)j0=j; else res.push([r,lambda[j]^lambda[j0]]);
    }
  }
  return res;
}
const pop=x=>x.toString(2).replace(/0/g,"").length;
function shift(x){
  let y=0;
  for(let r=0;r<3;r++)for(let j=0;j<5;j++)if(x>>(5*r+j)&1)
    y|=1<<(5*((r+1)%3)+(j+1)%5);
  return y;
}
const masks=range(32768).filter(x=>{
  if(pop(x)!==8)return false;
  for(let y=shift(x);y!==x;y=shift(y))if(y<x)return false;
  return true;
});
const desc=(a,b)=>b.length-a.length;
const tests=masks.map(x=>balancedBases(x,false)).sort(desc);
const extra=masks.map(x=>balancedBases(x,true)).sort(desc);
const pairs=masks.map(rowPairs).sort(desc);
function passes(tests,P){
  const R=U.map((x,i)=>scale[theta2][x]^P[i]);
  for(const T of tests){
    const images=[];
    for(const [d,e] of T)for(let i=0;i<4;i++)
      images.push(scale[d][U[i]]^scale[e][R[i]]);
    if(!full(images))return false;
  }
  return true;
}
// Find every F16 line avoiding the order-five images of primitive-zero,
// row-balanced errors on each mask. A zero image for a nonzero error
// already contradicts the balanced test.
function lines(P){
  const rows=[1,theta,theta2].map(t=>U.map((x,i)=>scale[t][x]^scale[t^mul[t][t]][P[i]]));
  const kill=new Uint8Array(65536);
  let remaining=4369;
  for(const S of pairs){
    const piv=[], K=[0];
    for(const [r,d] of S)for(let i=0;i<4;i++){
      let w=scale[d][rows[r][i]], h=d<<(i*4);
      while(w){
        const j=31-Math.clz32(w);
        if(!piv[j]){piv[j]=[w,h];break}
        w^=piv[j][0]; h^=piv[j][1];
      }
      if(!w){
        requireTrue(h!==0);
        const len=K.length;
        for(let j=0;j<len;j++){
          const y=h^K[j], v=normal[y]; K.push(y);
          if(!kill[v]){kill[v]=1;if(!--remaining)return []}
        }
      }
    }
  }
  return range(65536).filter(i=>i&&normal[i]===i&&!kill[i]);
}
function components(n,l,P,allowed){
  // Each retained fourth-powered V-coordinate is the new binary alphabet.
  // Verify that the U row space consists of the stated two power functions.
  const xs=U.map(x=>dot(l,x));
  requireTrue(full(xs));
  const G=U.map((x,i)=>x^P[i]);
  const exps=[1,2,4,8];
  const powers=exps.map(t=>xs.map(x=>pow[log[x]*t%15]));
  const us=[];
  for(let k=0;k<4;k++){
    let v=0;
    for(let x=1;x<16;x++){
      let z=0,q=0;
      for(let i=0;i<4;i++)if(x>>i&1){z^=xs[i];q^=G[i]}
      v^=scale[inv[pow[log[z]*exps[k]%15]]][q];
    }
    if(v)us.push([exps[k],v]);
  }
  requireTrue(us.length===2 && norm(us[0][1])!==norm(us[1][1]));
  const dropped=allowed.map(x=>{
    const nonzero=exps.filter((_,j)=>powers[j].reduce((s,b,i)=>s^mul[b][digit(x,i)],0));
    requireTrue(nonzero.length===1);return nonzero[0];
  });
  const first = n===3185 && l===2481;
  requireTrue(first || (n===3937 && l===3793));
  requireTrue(us.map(x=>x[0]).join() === (first ? "4,8" : "2,4"));
  requireTrue(dropped.sort().join() === (first ? "1,4,8" : "1,2,4"));
  console.log("split, primitive powers, missing order-five powers",n,l,us.map(x=>x[0]),dropped);
}
let split=0, basic=0, noDC=0, lost=0;
for(const n of points)for(const l of points){
  if(!dot(l,n))continue;
  ++split;
  const P=U.map(x=>scale[mul[dot(l,x)][inv[dot(l,n)]]][n]);
  if(!passes(tests,P))continue;
  ++basic;
  const nd=passes(extra,P), allowed=lines(P);
  if(nd)++noDC;
  if(allowed.length)++lost;
  if(nd||allowed.length){
    requireTrue(nd && allowed.length===3);
    components(n,l,P,allowed);
  }
}
console.log("masks, splittings, basic, no DC, fifth-mode loss",masks.length,split,basic,noDC,lost);
requireTrue(masks.length===429 && split===69888 && basic===52 && noDC===2 && lost===2);
