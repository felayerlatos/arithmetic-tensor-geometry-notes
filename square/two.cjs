// Is the two-copy, e5-filtered table a 2+4 split over F_2? See TWO.md.
// The diagonal matrix is indexed by (x,u),(v,y). We try two terms
// A_j(x,y) R_j(v,u) and test if the residual matrix has rank <= 4.
// No solver, no floating point, no downloaded input.
'use strict';
const assert = require('node:assert/strict');

const diag = Array.from({length:4}, (_,x) => {
    let mask=0;
    for(let u=0; u<4; ++u) if(!(x&u)) mask |= 1<<(5*u);
    return mask;
});
assert.deepEqual(diag, [0x8421, 0x0401, 0x0021, 0x0001]);

// A_x or R_v: two four-bit vectors, low nibble first. Each 4x4 block
// is stored in 16 bits; bit (4*u+y) is row u, column y.
const cross = new Uint16Array(65536);
function dot(a,r,y,u){
    return ((a>>y)&(r>>u)&1) ^ ((a>>(y+4))&(r>>(u+4))&1);
}
for(let a=0;a<256;++a) for(let r=0;r<256;++r)
    for(let y=0;y<4;++y) for(let u=0;u<4;++u)
        cross[256*a+r] |= dot(a,r,y,u) << (4*u+y);

// A compact basis: pivot = highest set bit. Every new row loses all
// earlier pivot bits, hence it is zero iff in the span of preceding rows.
const basis = new Uint16Array(16);
function rank(h){
    let size=0;
    for(let i=0;i<4;i++,h>>=4) {
        let row=h&15;
        for(let j=0;j<size;j++)row=Math.min(row,row^basis[j]);
        if(row) basis[size++]=row;
    }
    return size;
}
const ranks=Uint8Array.from({length:65536},(_,i)=>rank(i));
const transpose = h => {
    let t=0;
    for(let x=0;x<4;x++) for(let y=0;y<4;y++)
        t |= ((h>>(x*4+y))&1)<<(y*4+x);
    return t;
};

// The first matched pair (A_0,R_0) has 16 bits. Generate every orbit
// under the two elementary basis changes and simultaneous transpose.
function anchors(){
    const families = [[],[],[],[],[]], seen=new Uint8Array(65536);
    for(let pair=0;pair<65536;pair++){
        if(seen[pair])continue;
        const m=ranks[cross[pair]^diag[0]];
        const stack=[pair];
        while(stack.length){
            const t=stack.pop(); if(seen[t])continue;
            seen[t]=1;
            const swap=((t&0x0f0f)<<4)|((t&0xf0f0)>>4);
            const shear=t^((t&0x0f00)<<4)^((t&0xf0)>>4);
            const flip=(t>>8)|((t&255)<<8);
            assert.equal(cross[t],cross[swap]);
            assert.equal(cross[t],cross[shear]);
            assert.equal(transpose(cross[t]),cross[flip]);
            stack.push(swap,shear,flip);
        }
        families[m].push(pair);
    }
    assert(seen.every(x=>x===1));
    assert.deepEqual(families.map(x=>x.length), [0,0,290,3030,2291]);
    return families;
}

// Reduce the first four rows of a block. Cache them by the choice of
// R_i (column block); then test the four additional rows of index i.
function candidates(z,i){
    const h=cross[z]^diag[0], full=diag[i], ans=[];
    for(let r=0;r<256;r++){
        const B=cross[(z&0xff00)|r];
        let k=0;
        for(let u=0;u<16;u+=4){
            let v=((h>>u)&15)|(((B>>u)&15)<<4);
            for(let j=0;j<k;j++)v=Math.min(v,v^basis[j]);
            if(v)basis[k++]=v;
        }
        next: for(let a=0;a<65536;a+=256){
            const C=cross[a|(z&255)], D=cross[a|r]^full;
            let s=k;
            for(let u=0;u<16;u+=4){
                let v=((C>>u)&15)|(((D>>u)&15)<<4);
                for(let j=0;j<s;j++)v=Math.min(v,v^basis[j]);
                if(v){if(s===4)continue next;basis[s++]=v;}
            }
            ans.push(a|r);
        }
    }
    return ans;
}

const A=new Uint16Array(4),R=new Uint16Array(4);
function place(i,p){A[i]=p&0xff00;R[i]=p&255;}
// Full rank test for the first k paired indices (k = 3,4).
function fits(k) {
    let sz=0;
    for(let i=0;i<k;i++){
        const s=A[i];
        let v0=cross[s|R[0]]^(i===0?diag[0]:0),v1=cross[s|R[1]]^(i===1?diag[1]:0);
        let v2=cross[s|R[2]]^(i===2?diag[2]:0),v3=k===4?cross[s|R[3]]^(i===3?diag[3]:0):0;
        for(let u=0;u<4;u++){
            let x=(v0&15)|((v1&15)<<4)|((v2&15)<<8)|((v3&15)<<12);
            v0>>=4;v1>>=4;v2>>=4;v3>>=4;
            for(let j=0;j<sz;j++)x=Math.min(x,x^basis[j]);
            if(x){if(sz===4)return false;basis[sz++]=x;}
        }
    }
    return true;
}

// Independent check without packed rows. Standard leftmost-pivot
// elimination. Run this only on a small set including positive cases.
function plain(ids,order=[0,1,2,3]){
    const n=4*ids.length;
    const rows = Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
        const x=i>>2,u=i%4,v=j>>2,y=j%4;
        let b=+(x===v && y===u && !(order[x]&y));
        for(let c=0;c<2;++c)
            b+= ((ids[x]>>(8+4*c+y))&1) * ((ids[v]>>(4*c+u))&1);
        return b%2;
    }));
    let s=0;
    for(let j=0;j<n;j++){
        const p=rows.findIndex((r,i)=>i>=s && r[j]===1);
        if(p<0)continue;
        [rows[s],rows[p]]=[rows[p],rows[s]];
        for(let i=s+1;i<n;++i) if(rows[i][j])
            for(let t=j;t<n;++t)rows[i][t]^=rows[s][t];
        ++s;
    }
    return s;
}

function check(){
    let positive=0;
    for(const z of [0,0x0101,0x2121,0x1248,0x4218,0xa444]){
        assert.equal(rank(cross[z]^diag[0]),plain([z]));
        for(const i of [1,2,3]){
            const list=candidates(z,i);
            const probes=[0,1,63,0x2401,0xff07,0xffff,...list.slice(0,2)];
            for(const p of probes){
                const ok=plain([z,p],[0,i])<=4;
                assert.equal(list.includes(p),ok);
                if(ok)++positive;
            }
        }
    }
    assert(positive>0);
    for(const ids of [[0,0,0,0],[0x2121,0x0101,0x0202,0x0303],[1,4364,812,2]]){
        ids.forEach((p,i)=>place(i,p));
        for(const k of [3,4])assert.equal(fits(k),plain(ids.slice(0,k))<=4);
    }
}

function run(m,family) {
    let pairs=0,passed=0,final=0,survived=0,counted=0;
    for(const z of family){
        const l1=candidates(z,1);
        if(!l1.length)continue;
        const l2=candidates(z,2);
        if(!l2.length)continue;
        pairs+=l1.length*l2.length;
        let l3=null;
        place(0,z);
        for(const p of l1){
            place(1,p);
            for(const q of l2){
                place(2,q);
                if(!fits(3))continue;
                if(passed<3)assert(plain([z,p,q])<=4);
                passed++;
                if(l3===null)l3=candidates(z,3);
                final+=l3.length;
                for(const r of l3){
                    place(3,r);
                    if(counted<2){
                        assert.equal(fits(4),plain([z,p,q,r])<=4);
                        ++counted;
                    }
                    if(fits(4)){
                        console.error('Possible witness',z,p,q,r);
                        survived++;
                    }
                }
            }
        }
    }
    const row=[m,family.length,pairs,passed,final,survived];
    console.log('Two-copy 2+4:',row.join(' '));
    return row;
}

check();
const classes=anchors();
const result=[2,3,4].map(m=>run(m,classes[m]));
assert.deepEqual(result, [
  [2,290,108780950,1985,3450274,0],
  [3,3030,37635070,1812,1981156,0],
  [4,2291,70515,6,1238,0],
]);
console.log('Two-copy 2+4: no such split over F2 (all paired blocks; first-pair symmetries).');
