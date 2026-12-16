// Inverse STPP search for a cyclic integer digit encoding.
// Probe (1,b,c), satisfying d<=b<c<=M/2 (negating a step is a shift).
// Keep only a packed best pair and two offsets for each modulus.
// Each output is checked on CPU with the actual six variables.
extern "C" __global__ void wheels(int m,int d,int side,unsigned *count,int2 *carry) {
    int p=blockIdx.x*blockDim.x+threadIdx.x;
    if(p>=side*side)return;
    int b=p%side+d,c=p/side+d;
    if(c<b+d) return;
    for(int z=0;z<d;z++) {
        int v=(z*c-(d-1)*b+2*d*m)%m;
        for(int y=1-d;y<d;y++) {
            if((y||z) && (v<d||v>m-d)) return;
            v+=b;
            if(v>=m)v-=m;
        }
    }
    carry[atomicAdd(count,1U)]=make_int2(b,c);
}

extern "C" __global__ void select_offsets(int m,int d,int words,
    const unsigned *count,const int2 *carry,unsigned long long *win) {
    extern __shared__ unsigned ban[];
    unsigned tid=threadIdx.x;
    for(unsigned ii=blockIdx.x;ii<*count;ii+=gridDim.x) {
        int2 arg=carry[ii];int b=arg.x,c=arg.y;
        for(int j=tid;j<3*words;j+=blockDim.x)ban[j]=0;
        __syncthreads();
        // For one switched endpoint: axis intervals
        // [-2d,-2], [2-d,2d-1], [1,d] and cyclic shifts.
        // For the complementary mask, negate and exchange the last two axes.
        int w=(2*d-1)*(3*d-2)*d;
        for(int j=tid;j<3*w;j+=blockDim.x){
            int role=j/w,x=j-role*w;
            int p=x%(2*d-1)-2*d;
            int q=(x/(2*d-1))%(3*d-2)+2-d;
            int r=x/((2*d-1)*(3*d-2))+1;
            int e=(role==0?p+b*q+c*r:(role==1?r+b*p+c*q:q+b*r+c*p));
            int t=(4*d*m-e)%m;
            atomicOr(ban+role*words+(t>>5),1U<<(t&31));
            int flip=(role==0?p+b*r+c*q:(role==1?q+b*p+c*r:r+b*q+c*p));
            int f=(4*d*m-flip)%m;
            atomicOr(ban+role*words+(f>>5),1U<<(f&31));
        }
        __syncthreads();
        for(int i=tid;i<m;i+=blockDim.x){
            if(ban[i>>5]&(1U<<(i&31)))continue;
            for(int j=0;j<words;j++){
                unsigned set=~ban[words+j];
                while(set){
                    int s=j*32+__ffs(set)-1;set&=set-1;
                    if(s>=m)break;
                    int t=(2*m-i-s)%m;
                    if(!(ban[2*words+(t>>5)]&(1U<<(t&31)))){
                        unsigned long long v=((unsigned long long)b<<48)|((unsigned long long)c<<32)|
                            ((unsigned)i<<16)|(unsigned)s;
                        atomicMin(win,v);
                        j=words;break;
                    }
                }
            }
        }
        __syncthreads();
    }
}
