// Section 3. Local permutation bounds on the closed three-color simplex.
// Test A uses y=3Y/2. Test B (alt) requires Y<=5/12.
constexpr int n=3;
#include "relations.hpp"
using Cell = array<V,n>;
constexpr int B=6;            // 00,01,02,11,12,22
using Co = array<int,B>;      // normalized quadratic coefficients times D^2
int cellDen, S, hi[M], mult[B], groupId[B][B];
Co coeff[M];
VI masks;
int leaves=0, modes[2]={}, deepest=0;

bool canonical(int r) {
    V p{0,1,2,3};
    do {
        if(permute(r,p,false)<r || permute(r,p,true)<r) return false;
    } while(next_permutation(p.begin(),p.begin()+n));
    return true;
}

// Could the i threshold be strictly exceeded, assuming X,Y>0?
// For each false return the code exhibits a nonpositive coefficient vector.
bool possible(int h, int i, int k, bool alt, int U, int d) {
    auto &I=coeff[i], &X=coeff[h], &Y=coeff[S];
    auto positive=[&](ll a,ll b,ll c) {
        for(int z=0;z<B;z++) if(a*I[z]+b*X[z]+c*Y[z]>0) return true;
        return false;
    };
    if(alt) return positive(3,4*k-7,0);
    // Bound Y by U/d, and for k=1 relax to I>0.
    if(!positive(8*d-6*U, k==1 ? 0 : 4*(k-2)*d+6*U, 0)) return false;
    // X(3Y/2)/(2(2-3Y/2)) <= 3Y/16 by X+Y<=1/2. Add nonnegative multiples of Y.
    for(int b=0;b<=20;b++) if(!positive(32,16*k-32,6*k+4*b)) return false;
    // Direct quartic Q=4[(I-X)(2-3Y/2)+kX]. First test each unordered
    // product of two quadratic basis terms separately for Q+bY/4.
    auto term=[&](int z,int w) -> ll {
        return ll(I[z]-X[z])*(8*d-6*Y[w])+ll(4*k)*d*X[z];
    };
    for(int b=0;b<=20;b++) {
        bool pos=false;
        for(int z=0;z<B&&!pos;z++) for(int w=z;w<B;w++) {
            if(4*(term(z,w)+term(w,z))+ll(b)*d*(Y[z]+Y[w])>0) {
                pos=true;
                break;
            }
        }
        if(!pos) return false;
    }
    // Combine equal monomials of Q. The index encodes exponents in base 5.
    ll mon[101]={};
    for(int z=0;z<B;z++) for(int w=0;w<B;w++)
        mon[groupId[z][w]]+=term(z,w)*mult[z]*mult[w];
    for(ll a:mon) if(a>0) return true;
    return false;
}

bool joint(int h,int i,int j) {
    // Failure for both masks at k=4 requires a positive combination
    // for every choice below. The coefficient on Y is u/6.
    for(int b:{1,2}) for(int c:{1,2}) for(int u:{4,6,9,12}) {
        // For u=4 only, prove 3X/(2-3Y/2)<=u/6 on the current cell.
        if (u==4) {
            bool ok=true;
            for (int z=0;z<B;z++) if(36*coeff[h][z]+3*u*coeff[S][z]>4*u*cellDen) ok=false;
            if(!ok) continue;
        }
        int z=0;
        for(;z<B;z++)
            if(6*(b*coeff[i][z]+c*coeff[j][z])+
               (b+c)*(6*coeff[h][z]+u*coeff[S][z])>0) break;
        if(z==B) return false;
    }
    return true;
}

bool local(int h, bool alt, int d) {
    int U=min(hi[S],(d+1)/2);
    VI list;
    for(int i:masks) if(possible(h,i,4,alt,U,d)) {
        list.push_back(i);
        for(int j:list) {
            int k=missing(h,i,j);
            if(k<=int(alt)) continue;
            if(!possible(h,i,k,alt,U,d)||!possible(h,j,k,alt,U,d)) continue;
            if(!alt && k==4 && !joint(h,i,j)) continue;
            return false;
        }
    }
    return true;
}

bool certify(const Cell &C) {
    int D=accumulate(C[0].begin(),C[0].end(),0);
    // |quadratic entry|<=D^2, |term|<=44 D^4, at most 81 ordered
    // contributions. With D<=1536 these fit in signed 64-bit arithmetic.
    assert(D>0 && D<=1536);
    for(auto v:C) assert(accumulate(v.begin(),v.end(),0)==D && v[3]==0
                         && *min_element(v.begin(),v.end())>=0);
    int d=D*D,z=0;cellDen=d;
    Co entries[N];
    int code[B];
    constexpr int pw[]={1,5,25};
    for(int i=0;i<n;i++) for(int j=i;j<n;j++) {
        for(int a=0;a<n;a++) for(int b=0;b<n;b++)
            entries[a*n+b][z]=C[i][a]*C[j][b]+C[i][b]*C[j][a];
        mult[z]=i==j?1:2;
        code[z++]=pw[i]+pw[j];
    }
    assert(z==B);
    for(int i=0;i<B;i++) for(int j=0;j<B;j++) groupId[i][j]=code[i]+code[j];
    auto calc=[&](int r) {
        auto &w=coeff[r];
        w.fill(-d);
        for(int a=r;a;a&=a-1) {
            const Co &v=entries[__builtin_ctz(a)];
            for(int b=0;b<B;b++) w[b]+=v[b];
        }
        hi[r]=*max_element(w.begin(),w.end());
    };
    calc(S);
    if(hi[S]<=0) return true;
    for(int i:masks) calc(i);
    for(int h:masks) if(hi[h]>0) {
        // Remove cells where X and Y cannot both be positive.
        bool accept=true;
        for(int t=1;t<=8;t++) {
            int b=0;
            for(;b<B;b++) if(4*coeff[h][b]+t*coeff[S][b]>0) break;
            if(b==B) {accept=false;break;}
        }
        if(!accept) continue;
        if(local(h,false,d)) modes[0]++;
        else if(12LL*hi[S]<=5LL*d && local(h,true,d)) modes[1]++;
        else return false;
    }
    return true;
}

void visit(Cell C,int depth) {
    if(certify(C)) {leaves++;deepest=max(deepest,depth);return;}
    assert(depth<8);
    int best=-1,u=0,v=1;
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) {
        int dist=0;
        for(int k=0;k<n;k++) {
            int t=C[a][k]-C[b][k];
            dist+=t*t;
        }
        if(dist>best) {best=dist;u=a;v=b;}
    }
    V mid{};
    for(int l=0;l<n;l++) mid[l]=C[u][l]+C[v][l];
    for(auto &row:C) for(int &x:row) x*=2;
    Cell other=C;
    C[u]=mid;
    other[v]=mid;
    visit(C,depth+1);
    visit(other,depth+1);
}

int main() {
    int count=0;
    for(S=1;S<M;S++) {
        if(!canonical(S)) continue;
        build(S);
        masks.clear();
        for(int i=0;i<M;i++) {
            bool ok=true;
            for(int t=i;t;t&=t-1) if(graph[__builtin_ctz(t)]&i) {ok=false;break;}
            if(ok) masks.push_back(i);
        }
        if(S==79) {
            // Sort the weights first on this star. All six orders are covered.
            V p{0,1,2,3};
            do {
                Cell E{};
                for(int i=0;i<n;i++) for(int j=0;j<=i;j++) E[i][p[j]]=6/(i+1);
                visit(E,0);
            } while(next_permutation(p.begin(),p.begin()+n));
        } else {
            Cell C{};
            for(int i=0;i<n;i++) C[i][i]=1;
            visit(C,0);
        }
        count++;
    }
    assert(count==73 && modes[0]>0 && modes[1]>0);
    assert(leaves==319 && deepest==8);
    cout<<"PASS C=3 all weights, "<<count<<" partner orbits, "<<leaves
        <<" closed simplices, max depth "<<deepest<<"\n";
}
