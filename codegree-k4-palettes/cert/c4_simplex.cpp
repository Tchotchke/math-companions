// Section 3. Local permutation bounds on the closed four-color simplex.
constexpr int n=4;
#include "relations.hpp"

using Cell=array<V,n>;
using Co=array<int,10>;
// U contains all maximal masks compatible with the current partner S.
VI U;
int S,d,upper,orderArc[16];
Co val[M];
bool known[M];
int hi[M];
ll cells=0,states=0,leaves=0,used[5]={};
int deepest=0;
int badH,badI,badJ,badK;

// A discarded vertex still eligible at a leaf witnesses non-maximality.
void maximalSets(int a,int free,int removed) {
    if(!free) {
        if(!removed) U.push_back(a);
        return;
    }
    int v=__builtin_ctz(free);
    free ^= 1<<v;
    maximalSets(a|(1<<v),free&~graph[v],removed&~graph[v]);
    maximalSets(a,free,removed|(1<<v));
}

// Lazy quadratic coefficients, with common denominator d.
Co& get(int r) {
    Co &x=val[r];
    if(!known[r]){
        Co &y=get(r&(r-1)),&z=val[r&-r];
        for(int i=0;i<10;i++) x[i]=y[i]+z[i]+d;
        hi[r]=*max_element(x.begin(),x.end());
        known[r]=true;
    }
    return x;
}

// Is there a point with X,Y>0? A negative answer proves exclusion.
bool heavy(int h){
    const Co& X=get(h);
    if(hi[h]<=0)return false;
    for(int c:{4,2,8,1,12,16,3,6}){
        int i=0;
        for(;i<10;i++) if(4*X[i]+c*val[S][i]>0)break;
        if(i==10)return false;
    }
    return true;
}

// Cache individual threshold checks only within one Check object.
int tr[M],cache[M],stamp;
int dot(int a,int b) {
    int r=0;
    for(int t=a;t;t&=t-1) {
        int i=__builtin_ctz(t);
        r|=((b>>((i%4)*4))&15)<<((i/4)*4);
    }
    return r;
}

struct Rule {
    int ceiling,first,mult;
    int numerator[5],sumMult,sumNumerator[5];
};
constexpr Rule rules[]={
    {2,1,8,{},0,{}}, // A, handled separately
    {2,2,3,{0,0,-1,-5,-9},0,{}}, // B
#define ROW(mode,cap,k,m,a,b,c,d,s,e,f,g,h) {cap,k,m,{0,a,b,c,d},s,{0,e,f,g,h}},
#include "c4_thresholds.inc"
#undef ROW
};

// Check all H between l and h, with k or more allowable permutations.
// A true result from possible() permits further search. A false result
// proves the one-mask inequality. A true joint() proves the pair passes.
struct Check{
    int l,h,k; int now;
    int alt;
    Co b;
    int mult;
    Check(int lo,int high,int t,int mode):l(lo),h(high),k(t),alt(mode){
        get(l);get(h);now=++stamp;
        mult=rules[alt].mult;
        if(alt){
            int a=-rules[alt].numerator[k];
            for(int i=0;i<10;i++)b[i]=a*val[a<0?l:h][i];
        } else {
            for(int i=0;i<10;i++)b[i]=k==1?0:4*(k-2)*val[h][i]+k*val[S][i];
        }
    }
    bool possible(int r)const{
        if(cache[r]==now)return true;
        if(cache[r]==-now)return false;
        bool ans=possible0(r);
        cache[r]=ans?now:-now;
        return ans;
    }
    bool possible0(int r)const{
        const auto& z=get(r);
        if(k==1 && hi[r]<=0)return false;
        for(int c:{0,4,8,2,12,16}){
            int i=0;
            for(;i<10;i++)if(mult*z[i]+b[i]+c*val[S][i]>0)break;
            if(i==10)return false;
        }
        if(!alt){
            int i=0;
            for(;i<10;i++) if(ll(2*d-upper)*z[i]+ll((k-2)*d+upper)*val[k==1?l:h][i]>0)break;
            if(i==10)return false;
            if(k>=2){
                int X=hi[h];
                for(int c:{0,1,2,4,8,12,16,20}){
                    int j=0;
                    for(;j<10;j++){
                        ll z0=8*z[j]+4*(k-2)*val[h][j]+c*val[S][j];
                        if((2*d-upper)*z0+4LL*k*X*val[S][j]>0)break;
                    }
                    if(j==10)return false;
                }
            }
        }
        return true;
    }

    static constexpr int weights[7][2]={{1,1},{1,2},{2,1},{1,3},{3,1},{2,3},{3,2}};
    bool joint(int i,int j)const{
        const Co &I=get(i),&J=get(j);
        if(alt>=2){
            int a=-rules[alt].sumNumerator[k];
            int m=rules[alt].sumMult;
            for(int c:{0,2,3,4,6,8,12,16,18,24,32,36,48,72}){
                int v=0;
                for(;v<10;v++)
                    if(m*(I[v]+J[v])+a*val[a<0?l:h][v]+ll(c)*val[S][v]>0)break;
                if(v==10)return true;
            }
        }
        for(auto w:weights) {
            int x=w[0],y=w[1];
            for(int c:{0,2,4,6,8,10,12,16,24,32}){
                int v=0;
                for(;v<10;v++)if(mult*(x*I[v]+y*J[v])+ll(x+y)*(b[v]+c*val[S][v])>0)break;
                if(v==10)return true;
            }
        }
        if(alt==2){
            for(int c:{1,3,5,6,7,9,10,11,12,13,14,15,20,24,28}){
                for(auto x:{i,j}){
                    const auto &z=get(x);int v=0;
                    for(;v<10;v++)if(mult*z[v]+b[v]+c*val[S][v]>0)break;
                    if(v==10)return true;
                }
            }
        }
        // Quartic coefficient test on products of quadratic basis terms.
        if(!alt && k>=2){
            for(auto x:{i,j}){
                const auto &z=get(x);const auto &X=val[h],&Y=val[S];
                for(int c:{0,1,2,3,4,6,8,12,16}){
                    bool pos=false;
                    for(int v=0;v<10 && !pos;v++)for(int w=v;w<10;w++){
                        ll L=ll(2*d-Y[v])*(z[w]-X[w])+ll(d)*k*X[w];
                        ll R=ll(2*d-Y[w])*(z[v]-X[v])+ll(d)*k*X[v];
                        if(8*(L+R)+ll(c)*d*(Y[v]+Y[w])>0){pos=true;break;}
                    }
                    if(!pos)return true;
                }
            }
        }
        for(int r:{i,j})for(int f:{1,2,3,4,6,8,12,16,24,32}){
            for(int c:{0,2,4,8,12,16,24}){
                int v=0;
                for(;v<10;v++)if(mult*val[r][v]+b[v]+f*val[h][v]+c*val[S][v]>0)break;
                if(v==10)return true;
            }
        }
        return false;
    }
    bool pair(int a,int p,int q) const {

        // p and a are fixed and free entries of I. q is a maximal J.
        if(!possible(p|a))return true;
        // at least k of six triangles have to be missing
        int A=dot(l,p),B=dot(p,l),C=dot(tr[l],p),E=dot(l,tr[p]);
        int masks[]={A,B,C,tr[C],E,tr[E]};
        int avail=0;
        for(int i=0;i<6;i++)if(possible(q&~masks[i]))avail|=1<<i;
        if(__builtin_popcount(avail)<k)return true;
        for(int z=avail;z;z=(z-1)&avail)if(__builtin_popcount(z)==k){
            int j=q;
            for(int t=z;t;t&=t-1)j&=~masks[__builtin_ctz(t)];
            if(!possible(j))continue;
            if(!possible(p)||joint(p,j)){
                if(possible(p)&&joint(p|a,j))continue;
                if(!a)continue;
                for(int x:orderArc)if(a&x)return pair(a^x,p|x,q)&&pair(a^x,p,q);
                assert(false);
            }
            if(missing(l,p,j)>=k){
                badI=p;badJ=j;badK=k;return false;
            }
            // The reversal cap may force a fifth absence. Cover all six
            // choices, testing the entire remaining I interval or splitting.
            if(k==4)for(int m:masks)if(possible(j&~m)&&missing(l,p,j&~m)>=k){
                if(joint(p|a,j&~m))continue;
                if(joint(p,j&~m)){
                    for(int x:orderArc)if(a&x)return pair(a^x,p|x,q)&&pair(a^x,p,q);
                    assert(false);
                }
                badI=p;badJ=j&~m;badK=k;return false;}
        }
        return true;
    }
    bool test()const{
        for(unsigned i=0;i<U.size();i++) if(possible(U[i])){
            for(unsigned j=0;j<=i;j++)if(possible(U[j])&&!pair(U[i],0,U[j]))return false;
        }
        return true;
    }
};
bool local(int h,int free){
    if(!heavy(h))return true;
    ++states;
    int l=h^free;
    get(l);
    if(hi[l]>0) {
        for(int mode:{0,2,4,3,1}){
            if(mode && free && !heavy(l))break;  // split H instead
            if(mode>=2 && rules[mode].ceiling*upper>d)continue;
            bool ok=true;
            for(int k=rules[mode].first;k<=4;k++)
                if(!Check(l,h,k,mode).test()){ok=false;break;}
            if(ok){++used[mode];return true;}
        }
    }
    for(int x:orderArc)if(free&x)return local(h,free^x)&&local(h^x,free^x);
    badH=h;
    return false;
}
bool certify(const Cell &C) {
    ++cells;
    int D=accumulate(C[0].begin(),C[0].end(),0);
    assert(0<D && D<=4096);
    for(auto v:C)assert(accumulate(v.begin(),v.end(),0)==D && *min_element(v.begin(),v.end())>=0);
    d=D*D;
    fill(known,known+M,false);
    known[0]=true;val[0].fill(-d);hi[0]=-d;
    int score[16];
    for(int i=0;i<16;i++){
        int a=i/4,b=i%4,r=1<<i,t=0;
        for(int j=0;j<n;j++)for(int k=j;k<n;k++)
            val[r][t++]=C[j][a]*C[k][b]+C[k][a]*C[j][b]-d;
        known[r]=true;
        hi[r]=*max_element(val[r].begin(),val[r].end());
        score[i]=accumulate(val[r].begin(),val[r].end(),0);
        orderArc[i]=r;
    }
    get(S);
    if(hi[S]<=0)return true;
    upper=min(hi[S],(d+1)/2);
    sort(orderArc,orderArc+16,[&](int x,int y){return score[__builtin_ctz(x)]>score[__builtin_ctz(y)];});
    for(int h:U) if(!local(h,h))return false;
    return true;
}
bool visit(Cell C,int depth){
    int g=0;
    for(auto &row:C)for(int x:row)g=gcd(g,x);
    if(g>1)for(auto &row:C)for(int &x:row)x/=g;
    deepest=max(deepest,depth);
    if(certify(C)){++leaves;return true;}
    int best=-1,u=0,v=1;
    for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){
        int dist=0;
        for(int k=0;k<4;++k){int x=C[i][k]-C[j][k];dist+=x*x;}
        if(dist>best){best=dist;u=i;v=j;}
    }
    if(depth>=24||accumulate(C[0].begin(),C[0].end(),0)>2048){
        cerr<<"open S "<<S<<" H,I,J,k "<<badH<<" "<<badI<<" "<<badJ<<" "<<badK<<"\n";
        for(auto v0:C){for(int a:v0)cerr<<a<<" ";cerr<<"\n";}
        return false;
    }
    V mid{};
    for(int k=0;k<n;++k)mid[k]=C[u][k]+C[v][k];
    for(auto &v0:C)for(int &x:v0)x*=2;
    Cell E=C;C[u]=mid;E[v]=mid;
    return visit(C,depth+1)&&visit(E,depth+1);
}
int main(){
    for(int x=0;x<M;++x)tr[x]=permute(x,V{0,1,2,3},true);
    int count=0;
    for(S=1;S<M;S++){
        V p={0,1,2,3};bool ok=true;
        do{if(min(permute(S,p,0),permute(S,p,1))<S){ok=false;break;}}while(next_permutation(p.begin(),p.end()));
        if(!ok)continue;
        ++count;
        build(S);
        U.clear();
        int free=0;
        for(int i=0;i<16;++i)if(!(graph[i]>>i&1))free|=1<<i;
        maximalSets(0,free,0);
        Cell C{};
        for(int i=0;i<4;++i)C[i][i]=1;

        bool solved=true;
        // Sort coordinates 1,2,3 as for 15. The images of 3,7 remain
        // submasks of 15. All three partners forbid exactly entry 00.
        if(S==3||S==7){
            assert(U.size()==1 && U[0]==M-2 && (S&15)==S);
            continue;
        }
        if(S==15){
            assert(U.size()==1 && U[0]==M-2);
            // p0 >= 1/2, remaining coordinates sorted.
            Cell T={V{12,0,0,0},V{6,6,0,0},V{6,3,3,0},V{6,2,2,2}};
            solved=visit(T,0);
        }else if(certify(C)){
            ++leaves;
        }else{
            // Four corner tetrahedra and eight cones over octahedron faces.
            for(int i=0;i<4&&solved;i++)for(int j=0;j<3&&solved;j++){
                Cell T{};int z=1;
                if(j)T[0].fill(1);
                else T[0][i]=4;
                for(int a=0;a<4;++a)for(int b=a+1;b<4;++b)
                    if((a==i||b==i)==(j!=2)){
                        T[z][a]=T[z][b]=2;++z;
                    }
                assert(z==4);
                if(!visit(T,0))solved=false;
            }
        }
        assert(solved);
    }
    cout<<"C=4: "<<count<<" nonempty partner orbits (two by containment), "
        <<leaves<<" closed leaves, max depth "<<deepest<<", "<<cells
        <<" cells tested, "<<states<<" H intervals visited.\n"
        <<"Successful interval checks by mode A,B,2,3,4 (including parent trials):";
    for(ll x:used)cout<<" "<<x;
    cout<<"\n";
    assert(count==1739 && leaves==25223 && deepest==11);
}
