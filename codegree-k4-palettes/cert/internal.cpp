#ifdef NDEBUG
#error "Assertions required"
#endif
// Necessary condition on an evader: no surjective two-color restriction.
// Certify upper bounds for uniform internal palettes using only integer masks.
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <vector>
#include <set>
using namespace std;
using M=unsigned __int128;
int n,cut;
M t(int x,int y,int z){return M(1)<<((x*n+y)*n+z);}
int count(M a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
int indexbit(M x){return (unsigned long long)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
long long nodes;
vector<M> Q;
set<M> opt;
bool use_rows;
bool row_test(M palette,int n);
bool anyrow(M palette){
    if(row_test(palette,n))return true;
    if(n==4)for(int i=0;i<4;i++){
        M small=0;
        for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if(palette&t(a+(a>=i),b+(b>=i),c+(c>=i)))small|=M(1)<<(9*a+3*b+c);
        if(row_test(small,3))return true;
    }
    return false;
}
bool dfs(M A,M B){
    nodes++;
    if(count(A|B)<cut)return false;
    int w[125]={},best=0;M bit=0;
    M units=0;
    for(M q:Q)if(!(q&~(A|B))){
        M z=q&B;
        if(!z)return false;
        if(!(z&(z-1))){units|=z;continue;}
        int s=1<<(3*(4-count(z)));
        for(;z;z&=z-1){
            int i=indexbit(z);w[i]+=s;
            if(w[i]>best){best=w[i];bit=M(1)<<i;}
        }
    }
    if(units)return dfs(A,B&~units);
    if(!bit){
        if(use_rows&&anyrow(A|B)){
            if(count(A|B)==cut||!B||anyrow(A))return false;
            M z=B&-B;
            return dfs(A|z,B^z)||dfs(A,B^z);
        }
        // A palette with all 3-by-3 rectangles hit in every required slice is excluded by uniform nu.
        if(n==4){
            bool misses=false;
            for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
                M x=0,y=0;
                for(int i=0;i<4;i++)if(i!=b)for(int j=0;j<4;j++)if(j!=c){
                    x|=t(a,i,j);y|=t(j,i,a);
                }
                if(!(x&(A|B))||!(y&(A|B)))misses=true;
            }
            if(!misses&&count(A|B)==cut)return false;
            if(!misses){
                if(!B)return false; M z=B&-B;
                return dfs(A|z,B^z)||dfs(A,B^z);
            }
        }
        assert(count(A|B)==cut);
        opt.insert(A|B);return false;
    }
    return dfs(A|bit,B^bit)||dfs(A,B^bit);
}
// Check the signed row condition for arbitrary finite cross spaces.
// A positive unordered pair has >n labels across its two ordered arcs.
// Given two such pairs meeting at y, bound both remaining arcs by
// inspecting all six permutations of x,y,z in the 3+1 exclusion.
bool row_test(M palette,int n){
    int H=1<<n;
    int ban[3][16][16]={};
    for(M q=palette;q;q&=q-1){
        int p=indexbit(q),a=p/(n*n),b=p/n%n,c=p%n;
        for(int u=0;u<H;u++)for(int v=0;v<H;v++){
            if((u>>a)&(v>>b)&1)ban[2][u][v]|=1<<c;
            if((u>>a)&(v>>c)&1)ban[1][u][v]|=1<<b;
            if((u>>b)&(v>>c)&1)ban[0][u][v]|=1<<a;
        }
    }
    auto capacity=[&](int a,int b,int c,int d){
        return n-__builtin_popcount(ban[1][a][c]|ban[0][a][d]|ban[2][b][c]);
    };
    for(int a=0;a<H;a++)for(int b=0;b<H;b++){
        int first=count(a)+count(b)-n;
        if(first<=0)continue;
        for(int c=0;c<H;c++)for(int d=0;d<H;d++){
            int second=count(c)+count(d)-n;
            if(second<=0)continue;
            if(capacity(a,b,c,d)+capacity(d,c,b,a)>n-min(first,second))return false;
        }
    }
    return true;
}
int main(int argc,char**){
    use_rows=argc>2;
    for(n=3;n<=4;n++){
        opt.clear();nodes=0;cut=argc>1?(n==3?9:24):(n==3?10:24);
        if(use_rows)cut=n==3?8:20;
        set<M> forb;
        M active=(M(1)<<(n*n*n))-1;
        for(int a=0;a<n;a++)active^=t(a,a,a);
        for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++)
        for(int d=0;d<n;d++)for(int e=0;e<n;e++)for(int f=0;f<n;f++){
            M q=t(a,b,d)|t(a,c,e)|t(b,c,f)|t(d,e,f);
            if(!(q&~active))forb.insert(q);
        }
        for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
            M v[4]={};
            for(int x:{a,b})for(int y:{a,b})for(int z:{a,b}){
                M q=t(x,y,z)&active;
                v[x==b]|=q;v[2+(z==b)]|=q;
            }
            if(argc>1)for(M u:v)forb.insert(u);
            if(argc>2){
                auto pairbit=[&](int i){return t(i&4?b:a,i&2?b:a,i&1?b:a);};
                // For two colors enumerate every subset of the six nonconstant triples.
                for(int mask=2;mask<128;mask+=2)if(row_test(mask,2)){
                    M q=0;
                    for(int j=1;j<=6;j++)if(mask>>j&1)q|=pairbit(j);
                    forb.insert(q);
                }
            }
            for(M i=v[0];i;i&=i-1)for(M j=v[1];j;j&=j-1)
            for(M k=v[2];k;k&=k-1)for(M l=v[3];l;l&=l-1)
                forb.insert((i&-i)|(j&-j)|(k&-k)|(l&-l));
        }
        Q.clear();
        for(M q:forb){
            bool small=false;
            for(M z=(q-1)&q;z;z=(z-1)&q)if(forb.count(z)){small=true;break;}
            if(!small)Q.push_back(q);
        }
        bool larger=dfs(0,active);
        assert(!larger);
        assert(opt.size()==(use_rows?(n==3?24:192):argc>1?(n==3?40:372):(n==3?6:384)));

        int covered=0;
        for(M z:opt)covered+=row_test(z,n);
        assert(covered==(use_rows?0:n==4?int(opt.size()):argc>1?40:0));
        printf("arbitrary cross row test: %d of %zu\n",covered,opt.size());
        // With two cross colors, average apex density is quadratic in their weights.
        int num=0,den=1,arg=0;M witness=0;
        for(int e=0;e<(1<<(4*n));e++){
            int s[4]={};
            auto R=[e](int a,int x,int y){return e>>(4*a+2*x+y)&1;};
            for(int a=0;a<n;a++)for(int j=0;j<4;j++)s[j]+=R(a,j/2,j%2);
            int u=s[0]-s[1]-s[2]+s[3],v=s[1]+s[2]-2*s[3];
            int k=max(s[0],s[3]),d=1;
            if(u<0&&v>0&&v< -2*u){d=-4*u;k=s[3]*d+v*v;}
            if(k*den<=num*d)continue;
            M blocked=0;
            for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++)
            for(int x=0;x<2;x++)for(int y=0;y<2;y++)for(int z=0;z<2;z++)
                if(R(a,x,y)&&R(b,x,z)&&R(c,y,z))blocked|=t(a,b,c);
            for(M p:opt)if(!(blocked&p)){num=k;den=d;arg=e;witness=p;break;}
        }

        if(use_rows && n==4)assert(num*48==25*den*n);
        else if(n==3 && (argc==1||use_rows))assert(num*3==2*den*n);
        else assert(2*num==den*n);
        printf("internal mask %llu, ",(unsigned long long)witness);
        printf("%zu maximizers, apex <= %d/%d, mask %d\n",opt.size(),num,den*n,arg);
        printf("uniform C=%d evaders <=%d triples, %lld nodes\n",n,cut,nodes);fflush(stdout);
    }
}
