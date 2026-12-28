// Shared exact predicates. A relation is a bit mask with (x,y) at x*n+y.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error "Certificates require enabled assertions"
#endif
using namespace std;
using V = array<int,4>;
using VI = vector<int>;
using ll = long long;
constexpr int N = n*n, M = 1<<N;
int graph[16];

int permute(int r, const V &p, bool flip) {
    int t=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(r>>(i*n+j)&1)
        t |= 1<<(flip ? p[j]*n+p[i] : p[i]*n+p[j]);
    return t;
}

bool tri(int a, int b, int c) {
    for(;a;a&=a-1) {
        int i=__builtin_ctz(a);
        if ((b>>((i/n)*n)) & (c>>((i%n)*n)) & ((1<<n)-1)) return true;
    }
    return false;
}

// Upper bound on the number of accepted orderings, counting multiplicities.
int missing(int a, int b, int c) {
    int x=tri(a,b,c)+tri(c,b,a), y=tri(a,c,b)+tri(b,c,a), z=tri(b,a,c)+tri(c,a,b);
    // If the forced deletions are a reversal pair, the other four faces
    // require another deletion. Only the four-color run uses this refinement.
    if (n==4 && x+y+z==2 && max({x,y,z})==2) return 3;
    return min(4,6-x-y-z);
}

// The conflict graph includes loops. Its independent sets are precisely the
// individual relations compatible with s. The two s arcs occupy opposite sides.
void build(int s) {
    fill(graph,graph+16,0);
    for(int i=s;i;i&=i-1) for(int j=s;j;j&=j-1) {
        int u=__builtin_ctz(i), v=__builtin_ctz(j);
        int a=(u/n)*n+v/n, b=(u%n)*n+v%n;
        graph[a]|=1<<b;
        graph[b]|=1<<a;
    }
}
