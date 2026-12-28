// Exact ordinary edge bounds and the uniform binary distinct-index census.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
#ifdef NDEBUG
#error "This certificate requires assertions."
#endif

using namespace std;
#include "weighted4.hpp"
using Word = uint64_t;
using Four = array<int,4>;
int count_bits(Word w) { return __builtin_popcountll(w); }
int pairs(int n) { return n*(n-1)/2; }
int triples(int n) { return n*(n-1)*(n-2)/6; }
int pair_id(int i, int j) { return pairs(j)+i; }
int face(int i, int j, int k) { return triples(k)+pair_id(i,j); }

// Numbering in increasing last, middle and first vertex makes the new link
// precisely the high bits of a graph obtained by adjoining a last vertex.
Word canonical(Word graph, int n) {
    int p[] = {0,1,2,3,4,5,6};
    Word best = graph;
    do {
        Word copy = 0;
        for (int k=2; k<n; ++k) for (int j=1; j<k; ++j) for (int i=0; i<j; ++i)
            if ((graph >> face(i,j,k)) & 1) {
                int a = min({p[i],p[j],p[k]}), c = max({p[i],p[j],p[k]});
                copy |= Word(1) << face(a,p[i]+p[j]+p[k]-a-c,c);
            }
        best = min(best,copy);
    } while (next_permutation(p,p+n));
    return best;
}

void ordinary() {
    const int keep[] = {0,0,0,1,3,6,13,23,36};
    const int expected[] = {0,0,0,1,3,7,14,23,36};
    set<Word> pool = {1};
    for (int n=4; n<=8; ++n) {
        assert(keep[n-1] <= (keep[n]*(n-3)+n-1)/n);
        set<Word> next;
        int best = 0;
        for (Word graph : pool) {
            vector<int> forbidden;
            for (int k=2; k<n-1; ++k) for (int j=1; j<k; ++j) for (int i=0; i<j; ++i)
                if ((graph >> face(i,j,k)) & 1)
                    forbidden.push_back((1<<pair_id(i,j)) | (1<<pair_id(i,k)) | (1<<pair_id(j,k)));
            for (int link=0; link<(1<<pairs(n-1)); ++link) {
                int e = count_bits(graph)+count_bits(link);
                if (e<keep[n]) continue;
                bool tetra = false;
                for (int f : forbidden) if ((link&f)==f) { tetra=true; break; }
                if (tetra) continue;
                best = max(best,e);
                if (n<8) next.insert(canonical(graph | (Word(link)<<triples(n-1)),n));
            }
        }
        assert(best==expected[n]);
        if(n==6) {
            const set<Word> keys={97788,122742,131056,228027,228061,243559,243683,261091};
            assert(next==keys && count_if(next.begin(),next.end(),[](Word x){return count_bits(x)==14;})==1);
        }
        printf("Ordinary edge maximum on %d vertices = %d\n",n,best);
        pool.swap(next);
    }
}

// Each bit of accept[f][mask] represents one of the 64 assignments on a
// four-set. For given masks on three faces, forbid exactly the patterns on
// the fourth that extend a common accepting assignment.
Word accept[4][256];
int completion(int f, Word common) {
    int mask = 0;
    for (int j=0; j<8; ++j)
        if (!(common & accept[f][1<<j])) mask |= 1<<j;
    return mask;
}
bool valid(Four masks) {
    Word common = ~Word(0);
    for (int j=0; j<4; ++j) common &= accept[j][masks[j]];
    return !common;
}

using Box = array<Word,4>;
int orbit[256], upper[9][9][9];
Word by_size[9], sub[256][9];
vector<Box> options[9*9*9*9];
int index4(Four v) { return ((v[0]*9+v[1])*9+v[2])*9+v[3]; }

void build() {
    for (int x=0; x<64; ++x) {
        int a=x>>5, b=(x>>4)&1, c=(x>>3)&1, d=(x>>2)&1, e=(x>>1)&1, f=x&1;
        Four bit = {4*a+2*b+d,4*a+2*c+e,4*b+2*c+f,4*d+2*e+f};
        for (int j=0; j<4; ++j) for (int mask=0; mask<256; ++mask)
            if ((mask>>bit[j])&1) accept[j][mask] |= Word(1)<<x;
    }
    int orbits = 0;
    for (int mask=0; mask<256; ++mask) {
        int rep = mask;
        for (int flip=1; flip<8; ++flip) {
            int image = 0;
            for (int j=0; j<8; ++j) if ((mask>>j)&1) image |= 1<<(j^flip);
            rep = min(rep,image);
        }
        orbit[mask] = rep==mask ? orbits++ : orbit[rep];
        assert(orbits<=46);
        by_size[count_bits(mask)] |= Word(1)<<orbit[mask];
        for (int m=0; m<=mask; ++m) if (!(m & ~mask))
            sub[mask][count_bits(m)] |= Word(1)<<orbit[m];
    }
    assert(orbits==46);
    int total = 0;
    vector<Four> maximal;
    set<Four> seen;
    for (int a=0; a<256; ++a) for (int b=0; b<256; ++b) for (int c=0; c<256; ++c) {
        Word x=accept[0][a], y=accept[1][b], z=accept[2][c];
        int d = completion(3,x&y&z);
        Word w = accept[3][d];
        if (completion(0,y&z&w)!=a || completion(1,x&z&w)!=b || completion(2,x&y&w)!=c)
            continue;
        ++total;
        maximal.push_back({a,b,c,d});
        // Flip-equivalent masks have the same submask orbits at each size.
        if (!seen.insert({orbit[a],orbit[b],orbit[c],orbit[d]}).second) continue;
        for (int i=0; i<=count_bits(a); ++i) for (int j=0; j<=count_bits(b); ++j)
            for (int k=0; k<=count_bits(c); ++k) {
                upper[i][j][k] = max(upper[i][j][k],count_bits(d));
                for (int l=0; l<=count_bits(d); ++l)
                    options[index4({i,j,k,l})].push_back({sub[a][i],sub[b][j],sub[c][k],sub[d][l]});
            }
    }
    assert(total==41504);
    weighted::run(maximal);
    printf("%d maximal ordered quadruples, %d mask orbits\n",total,orbits);
}

struct Census {
    int n, goal, residual=0;
    array<int,3> edges[20];
    vector<Four> quads, through[20], ending[20];
    int sizes[20]{}, masks[20]{}, capacity[15]{};
    using Domains = array<Word,20>;

    bool propagate(int t, Domains &dom) const {
        bool changed;
        do {
            changed = false;
            for (auto q : quads) {
                if (q[3]>t) break;
                auto [a,b,c,d] = q;
                Box keep{};
                for (const auto &box : options[index4({sizes[a],sizes[b],sizes[c],sizes[d]})]) {
                    if (!(box[0]&dom[a]) || !(box[1]&dom[b]) ||
                        !(box[2]&dom[c]) || !(box[3]&dom[d])) continue;
                    for (int j=0; j<4; ++j) keep[j] |= box[j];
                }
                for (int j=0; j<4; ++j) {
                    Word &v = dom[q[j]];
                    if (v & ~keep[j]) changed = true;
                    v &= keep[j];
                    if (!v) return false;
                }
            }
        } while (changed);
        return true;
    }

    bool label(int t, const Domains &dom) {
        if (t==triples(n)) return true;
        for (int m=0; m<256; ++m) if ((dom[t]>>orbit[m])&1) {
            masks[t] = m;
            bool ok = true;
            for (auto [a,b,c,d] : ending[t])
                if (!valid({masks[a],masks[b],masks[c],masks[d]})) { ok=false; break; }
            if (ok && label(t+1,dom)) return true;
        }
        return false;
    }

    void extend(int t, const Domains &dom) {
        if (t==triples(n)) {
            ++residual;
            assert(!label(0,dom));
            return;
        }
        // Unknown sizes count as eight towards pair targets and zero in
        // local upper bounds. Any one face can be permuted to fourth place.
        int lo = t ? 0 : (goal+n-3)/(n-2), hi = t ? sizes[0] : 8;
        for (int e : edges[t]) lo = max(lo,goal-capacity[e]+8);
        for (auto q : through[t]) {
            int s[3], j=0;
            for (int i : q) if (i!=t) s[j++] = sizes[i];
            hi = min(hi,upper[s[0]][s[1]][s[2]]);
        }
        for (int h=hi; h>=lo; --h) {
            sizes[t] = h;
            auto child = dom;
            child[t] = by_size[h];
            for (int e : edges[t]) capacity[e] += h-8;
            if (ending[t].empty() || propagate(t,child)) extend(t+1,child);
            for (int e : edges[t]) capacity[e] -= h-8;
        }
        sizes[t] = 0;
    }

    Census(int m, int g, int expected) : n(m), goal(g) {
        fill(capacity,capacity+pairs(n),8*(n-2));
        for (int k=2; k<n; ++k) for (int j=1; j<k; ++j) for (int i=0; i<j; ++i) {
            int t = face(i,j,k);
            edges[t] = {pair_id(i,j),pair_id(i,k),pair_id(j,k)};
            for (int h=0; h<i; ++h) {
                Four q = {face(h,i,j),face(h,i,k),face(h,j,k),t};
                quads.push_back(q);
                ending[t].push_back(q);
                for (int v : q) through[v].push_back(q);
            }
        }
        extend(0,Domains{});
        assert(residual==expected);
        printf("m=%d, pair sum >= %d eighths, %d residual size vectors, no labeling\n",n,g,residual);
    }
};

// Lower bounds. Input faces are lexicographic, with lexicographic pairs.
void witness(int n, vector<int> data, int target) {
    int masks[20]{}, scores[15][2]{}, pos=0;
    assert(int(data.size())==triples(n));
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) for (int k=j+1; k<n; ++k) {
        int m = masks[face(i,j,k)] = data[pos++];
        assert(0<=m && m<256);
        for (int x=0; x<8; ++x) if ((m>>x)&1) {
            ++scores[pair_id(i,j)][x>>2];
            ++scores[pair_id(i,k)][(x>>1)&1];
            ++scores[pair_id(j,k)][x&1];
        }
        for (int h=0; h<i; ++h)
            assert(valid({masks[face(h,i,j)],masks[face(h,i,k)],masks[face(h,j,k)],m}));
    }
    int low = 4*(n-2);
    for (int e=0; e<pairs(n); ++e) low = min({low,scores[e][0],scores[e][1]});
    assert(2*low==target);
    printf("m=%d, attained conditional minimum %d/%d\n",n,low,4*(n-2));
}

void parity() {
    // Each cube mask has integral Walsh numerators of the same parity.
    for (int m=0; m<256; ++m) {
        bool nonlinear = false;
        for (int s=1; s<8; ++s) {
            int h = 0;
            for (int j=0; j<8; ++j) if ((m>>j)&1) h += count_bits(j&s)%2 ? -1 : 1;
            assert((count_bits(m)-h)%2==0);
            if (h && count_bits(s)>=2) nonlinear=true;
        }
        if (!nonlinear) assert(count_bits(m)%4==0);
    }
    // For each free triangle include its three parity corrections through 0.
    Word basis[20], family=0;
    int edges[35], dim=0, best=0;
    for (int k=2; k<7; ++k) for (int j=1; j<k; ++j) for (int i=0; i<j; ++i) {
        int t = face(i,j,k);
        edges[t] = (1<<pair_id(i,j)) | (1<<pair_id(i,k)) | (1<<pair_id(j,k));
        if (i) basis[dim++] = (Word(1)<<t) | (Word(1)<<face(0,i,j)) |
                              (Word(1)<<face(0,i,k)) | (Word(1)<<face(0,j,k));
    }
    assert(dim==20);
    for (int i=1; i<(1<<dim); ++i) {
        family ^= basis[__builtin_ctz(i)]; // binary reflected Gray code
        int cover=0, rows[35], r=0;
        for (Word a=family; a; a&=a-1) {
            int v = edges[__builtin_ctzll(a)];
            rows[r++] = v;
            cover |= v;
        }
        if (count_bits(cover)<=best) continue;
        bool packing=false;
        for (int j=0; j<r && !packing; ++j) for (int k=0; k<j && !packing; ++k)
            if (!(rows[j]&rows[k])) for (int l=0; l<k; ++l)
                if (!((rows[j]|rows[k]) & rows[l])) { packing=true; break; }
        if (!packing) best=count_bits(cover);
    }
    assert(best==12);
    printf("Seven indices, maximum even coverage without a packing of three = %d\n",best);
}

int main() {
    ordinary();
    build();
    witness(4,{143,241,93,174},10);
    witness(5,{255,85,85,255,255,85,204,204,126,170},14);
    witness(6,{255,15,255,240,255,85,0,0,255,255,0,170,255,255,255,0,255,85,255,204},20);
    Census(4,11,0);
    Census(5,15,17);
    Census(6,21,0);
    parity();
}
