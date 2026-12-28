// Equal-mass split into seven children. Enumerate pair colors up to
// renaming, forbidding monochromatic triangles. The relaxed score is
// sum(load^2) minus twice the number of forced four-sets.
#include <algorithm>
#include <array>
#include <functional>
#include <iostream>
#include <limits>

namespace {
constexpr int q = 7, n = q * (q - 1) / 2;
constexpr int cap = q * q / 4;  // Mantel's bound on a color class
static_assert(n <= std::numeric_limits<unsigned>::digits);

int color[q][q], x[n], y[n], load[n], best = 0;

// Ignore future penalties. Convexity favors topping up the largest
// class first, then the next, never exceeding the triangle-free cap.
int upper(int k, int left, int value) {
    std::array<int, n> a{};
    std::copy_n(load, k, a.begin());
    std::sort(a.begin(), a.begin() + k, std::greater<int>());
    for (int i = 0; left && i < n; ++i) {
        int d = std::min(left, cap - a[i]);
        value += d * (2 * a[i] + d);
        left -= d;
    }
    return value;
}

void enumerate(int pos, int k, int value) {
    if (pos == n) {
        best = std::max(best, value);
        return;
    }
    if (upper(k, n - pos, value) <= best) return;
    const int i = x[pos], j = y[pos];
    unsigned banned = 0;
    for (int h = 0; h < i; ++h) {
        if (color[h][i] == color[h][j]) banned |= 1u << color[h][i];
    }

    // The last pair in each four-set l < h < i < j is (i,j).
    // The other five pairs already contain a non-monochromatic triangle.
    // Keep their mask precisely when it contains just two colors.
    unsigned masks[q * q];
    int count = 0;
    for (int h = 0; h < i; ++h) {
        for (int l = 0; l < h; ++l) {
            unsigned m = (1u << color[l][h]) | (1u << color[h][i])
                       | (1u << color[h][j]) | (1u << color[l][i])
                       | (1u << color[l][j]);
            unsigned rest = m & (m - 1);
            if ((rest & (rest - 1)) == 0) masks[count++] = m;
        }
    }

    // Colors 0,...,k-1 are in use. Only k may introduce a new class.
    for (int c = 0; c <= k; ++c) {
        if (banned & (1u << c)) continue;
        color[i][j] = c;
        int score = value + 1 + 2 * load[c];
        for (int t = 0; t < count; ++t) {
            if (masks[t] & (1u << c)) score -= 2;
        }
        ++load[c];
        enumerate(pos + 1, k + (c == k), score);
        --load[c];
    }
}
}  // namespace

int main() {
    int p = 0;
    for (int j = 0; j < q; ++j) {
        for (int i = 0; i < j; ++i) {
            x[p] = i;
            y[p++] = j;
        }
    }
    enumerate(0, 0, 0);
    if (best != 167 || 14 * best > q * q * q * q - q) {
        std::cerr << "Unexpected q=7 maximum: " << best << '\n';
        return 1;
    }
    std::cout << "PASS  Theorem A  q=7 enumeration, maximum relaxed score " << best << '\n';
}
