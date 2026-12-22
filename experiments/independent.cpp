// An independent small-size enumeration for Erdos 1189.
// C++17. Uses neither the contraction step nor the deficiency-one theorem.
// Usage: c++ -std=c++17 -O3 independent.cpp -o check && ./check 11 > sets.txt

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Word = std::uint64_t;
using Family = std::vector<int>;

int cost(int n) {
    int c = 0;
    for (int p = 2; p * p <= n; ++p)
        while (n % p == 0) { c += p - 1; n /= p; }
    return c + n - 1;
}

// Mark all supersets of the irreducible sets of smaller sizes.
// The first six Boolean coordinates are transformed within each word.
struct Closed {
    std::vector<Word> table;
    explicit Closed(int h) : table(Word(1) << std::max(0, h - 6)) {}
    void mark(Mask m) { table[m >> 6] |= Word(1) << (m & 63); }
    bool contains(Mask m) const { return (table[m >> 6] >> (m & 63)) & 1; }
    void close() {
        for (auto &x : table) {
            for (int b = 1; b < 64; b <<= 1) {
                Word mask = ~Word(0) / ((Word(1) << b) + 1);
                x |= (x & mask) << b;
            }
        }
        for (std::size_t step = 1; step < table.size(); step <<= 1)
            for (std::size_t i = 0; i < table.size(); i += 2 * step)
                for (std::size_t j = i; j < i + step; ++j)
                    table[j + step] |= table[j];
    }
};

struct Digit { int p, place; };
struct Requirement { Mask mask; int lower; };

// A covering assignment of a candidate with no smaller cover must be
// minimal. At a fixed lower p-adic prefix, a digit used at all has all
// p values used. Permute those p branches in order of first appearance.
struct Engine {
    static constexpr int limit = 4096;
    int L, k, queries = 0;
    Family ds;
    std::vector<Requirement> req;
    std::vector<Digit> digits;
    std::vector<Family> columns;
    std::vector<Family> rows;
    std::vector<int> key;
    int mod[16]{}, index[16]{};
    int left[16][16]{};
    int deficit[16]{};
    int open[16][limit]{};
    int frequencies[limit]{};
    int used[limit]{};

    explicit Engine(int n, int size) : L(n), k(size) {
        if (L > limit) throw std::invalid_argument("period too large");
        for (int m = 2; m <= n; ++m)
            if (n % m == 0) ds.push_back(m);
        if (ds.size() > 30) throw std::invalid_argument("too many divisors");
        for (int p = 2, a = n; a > 1; ++p) {
            int w = 1;
            while (a % p == 0) {
                digits.push_back({p, w});
                w *= p;
                a /= p;
            }
        }
        for (int d = 1; d < L; ++d) if (L % d == 0) {
            Mask mask = 0;
            for (int i = 0; i < int(ds.size()); ++i)
                if (d % ds[i]) mask |= Mask(1) << i;
            // All the digits above d together satisfy strict expansion.
            req.push_back({mask, cost(n) - cost(d) + 1});
        }
        std::sort(req.begin(), req.end(), [](const auto &a, const auto &b) {
            return __builtin_popcount(a.mask) - a.lower <
                   __builtin_popcount(b.mask) - b.lower;
        });
        int slots = 0;
        for (auto digit : digits) {
            key.push_back(slots);
            slots += digit.place;
        }
        if (slots > limit || digits.size() >= 16) throw std::logic_error("bound");
        for (int d : ds) {
            Family js;
            for (int j = 0; j < int(digits.size()); ++j)
                if (d % (digits[j].p * digits[j].place) == 0) js.push_back(j);
            columns.push_back(js);
            Family numbers(L);
            for (int i = 0; i < L; ++i) numbers[i] = i % d;
            rows.push_back(numbers);
        }
        std::iota(open[0], open[0] + L, 0);
    }

    bool test(Mask a) {
        for (auto [m, b] : req)
            if (__builtin_popcount(a & m) < b) return false;
        int mass = 0;
        for (int i = 0; i < k; ++i, a &= a - 1) {
            index[i] = __builtin_ctz(a);
            mod[i] = ds[index[i]];
            mass += L / mod[i];
        }
        if (mass < L) return false;
        for (int i = k - 1; i >= 0; --i) {
            std::copy(left[i + 1], left[i + 1] + digits.size(), left[i]);
            for (int j : columns[index[i]]) ++left[i][j];
        }
        ++queries;
        return assign(0, L);
    }

    bool assign(int i, int count) {
        if (i == k) return count == 0;
        if (count < k - i) return false;
        int needed = count;
        for (int r = k - 1; r > i; --r) {
            auto &freq = frequencies;
            std::fill(freq, freq + mod[r], 0);
            const auto &z = rows[index[r]];
            int best = 0;
            for (int t = 0; t < count; ++t)
                best = std::max(best, ++freq[z[open[i][t]]]);
            needed -= best;
            if (needed <= 1) break;
        }
        const int d = mod[i];
        if (needed > L / d) return false;
        const auto &z = rows[index[i]];
        const auto &js = columns[index[i]];
        std::fill(frequencies, frequencies + d, 0);
        for (int t = 0; t < count; ++t) ++frequencies[z[open[i][t]]];
        std::vector<std::pair<int, int>> trials;
        for (int r = 0; r < d; ++r) {
            if (frequencies[r] < std::max(1, needed)) continue;
            bool ok = true;
            for (int j : js) {
                const auto [p, w] = digits[j];
                const int num = used[key[j] + r % w], a = r / w % p;
                if (a > num ||
                    deficit[j] + (num == 0 ? p : 0) - (a == num) > left[i + 1][j]) {
                    ok = false;
                    break;
                }
            }
            if (ok) trials.emplace_back(-frequencies[r], r);
        }
        std::sort(trials.begin(), trials.end());
        for (auto [neg, r] : trials) {
            int changed[16], nch = 0;
            for (int j : js) {
                const auto [p, w] = digits[j];
                int &u = used[key[j] + r % w];
                if (r / w % p == u) {
                    changed[nch++] = j;
                    deficit[j] += (u ? 0 : p) - 1;
                    ++u;
                }
            }
            int next = 0;
            for (int t = 0; t < count; ++t) {
                int x = open[i][t];
                if (z[x] != r) open[i + 1][next++] = x;
            }
            bool hit = assign(i + 1, next);
            for (int t = 0; t < nch; ++t) {
                int j = changed[t];
                auto [p, w] = digits[j];
                int u = --used[key[j] + r % w];
                deficit[j] -= (u ? 0 : p) - 1;
            }
            if (hit) return true;
        }
        return false;
    }
};

int main(int argc, char **argv) {
    if (argc != 2 || std::atoi(argv[1]) < 1 || std::atoi(argv[1]) > 13) {
        std::fprintf(stderr, "usage: check [1..13]\n");
        return 2;
    }
    const int K = std::atoi(argv[1]);
    std::vector<std::pair<int, Family>> earlier;
    for (int k = 1; k <= K; ++k) {
        std::vector<std::pair<int, Family>> level;
        long long calls = 0;
        for (int N = 2; N <= (1 << (k - 1)); ++N) {
            if (cost(N) >= k) continue;
            Engine e(N, k);
            int h = int(e.ds.size());
            if (h < k) continue;
            Closed closed(h);
            for (const auto &[n, A] : earlier) {
                if (N % n != 0) continue;
                Mask m = 0;
                for (int d : A)
                    m |= Mask(1) << (std::lower_bound(e.ds.begin(), e.ds.end(), d)
                                     - e.ds.begin());
                closed.mark(m);
            }
            closed.close();
            // Ascending k-bit masks (Gosper's enumeration).
            for (Mask s = (Mask(1) << k) - 1; s < (Mask(1) << h); ) {
                if (!closed.contains(s) && e.test(s)) {
                    Family A;
                    for (int j = 0; j < h; ++j)
                        if ((s >> j) & 1) A.push_back(e.ds[j]);
                    level.emplace_back(N, A);
                }
                Mask x = s & -s, y = s + x;
                s = y | ((s ^ y) / x >> 2);
            }
            calls += e.queries;
        }
        std::fprintf(stderr, "k=%d  count=%zu  searches=%lld\n", k, level.size(), calls);
        for (const auto &[n, A] : level) {
            for (int j = 0; j < k; ++j)
                std::printf(j ? " %d" : "%d", A[j]);
            std::putchar('\n');
        }
        if (k < K) earlier.insert(earlier.end(), level.begin(), level.end());
    }
}
