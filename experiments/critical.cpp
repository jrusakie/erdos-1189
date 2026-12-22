// Exact coverability under reassignment, for small periods.
// Usage: c++ -std=c++17 -O3 critical.cpp -o critical
// One input per line, as a space-separated list of distinct moduli.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Row = std::vector<int>;
using Matrix = std::vector<Row>;

struct Place { int prime, prefix, offset; };

class Search {
    int period, k;
    Row mods;
    Matrix digits;
    std::vector<Place> places;
    Matrix left, coeff, todo;
    Row missing, used, freq;
    std::uint64_t nodes = 0;

    // All moduli divide L. This call only needs to find minimal
    // subcovers of period L. Extend one to all available moduli
    // by copying, independently at each p, the p-part of a selected
    // class of maximal p-adic depth. This creates no new occupied
    // prefixes. The extension can use redundant classes.
    bool assign(int i, int count) {
        ++nodes;
        if (!count) return true;
        if (i == k) return false;
        int target = count;
        for (int r = k - 1; r > i && target > 0; --r) {
            std::fill_n(freq.begin(), mods[r], 0);
            int best = 0;
            const auto &z = coeff[r];
            for (int t = 0; t < count; ++t)
                best = std::max(best, ++freq[z[todo[i][t]]]);
            target -= best;
        }
        if (target > period / mods[i]) return false;
        std::fill_n(freq.begin(), mods[i], 0);
        const auto &z = coeff[i];
        for (int t = 0; t < count; ++t) ++freq[z[todo[i][t]]];
        std::vector<std::pair<int, int>> order;
        for (int r = 0; r < mods[i]; ++r) {
            if (freq[r] < target) continue;
            bool ok = true;
            for (int j : digits[i]) {
                auto [p, w, start] = places[j];
                int u = used[start + r % w], a = r / w % p;
                if (a > u || missing[j] + (u ? 0 : p) - (a == u) > left[i + 1][j]) {
                    ok = false;
                    break;
                }
            }
            if (ok) order.emplace_back(-freq[r], r);
        }
        std::sort(order.begin(), order.end());
        for (auto [neg, r] : order) {
            Row changed;
            for (int j : digits[i]) {
                auto [p, w, start] = places[j];
                int &u = used[start + r % w];
                if (r / w % p == u) {
                    changed.push_back(j);
                    missing[j] += (u ? 0 : p) - 1;
                    ++u;
                }
            }
            int next = 0;
            for (int t = 0; t < count; ++t) {
                int y = todo[i][t];
                if (z[y] != r) todo[i+1][next++] = y;
            }
            if (assign(i + 1, next)) return true;
            for (int j : changed) {
                auto [p, w, start] = places[j];
                int u = --used[start + r % w];
                missing[j] -= (u ? 0 : p) - 1;
            }
        }
        return false;
    }

public:
    bool search(int n, const Row &ds) {
        period = n;
        mods.clear();
        int mass = 0;
        for (int d : ds) if (n % d == 0) {
            mods.push_back(d);
            mass += n/d;
        }
        if (mass < n) return false;
        k = int(mods.size());
        places.clear();
        int cost = 0, offset = 0;
        for (int a = n, p = 2; a>1; ++p) {
            int w = 1;
            while (a % p == 0) {
                a /= p;
                places.push_back({p, w, offset});
                offset += w;
                w *= p;
                cost += p-1;
            }
        }
        if (k <= cost) return false;
        digits.assign(k, {});
        left.assign(k + 1, Row(places.size()));
        for (int i = k - 1; i >= 0; --i) {
            left[i] = left[i+1];
            for (int j = 0; j < int(places.size()); ++j) {
                auto [p, w, start] = places[j];
                if (mods[i] % (p * w) == 0) {
                    digits[i].push_back(j);
                    ++left[i][j];
                }
            }
        }
        for (int j = 0; j < int(places.size()); ++j)
            if (left[0][j] < places[j].prime) return false;
        for (int d = 1; d < n; ++d) if (n % d == 0) {
            int have = 0, need = 0;
            for (int m : mods) have += d % m != 0;
            for (auto place : places)
                if (d % (place.prime * place.prefix)) need += place.prime - 1;
            if (have <= need) return false;
        }
        missing.assign(places.size(), 0);
        used.assign(offset, 0);
        freq.assign(period, 0);
        todo.assign(k + 1, Row(period));
        coeff.assign(k, Row(period));
        for (int i = 0; i < k; ++i)
            for (int u = 0; u < n; ++u) coeff[i][u] = u % mods[i];
        std::iota(todo[0].begin(), todo[0].end(), 0);
        return assign(0, n);
    }
    bool covers(const Row &ds) {
        int n = 1;
        for (int d : ds) {
            n = std::lcm(n, d);
            if (n > 50000) throw std::invalid_argument("large period");
        }
        for (int t = 2; t <= n; ++t)
            if (n % t == 0 && search(t, ds)) return true;
        return false;
    }
    std::uint64_t visits() const { return nodes; }
};

int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        Row ds;
        int m;
        std::istringstream input(line);
        while (input >> m) {
            if (m < 2 || m > 120 || (!ds.empty() && m <= ds.back()))
                throw std::invalid_argument("require increasing moduli in [2,120]");
            ds.push_back(m);
        }
        Search solve;
        bool ok = solve.covers(ds);
        std::cout << ok << ' ' << solve.visits() << std::endl;
    }
}
