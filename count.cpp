// Directly enumerate every pair, independently of the packed product in blocks.py.
// g++ -std=c++17 -O3 count.cpp -o count
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cassert>

int main() {
    using namespace std;
    int size = 0, stop = 0;
    cin >> size >> stop;
    assert(cin && 0 < size && size < 65536);
    vector<int> a(size), b(size);
    for (int i = 0; i < size; ++i) {
        cin >> a[i] >> b[i];
        assert(cin && a[i] >= 0 && b[i] >= 0);
        assert(!i || (a[i] > a[i-1] && b[i] > b[i-1]));
        assert(max(a[i],b[i]) < 30000000);
        int64_t d = a[i] - b[i];
        assert(d*d <= 25LL * min(a[i],b[i]));
    }
    // A fixed coefficient sees each a at most once.
    vector<uint16_t> r(a.back()+b.back()+1);
    for (int x : a)
        for (int y : b)
            ++r[x+y];
    int hole = -1;
    uint64_t total = 0;
    assert(4763 <= stop && stop < int(r.size()));
    for (int z = 0; z < int(r.size()); ++z) {
        if (z <= stop && !r[z]) hole = z;
        total += r[z];
    }
    auto top = max_element(r.begin(), r.end());
    assert(*top <= 470 && hole == -1 && total == uint64_t(size)*size);
    cout << "pairs " << total << " entries " << r.size()
         << " peak " << *top << " at " << top-r.begin()
         << " covered " << hole+1 << " through " << stop << '\n';
}
