# Balanced additive complements

Every nonnegative integer has **between 1 and 470** representations as a sum from the two sets below, counting the two summands in order. The corresponding terms of their increasing enumerations satisfy

$$
|a_i-b_i| \le 5\sqrt{\min(a_i,b_i)} .
$$

[Read the proof](Proof.md). It adapts the construction of [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00758v1) for [Erdős 1145](https://www.erdosproblems.com/1145). Their bound is 47005. A matching of the earlier values reserves enough space for every stage. Five extra bands in the count suffice to separate the contributions of two consecutive scales.

## Lean checks

Use Lean and Mathlib 4.36.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Balance
```

The [19 axiom reports](Audit.lean) cover the following steps.

| File | Result |
| --- | --- |
| [Slots](Balance/Slots.lean) | Hall matching for every finite parent meeting the size conditions, uniqueness of a heavy child, preservation of capacity |
| [Cover](Balance/Cover.lean) | Four consecutive translates in the grids and coverage under the safe-choice conditions |
| [Count](Balance/Count.lean) | At most 470 labels for one sum across all stages |
| [Pairs](Balance/Pairs.lean) | The bound for actual pairs given their grid descriptions, including uniqueness from the quotient and residue of the second index |
| [Spacing](Balance/Spacing.lean) | The displacement estimate and its preservation by sorting |

The full theorem is proved on paper. Lean takes the local hypotheses in the files above as inputs. Constructing the infinite sets, verifying these inputs at every stage and handling the finite prefix are parts of the written argument.

## Integer checks

Python 3.9 or newer and a C++17 compiler suffice. Use a little-endian machine for the packed product in the two-stage check. Keep assertions enabled in both languages.

```sh
tmp=$(mktemp -d)
g++ -std=c++17 -O3 count.cpp -o "$tmp/count"
python3 -B stress.py
for k in 4 5 6
do
    python3 -B blocks.py "$k" "$tmp/pairs"
    "$tmp/count" < "$tmp/pairs"
done
python3 -B blocks.py 8
```

[blocks.py](blocks.py) generates both sets by matching old occurrences to slots using augmenting paths. [stress.py](stress.py) checks every distribution of old occurrences in one parent. The 666 two-child distributions include 342 with a heavy child. The 8,436 three-child distributions include 1,092 with a heavy child.

[count.cpp](count.cpp) enumerates the Cartesian product of the two increasing lists without using the block labels. The last column gives a certified interval for the indicated finite prefix.

| Last stage | Size per set | Pairs counted | Peak count | First peak | Covered interval |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 5,650 | 31,922,500 | 110 | 369,345 | 0–699,935 |
| 5 | 14,610 | 213,452,100 | 164 | 368,238 | 0–4,199,069 |
| 6 | 50,450 | 2,545,202,500 | 164 | 368,238 | 0–50,389,070 |

For stage four, multiplying the two generating polynomials with coefficients packed into 16-bit blocks independently gives the same peak and interval. The last command checks the construction, spacing and capacity through stage eight, with 480,530 values on each side.

The code and proof are available under [Apache 2.0](LICENSE).
