# Fixed load orders for online bin stretching on quarters

[中文说明与证明](README.zh-CN.md)

**Exactly three of the 120 fixed load orders work on four bins.** They are `34201`, `42301` and `43201`. No single fixed load order works on five or more bins. The guarantee in both statements is an online peak of at most 5/4 of the promised offline capacity.

The classification concerns deterministic rules that use the same ranking for every item size. It leaves room for other algorithms, including rules that change the ranking with the item size.

## Model and a working rule

Multiply sizes by four. Each arriving item has size 1, 2, 3 or 4. The entire input can be packed offline into `m` bins of capacity 4. Place each item immediately, without moving earlier items. The input can stop after any item.

Fix a strict order on the **current loads** 0 through 4. Take the first available load that keeps the resulting load at most 5. Load 5 has no room. Break ties by the smallest bin number. Any tie choice gives the same multiset of loads. Failure means no bin fits.

<pre>34201     try loads 3 ≻ 4 ≻ 2 ≻ 0 ≻ 1
eligible  current load + item size ≤ 5</pre>

For example, after items 4 and 3 the next 1 goes onto the 3 under `34201` and onto the 4 under `43201`. The two peaks are 4 and 5.

## Reproduce the checks

Use Python 3.10 or later, standard library only. Run from the repository root.

~~~sh
python -B verify.py
~~~

[verify.py](verify.py) forms every legal multiset by combining offline bin contents. It traverses every legal history, checks each multiset's multinomial count and compares the winners with [strategy.py](strategy.py). It also checks the obstruction inputs for 4 through 8 bins and exhausts the two-policy prefix pairs. The proof for arbitrary bin counts is below.

| Four-bin check | Count |
|---|---:|
| Legal multisets including the empty one | 345 |
| Nonempty histories per order | 42,165 |
| Orders × histories | 5,059,800 |
| Histories with peaks 4, 5, 5 in the listed order | 1,434 |
| Histories with all three peaks equal | 40,731 |

To place a stream, run `python -B strategy.py` and enter one size per line. The program prints a one-based bin number after each item. It defaults to `34201` on four bins. An optional argument selects an order, for example `python -B strategy.py 43201`.

## Proof of the classification

### Four forced comparisons

Suppose `m ≥ 4`. Read the following rows in order, assuming all earlier requirements hold. Each digit is one item. Each row gives an offline-feasible counterexample if the indicated comparison is violated.

| Required | Prefix | Remaining items | Why the order fails |
|---|---|---|---|
| 2 ≻ 0 | `22` | m − 1 fours | Two bins have load 2, leaving only m − 2 places for fours. |
| 0 ≻ 1 | `111` | m threes | All three ones accumulate on one bin. The threes now need m other bins. |
| 3 ≻ 0 | `2132` | m − 2 fours | The nonzero loads are 3, 3 and 2. Only m − 3 bins can take a four. |
| 4 ≻ 2 | `21121` | m − 1 threes | The first three items make 4. The next two make 3 on a second bin. Only m − 2 bins can take a three. |

Offline, pair the twos whenever present. Put each three and each four in its own bin and pair each one with a different three. The rows need at most m bins. The forced partial order is

<pre>4 ≻ 2 ≻ 0 ≻ 1     and     3 ≻ 0.</pre>

Inserting 3 into that chain gives exactly the three orders claimed.

### Why the three orders fail for every m ≥ 5

Give `211121` followed by m − 1 threes. Each surviving order builds a load of 5 from `2111` and a second load of 3 from `21`. Only m − 2 bins can accept a three, each at most once. Offline, pair the twos and put the four ones with four distinct threes. There are enough threes precisely when m ≥ 5.

### Why all three succeed for m = 4

Suppose an item of size `x` is the first failure. Every bin has load at least `6 − x`, so x = 1 or 2 would violate the volume bound. Hence x is 3 or 4, total load before failure is at most 13 and every bin has load at least 2.

**A load of 2 cannot coexist with another 2 or a 3.** Creating a 2 requires putting a 2 onto 0 or a 1 onto 1. Both 2 and 3 outrank those targets and could accept the item. Thus neither was present. While this 2 remains, items of sizes 1, 2 and 3 prefer it to 0 and 1, and a 4 cannot create a 2 or 3. Consequently a 2 before failure would force total load at least 2 + 3 × 4 = 14.

The only remaining load profiles are `3333` and `3334`. No bin has ever reached 5. Of the bins now at 3, consider the first one to reach that level. It stayed there. Each of the others must have received a single 3 on an empty bin. A load of 2 could not coexist with the persistent 3, and a size 2 would prefer that 3 to a load of 1.

Choose one such single-item bin. It was always empty or at 3. In both cases it outranks load 1 for items of size 1 or 2. Hence neither item size was ever placed on a 1.

Assign weights 0, 1, 2, 2 to sizes 1, 2, 3, 4 respectively. A capacity-4 offline bin has weight at most 2. Any bin now at load at least 3 but weight below 2 must have started with `21`. At most one bin did so. After the first such placement its load stays at 3 or 4. A 3 rules out a concurrent 2, and a 4 outranks a 2 for a new 1. Thus, counting the failed item,

<pre>total weight ≥ 2 + 2 + 2 + 1 + 2 = 9 &gt; 4 × 2.</pre>

This contradiction proves sufficiency.

### Comparing the winners

`42301` and `43201` differ only in comparing 2 with 3, which never coexist. At the first divergence between `34201` and `43201`, a 1 sees both 3 and 4. The latter order immediately attains 5 and the former never exceeds 5. Thus `34201` is weakly better on every input and strictly better on some, including `431`.

## Application to two randomized choices

On **four bins**, choose one of at most two arbitrary deterministic online policies before the stream starts, with any probabilities. An input is fixed independently of the draw. The optimal worst-input expected peak is **5/4** in the original units. A winning order supplies the upper bound.

For the lower bound, the following equal-length streams all have volume 16. A perfect packing has peak 4. Let k be the number of occupied bins after the common prefix `1111`.

| Input | Offline packing | Necessary for peak 4 |
|---|---|---|
| `11113333` | 13, 13, 13, 13 | k = 4 |
| `11114332` | 4, 13, 13, 112 | k = 3 |
| `11114422` | 4, 4, 112, 112 | k ≤ 2 |

Each four needs an empty bin and each three needs a single one. Each policy can satisfy at most one row. Some row defeats both policies, even if they know the length. It can be chosen before the draw. Both peaks there are at least 5, so the expectation is at least 5 for any mixing probability. The argument does not address unrestricted randomization.

## Prior work and scope

[Azar and Regev, Sections 3 and 5](https://www.cs.tau.ac.il/~azar/binstretch.pdf#page=4) give algorithm families and a four-bin bound of 19/13, which already rounds down to 5/4 on this grid. Their ALG12 with α = 6/13, after an initial 2, chooses load 0 for a 1 and load 2 for another 2. A single ranking cannot make both choices. ALG1 permits the three winners but also permits `23401`, which fails on `21121333`.

[Lhomme, Catusse and Brauner](https://arxiv.org/pdf/2405.19071#page=8) study two-policy mixtures. [Perera, Theorem 4](https://github.com/praveenperera/math/blob/e1ee071746bc8b656077db6d7d9b9a3117c208ce/randomized-bin-stretching/paper.typ#L105-L134) supplies a three-bin quarter-grid obstruction. Prepending a full item to each of those inputs also yields the four-bin lower bound. The contribution presented here is the restricted classification and its proof. No priority or peer review is claimed.

The argument and software were developed and checked with AI assistance.
