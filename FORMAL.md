# Fixed load orders and the two-policy bound · 固定负载顺序与双策略下界

[QuarterOrders.lean](QuarterOrders.lean) formalizes the main classification and the common-input obstruction in [the reference version](https://github.com/alenlili/quarter-bin-stretching-priority-orders/tree/95e4e1c81bef416c774e8ac6b8b6970778b3577d). It uses only Lean 4.24.0 with its bundled `Std`.

## Model and results

All units are quarters. `Offline m xs` requires item sizes 1–4 and an explicit packing into exactly `m` bins of capacity 4, allowing empty bins. The flattened packing must be a permutation of the stream. `State` counts bins at each load from 0 through 5. Moving one bin between counts gives the same state for every tie choice. `pick` tries the listed loads in order, skipping absent or infeasible ones. `Works` requires success on **every** offline-feasible stream.

* `four` proves the equivalence for every permutation of 0 through 4. Precisely `34201`, `42301` and `43201` work at capacity 5 on four bins.
* `fiveOrMore` excludes every such fixed order for every integer `m ≥ 5`. This restriction concerns a single ranking shared by all item sizes. It gives no impossibility result for general online policies on those bin counts.
* `upper` constructs a deterministic four-bin policy at capacity 5. `twoPolicies` gives **one** offline-feasible length-eight stream of volume 16 on which any two given deterministic policies both fail at capacity 4. Both use the same history model. A policy sees the current and previous items in reverse chronological order and returns the current load of its chosen bin. An online rule that uses bin identities or internal memory also determines this load from the history for a fixed initial state. The three witness streams have the same length.
* Taking the two policies equal gives the deterministic lower bound. Since loads are integral, every valid assignment exceeding 4 reaches at least 5. Any mixture of the two policies therefore has expected peak at least 5 on that same input, regardless of the probabilities. Together with `upper`, the optimal guarantee is 5/4 for these policy classes. The expectation and rescaling are mathematical consequences of the Lean statements. Unrestricted randomization is outside their scope.

## How the proof works

For sufficiency the proof inducts over the stream. The README weights 0, 1, 2, 2 satisfy `3 × weight ≤ 2 × size`, so each offline bin has weight at most 2. Before a placement, let `b,c,d` count loads 2, 3, 4 and let `w` be weight already placed. The invariant has `b ≤ 1` and `b × c = 0`. If there is no 5 and either an empty bin or at least two threes, then `b + 2(c+d) ≤ w + 1` and, when `c+d = 0`, `b ≤ w`. These inequalities and the two budgets rule out failure. Lean proves their preservation for the allowed moves.

For necessity Lean proves that the generated permutation list covers every order and checks the short prefixes in the README. `blocked_sound` lifts a prefix obstruction to any number of extra empty bins. Each additional large item consumes one eligible slot, while the added items fit in separate offline bins. The policy lower bound separately proves that the possible continuations after `1111` cover every successful policy run, then checks the three suffixes `3333`, `4332`, `4422`.

The proof does not verify Python execution, the history counts, tie-breaking by bin number, or comparisons of the winners’ peaks. The original [verifier](verify.py) supplies separate computational checks.

## 中文对照

`Offline` 要求每件大小为 1 至 4，给出恰好 m 个容量 4 的离线箱，允许空箱。摊平后的物品列表必须与输入互为排列。在线状态统计负载 0 至 5 各有几箱。同一负载下任选一箱，计数变化相同。规则按顺序取第一个存在且放入后不超过 5 的负载。

* `four` 对 0 至 4 的所有排列证明四机充要条件。恰好 `34201`、`42301`、`43201` 能处理全部离线可行输入。
* `fiveOrMore` 对任意整数 m ≥ 5 排除所有固定顺序。此结论限于所有物品大小共用一个顺序的规则，不能推出一般在线算法在这些机器数下的极限。
* `upper` 在同一在线策略模型中给出四机容量 5 的确定性上界。`twoPolicies` 证明给定任意两个确定性策略，存在同一条长度 8、总体积 16 的合法输入，使二者在容量 4 下都失败。策略看到从当前物品开始倒序排列的完整历史，返回所选箱在放置前的负载。固定初始状态后，使用箱号或内存的确定性算法也由历史确定这一负载。三个候选输入等长。
* 令两个策略相同即可得到确定性下界。合法放置的峰值为整数，超过 4 就至少为 5。输入可以在抽签之前选定，因此任意概率混合这两个策略，期望峰值也至少为 5。结合上界，四机确定性及至多双策略预先随机选择的最优保证均为 5/4。期望和单位换算是定理的数学推论。未涉及无限制随机算法。

充分性按输入归纳。沿用 README 的重量 0、1、2、2，由三倍重量不超过两倍大小可知每个离线箱重量至多为 2。令 b、c、d 分别为当前负载 2、3、4 的箱数，w 为已放物品的总重量。证明保持 b ≤ 1 且 b × c = 0。在没有负载 5，且存在空箱或至少两个负载 3 时，还保持 b + 2(c+d) ≤ w + 1。若此时 c+d = 0，则 b ≤ w。这些条件与体积、重量上限共同排除放置失败。

必要性先证明排列枚举完备，再核查 README 的短前缀。`blocked_sound` 将阻碍扩展到任意多个额外空箱。每增加一个大件就消耗一个可用位置，离线时它可单独装箱。双策略下界另行证明可达状态覆盖任意成功策略的执行，再对公共前缀 `1111` 后的三个后缀 `3333`、`4332`、`4422` 核查。

未形式化 Python 执行、历史计数、按最小箱号打破平局或三个胜出规则的峰值比较。原仓库的[核验程序](verify.py)可独立复查枚举数据。

## Replay · 复验

Run at the repository root with Lean 4.24.0. 在仓库根目录运行。

```sh
lean -j1 QuarterOrders.lean
```

Expected exit status 0 and the following output. 正常退出码为 0，输出如下。

```text
'QuarterOrders.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterOrders.blocked_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterOrders.four' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterOrders.fiveOrMore' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterOrders.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuarterOrders.twoPolicies' depends on axioms: [propext, Classical.choice, Quot.sound]
```
