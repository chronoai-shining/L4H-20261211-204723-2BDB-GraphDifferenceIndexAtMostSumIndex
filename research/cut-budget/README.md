# A bound from cross-edge sums and same-side differences

For an injective integer vertex labelling \(f\) and a cut, let \(C\) be the set of \(f(u)+f(v)\) over edges crossing the cut, and let \(M\) be the set of \(|f(u)-f(v)|\) over edges within either side. Lean verifies that some injective integer vertex labelling has at most \(|C|+|M|\) distinct edge differences. Therefore the desired inequality holds for that original labelling whenever this sum is at most its number of distinct edge sums. [Haslegrave, Conjecture 5.3](https://arxiv.org/abs/2104.06959v3)

Translate all labels into positive integers and negate them on one side of the cut. Distinct labels stay distinct. A crossing edge's difference is determined by its original sum. A same-side edge keeps its original difference. Counting the two image sets gives the bound.

The example in the Lean file consists of a triangle and four disjoint edges. Each triangle edge has a repeated sum, so no cut crosses all repeated-sum edges. For the displayed cut, the cross sums are 2, 5 and 7. The two same-side edges both have difference 2. The original sums are 2, 5, 7 and 102. Lean checks the exact count and the impossibility of cutting the repeated-sum triangle. The full graph conjecture remains open.

## Replay

With the repository's pinned Mathlib environment built, run from the repository root.

```sh
topic_root=$PWD
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
build_dir=$(mktemp -d)
cp lean/targets/proposition/Target.lean research/cut-budget/CutBudget.lean "$build_dir/"
cd "$build_dir"
export LEAN_PATH="$PWD:$mathlib_path"
lean +leanprover/lean4:v4.35.0 -t 0 -DwarningAsError=true -o Target.olean Target.lean
lean +leanprover/lean4:v4.35.0 -t 0 -DwarningAsError=true CutBudget.lean
```

Codex developed and checked the proof. Original additions are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

## An obstruction for every sum-minimizing labelling

The new graph has vertices labelled −4 through 6, with an edge between distinct vertices whose sum is 1, 2 or 3. Lean checks that three sums are optimal, since the graph contains a triangle, and that a separate labelling gives three distinct differences.

For every sum-minimizing labelling and every cut, the number of crossing sums plus the number of same-side differences is at least four. If each sum appears on the cut, the triangle supplies a same-side edge. If a sum is absent from the cut, all of its edges are on the same side. The graph has 30 oriented edges, and each of the other two sum classes has at most 11, so the missing class has at least eight orientations. Its unordered edges have distinct absolute differences because their common sum and an absolute difference determine the two labels. It therefore contributes at least four difference values.

After the replay above, compile the first file to an object and run the obstruction from the same build directory.

```sh
lean +leanprover/lean4:v4.35.0 -t 0 -DwarningAsError=true -o CutBudget.olean CutBudget.lean
cp "$topic_root/research/cut-budget/CutBudgetObstruction.lean" .
lean +leanprover/lean4:v4.35.0 -t 0 -DwarningAsError=true CutBudgetObstruction.lean
```

## At most two edge sums

`HaslegraveTwoSums.acyclic_of_two_sums` shows that a graph with an injective labelling whose edge sums lie in a set of size at most two has no cycle. Starting at a maximum label on any proposed cycle, the edge with the smaller sum leads to a vertex whose other cycle edge has the larger sum. That next edge would reach a label larger than the maximum.

`HaslegraveTwoSums.difference_bound_of_at_most_two_sums` applies the bipartite construction to this forest. It proves the conjectured bound for every injective labelling with at most two distinct sums. Compile `CutBudget.lean` into the isolated build directory as above, then run `lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true TwoSums.lean` there.

## Degree restriction from the number of edge sums

`HaslegraveSumDegeneracy.exists_degree_lt_allowed_sums` applies to every nonempty finite vertex set. If the injective labels give edge sums in an allowed set of (kge2) integers, some vertex has degree at most (k-1) within that vertex set. If all degrees were at least (k), each vertex would realize every allowable sum. From a largest label, taking an edge with a lower sum followed by one with a higher sum would reach a still larger label.

Run `lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true research/cut-budget/SumDegeneracy.lean` with the pinned Mathlib environment.

## Consecutive edge sums

`HaslegraveIntervalSums.difference_le_sum_of_interval` proves the fixed-label inequality when the edge sums form a nonempty interval of consecutive integers. More generally, `HaslegraveIntervalSums.difference_bound_of_sum_interval` bounds the number of differences by the size of any interval containing the sums.

Translate the input labels to center that interval near zero. Then send a nonnegative label \(t\) to \(2t\) and a negative label \(t\) to \(-2t-1\). The two branches have disjoint parities. For an interval of odd size \(k\), all positive edge differences belong to \(\{1,\ldots,k\}\). For even \(k\), they belong to \(\{1,\ldots,k+1\}\setminus\{k\}\). Each permitted set has size \(k\).

Run `lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true research/cut-budget/IntervalSums.lean` with the pinned Mathlib environment. The general graph conjecture remains open.

## Edge sums in an arithmetic progression

`HaslegraveProgressionSums.difference_bound_of_sum_progression` bounds the number of edge differences by the length of any positive-step arithmetic progression containing the original sums. If the sums fill the progression, `HaslegraveProgressionSums.difference_le_sum_of_progression` gives the fixed-label inequality.

Reduce the labels modulo the common step. Edges pair complementary residues, which form disjoint singleton or two-element classes. Within each class, take the quotient labels and shift one residue class far enough to preserve injectivity. The normalized sums then lie in a consecutive interval of the same size. Center and fold each class. The same finite set of permitted differences works in every class. Translate the results into disjoint blocks to preserve injectivity across classes.

With the pinned Mathlib environment on `LEAN_PATH`, copy `IntervalSums.lean` and `ProgressionSums.lean` to an isolated directory and put that directory on `LEAN_PATH`. Compile `IntervalSums.lean` to `IntervalSums.olean` and then check `ProgressionSums.lean`. Lean 4.35.0 checked both files with `--trust=0 -DwarningAsError=true`.

## Separate arithmetic progressions on different components

A single set of $k$ possible absolute differences works whenever each connected component has its edge sums inside an arithmetic progression of length at most $k$. The initial terms and positive common differences may vary by component. Pad the shorter progressions to length $k$, apply the previous construction in each component, and translate the resulting labels into disjoint integer intervals. Translations preserve the edge differences because every edge stays within one component.

`component_progressions_share_differences` works for any partition with every edge internal to one part. `difference_le_sum_of_component_progressions` proves the fixed-label inequality if the common length bound is at most the original number of distinct edge sums. It follows in particular when each nonempty local edge-sum set is an arithmetic progression, even when the union of the sets has large gaps. The unrestricted conjecture remains open.

Compile `IntervalSums`, `ProgressionSums`, and `ComponentProgressions` in that order in the pinned environment. Codex developed the new gluing argument. The original additions are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
