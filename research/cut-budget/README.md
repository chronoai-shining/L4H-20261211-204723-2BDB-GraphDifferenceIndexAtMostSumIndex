# A bound from cross-edge sums and same-side differences

For an injective integer vertex labelling \(f\) and a cut, let \(C\) be the set of \(f(u)+f(v)\) over edges crossing the cut, and let \(M\) be the set of \(|f(u)-f(v)|\) over edges within either side. Lean verifies that some injective integer vertex labelling has at most \(|C|+|M|\) distinct edge differences. Therefore the desired inequality holds for that original labelling whenever this sum is at most its number of distinct edge sums. [Haslegrave, Conjecture 5.3](https://arxiv.org/abs/2104.06959v3)

Translate all labels into positive integers and negate them on one side of the cut. Distinct labels stay distinct. A crossing edge's difference is determined by its original sum. A same-side edge keeps its original difference. Counting the two image sets gives the bound.

The example in the Lean file consists of a triangle and four disjoint edges. Each triangle edge has a repeated sum, so no cut crosses all repeated-sum edges. For the displayed cut, the cross sums are 2, 5 and 7. The two same-side edges both have difference 2. The original sums are 2, 5, 7 and 102. Lean checks the exact count and the impossibility of cutting the repeated-sum triangle. The full graph conjecture remains open.

## Replay

With the repository's pinned Mathlib environment built, run from the repository root.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
build_dir=$(mktemp -d)
cp lean/targets/proposition/Target.lean research/cut-budget/CutBudget.lean "$build_dir/"
cd "$build_dir"
export LEAN_PATH="$PWD:$mathlib_path"
lean +leanprover/lean4:v4.35.0 -t 0 -DwarningAsError=true -o Target.olean Target.lean
lean +leanprover/lean4:v4.35.0 -t 0 -DwarningAsError=true CutBudget.lean
```

Codex developed and checked the proof. Original additions are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
