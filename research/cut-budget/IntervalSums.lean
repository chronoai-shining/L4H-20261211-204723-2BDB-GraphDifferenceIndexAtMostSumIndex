import Mathlib

namespace HaslegraveIntervalSums

def foldLabel (t : ℤ) : ℤ := if 0 ≤ t then 2*t else -2*t-1

theorem foldLabel_injective : Function.Injective foldLabel := by
  intro x y h
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [foldLabel, hx, hy, ite_true, ite_false] at h <;> omega

theorem fold_difference_ranges {x y lower upper : ℤ} {count : ℕ}
    (hlo : lower ≤ x+y) (hhi : x+y ≤ upper)
    (hcenterLo : -3 ≤ lower+upper) (hcenterHi : lower+upper ≤ 0)
    (hcount : (count : ℤ) = upper-lower+1) :
    let d := (foldLabel x-foldLabel y).natAbs
    (count%2=0 → d ≤ count+1 ∧ d ≠ count) ∧
      (count%2=1 → d ≤ count) := by
  dsimp
  generalize hd : (foldLabel x-foldLabel y).natAbs = d
  have hsign : (d:ℤ) = foldLabel x-foldLabel y ∨ (d:ℤ) = -(foldLabel x-foldLabel y) := by
    rw [← hd]
    rcases Int.natAbs_eq (foldLabel x-foldLabel y) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by omega)
  constructor
  · intro heven
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
      simp only [foldLabel, hx, hy, ite_true, ite_false] at hsign <;>
      rcases hsign with hsign | hsign <;> omega
  · intro hodd
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
      simp only [foldLabel, hx, hy, ite_true, ite_false] at hsign <;>
      rcases hsign with hsign | hsign <;> omega

def permittedDifferences (count : ℕ) : Finset ℕ :=
  if count%2=0 then (Finset.Icc 1 (count+1)).erase count else Finset.Icc 1 count

theorem permittedDifferences_card {count : ℕ} (hpos : 0 < count) :
    (permittedDifferences count).card = count := by
  unfold permittedDifferences
  split
  · rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hpos, by omega⟩), Nat.card_Icc]
    omega
  · rw [Nat.card_Icc]
    omega

/-- Every injective integer labelling with sums in an interval of length k yields
an injective integer labelling with at most k distinct edge differences. -/
theorem difference_bound_of_sum_interval {n : ℕ}
    (G : SimpleGraph (Fin n)) (label : Fin n → ℤ) (hinj : Function.Injective label)
    {lower upper : ℤ} (hle : lower ≤ upper)
    (hallowed : ∀ u v, G.Adj u v → lower ≤ label u+label v ∧ label u+label v ≤ upper) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      Set.ncard {d : ℕ | ∃ u v, G.Adj u v ∧ (g u-g v).natAbs = d} ≤
        (upper-lower+1).toNat := by
  let count := (upper-lower+1).toNat
  let offset : ℤ := -((lower+upper+3)/4)
  let g := fun u => foldLabel (label u+offset)
  have hcount : (count : ℤ) = upper-lower+1 := Int.toNat_of_nonneg (by omega)
  have hcount_pos : 0 < count := by omega
  have hp : -3 ≤ lower+upper+4*offset ∧ lower+upper+4*offset ≤ 0 := by
    dsimp only [offset]
    omega
  have hginj : Function.Injective g := by
    intro u v he
    exact hinj (add_right_cancel (foldLabel_injective he))
  have hsub : {d : ℕ | ∃ u v, G.Adj u v ∧ (g u-g v).natAbs = d} ⊆
      (permittedDifferences count : Set ℕ) := by
    intro d hd
    obtain ⟨u,v,huv,rfl⟩ := hd
    obtain ⟨hlo, hhi⟩ := hallowed u v huv
    have hpos : 0 < (g u-g v).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun he => huv.ne (hginj he)))
    have ranges := fold_difference_ranges (x := label u+offset) (y := label v+offset)
      (lower := lower+2*offset) (upper := upper+2*offset) (count := count)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    change (g u-g v).natAbs ∈ permittedDifferences count
    unfold permittedDifferences
    split
    · rename_i heven
      obtain ⟨hhi', hne⟩ := ranges.1 heven
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨hpos, hhi'⟩⟩
    · rename_i hnot
      exact Finset.mem_Icc.mpr ⟨hpos, ranges.2 (by omega)⟩
  refine ⟨g, hginj, ?_⟩
  have hcard := Set.ncard_le_ncard hsub (permittedDifferences count).finite_toSet
  simpa only [Set.ncard_coe_finset, permittedDifferences_card hcount_pos] using hcard

/-- The fixed-label inequality in the topic when the edge-sum set is an interval. -/
theorem difference_le_sum_of_interval {n : ℕ}
    (G : SimpleGraph (Fin n)) (label : Fin n → ℤ) (hinj : Function.Injective label)
    {lower upper : ℤ} (hle : lower ≤ upper)
    (hinterval : {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} = Set.Icc lower upper) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      Set.ncard {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ≤
        Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} := by
  have hallowed (u v) (huv : G.Adj u v) :
      lower ≤ label u + label v ∧ label u + label v ≤ upper := by
    have hmem : label u + label v ∈ {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} :=
      ⟨u, v, huv, rfl⟩
    rwa [hinterval] at hmem
  rw [hinterval, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  rw [show upper + 1 - lower = upper - lower + 1 by omega]
  exact difference_bound_of_sum_interval G label hinj hle hallowed

end HaslegraveIntervalSums

#print axioms HaslegraveIntervalSums.difference_bound_of_sum_interval
#print axioms HaslegraveIntervalSums.difference_le_sum_of_interval
