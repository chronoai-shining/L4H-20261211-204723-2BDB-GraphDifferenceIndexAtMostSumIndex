import IntervalSums

open scoped BigOperators

namespace HaslegraveProgressionSums

open HaslegraveIntervalSums

private theorem partner_mod {x y start step index : ℤ}
    (h : x + y = start + index * step) :
    (start - x % step) % step = y % step := by
  have hEq : y = (start - x) + index * step := by omega
  calc
    (start - x % step) % step = (start - x) % step := by
      rw [Int.sub_emod, Int.sub_emod start x step, Int.emod_emod]
    _ = y % step := by simp [hEq]

private theorem quotient_sum {x y start step index : ℤ} (stepPos : 0 < step)
    (h : x + y = start + index * step) :
    x / step + y / step = (start - (x % step + y % step)) / step + index := by
  have hmul : (x / step + y / step) * step =
      (start - (x % step + y % step)) + index * step := by
    rw [add_mul]
    have hx := Int.emod_add_ediv_mul x step
    have hy := Int.emod_add_ediv_mul y step
    omega
  have hdiv := congrArg (fun a : ℤ => a / step) hmul
  simpa [Int.mul_ediv_cancel _ stepPos.ne', Int.add_mul_ediv_right _ _ stepPos.ne'] using hdiv

private theorem abs_le_total {V : Type*} [Fintype V] (value : V → ℤ) (i : V) :
    |value i| ≤ ∑ j, |value j| :=
  Finset.single_le_sum (fun j _ => abs_nonneg (value j)) (Finset.mem_univ i)

/-- An injective labelling whose edge sums lie in an arithmetic progression
of `count` terms yields an injective labelling with at most `count`
distinct absolute edge differences in a set depending only on `count`. -/
theorem progression_label_in_common_differences {V : Type*} [Fintype V] (G : SimpleGraph V)
    (label : V → ℤ) (inj : Function.Injective label) {start step : ℤ}
    {count : ℕ} (stepPos : 0 < step)
    (allowed : ∀ u v, G.Adj u v →
      ∃ j : ℤ, 0 ≤ j ∧ j < (count : ℤ) ∧ label u + label v = start + j * step) :
    ∃ g : V → ℤ, Function.Injective g ∧
      ∀ u v, G.Adj u v → (g u - g v).natAbs ∈ permittedDifferences count := by
  let residue (u : V) : ℤ := label u % step
  let quot (u : V) : ℤ := label u / step
  let partner (r : ℤ) : ℤ := (start - r) % step
  let pairKey (u : V) : ℤ := min (residue u) (partner (residue u))
  let separation : ℤ := 2 * (∑ u, |quot u|) + 1
  let shifted (u : V) : ℤ := quot u + if residue u = pairKey u then 0 else separation
  let low (r : ℤ) : ℤ := (start - (r + partner r)) / step +
    if r = partner r then 0 else separation
  let center (r : ℤ) : ℤ := -((2 * low r + (count : ℤ) + 2) / 4)
  let folded (u : V) : ℤ := foldLabel (shifted u + center (pairKey u))
  let block : ℤ := (∑ u, |folded u|) + 1
  let g (u : V) : ℤ := folded u + pairKey u * block

  have hfold_nonneg (u : V) : 0 ≤ folded u := by
    unfold folded foldLabel
    split <;> omega
  have hfold_lt (u : V) : folded u < block := by
    have h := abs_le_total folded u
    rw [abs_of_nonneg (hfold_nonneg u)] at h
    dsimp only [block]
    omega
  have blockPos (u : V) : 0 < block := lt_of_le_of_lt (hfold_nonneg u) (hfold_lt u)
  have hkey (u : V) : g u / block = pairKey u := by
    unfold g
    rw [Int.add_mul_ediv_right _ _ (blockPos u).ne',
      Int.ediv_eq_zero_of_lt (hfold_nonneg u) (hfold_lt u), zero_add]
  have gInj : Function.Injective g := by
    intro u v h
    have hpair : pairKey u = pairKey v := by
      rw [← hkey u, h, hkey]
    have hlift : shifted u = shifted v := by
      have he : folded u = folded v := by
        simpa only [g, hpair, add_left_inj] using h
      have ht := foldLabel_injective he
      simpa only [hpair, add_left_inj] using ht
    have hres : residue u = residue v := by
      have hu := abs_le.mp (abs_le_total quot u)
      have hv := abs_le.mp (abs_le_total quot v)
      change quot u + (if residue u = pairKey u then 0 else separation) =
        quot v + (if residue v = pairKey v then 0 else separation) at hlift
      by_cases huc : residue u = pairKey u <;> by_cases hvc : residue v = pairKey v
      · exact huc.trans (hpair.trans hvc.symm)
      · simp only [huc, hvc, ite_true, ite_false, add_zero] at hlift
        dsimp only [separation] at hlift
        omega
      · simp only [huc, hvc, ite_true, ite_false, add_zero] at hlift
        dsimp only [separation] at hlift
        omega
      · have hu' : partner (residue u) = pairKey u := by
          unfold pairKey at huc ⊢
          exact (min_eq_right (le_of_not_ge (fun h => huc (min_eq_left h).symm))).symm
        have hv' : partner (residue v) = pairKey v := by
          unfold pairKey at hvc ⊢
          exact (min_eq_right (le_of_not_ge (fun h => hvc (min_eq_left h).symm))).symm
        have hp : partner (residue u) = partner (residue v) := hu'.trans (hpair.trans hv'.symm)
        have hsubtract (i : V) : (start - partner (residue i)) % step = residue i := by
          dsimp only [partner]
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
          ring_nf
          exact Int.emod_emod _ _
        rw [← hsubtract u, hp, hsubtract]
    have hquot : quot u = quot v := by
      simpa only [shifted, hres, hpair, add_left_inj] using hlift
    apply inj
    have hu := Int.emod_add_ediv_mul (label u) step
    have hv := Int.emod_add_ediv_mul (label v) step
    change residue u + quot u * step = label u at hu
    change residue v + quot v * step = label v at hv
    rw [← hu, ← hv, hres, hquot]

  have good (u v : V) (edge : G.Adj u v) :
      ((g u - g v).natAbs) ∈ permittedDifferences count := by
    obtain ⟨j, jlo, jhi, hsum⟩ := allowed u v edge
    have partnerU : partner (residue u) = residue v := partner_mod hsum
    have partnerV : partner (residue v) = residue u := partner_mod (index := j) (by rw [add_comm]; exact hsum)
    have hpair : pairKey u = pairKey v := by
      simp only [pairKey, partnerU, partnerV, min_comm]
    have hsums : shifted u + shifted v = low (pairKey u) + j := by
      have hquot := quotient_sum stepPos hsum
      change quot u + quot v = (start - (residue u + residue v)) / step + j at hquot
      by_cases her : residue u ≤ residue v
      · have hu : pairKey u = residue u := by simp [pairKey, partnerU, min_eq_left her]
        have hv : pairKey v = residue u := hpair.symm.trans hu
        have hU : shifted u = quot u := by simp [shifted, hu]
        have hV : shifted v = quot v + (if residue u = residue v then 0 else separation) := by
          simp [shifted, hv, eq_comm]
        have hlow : low (pairKey u) = (start - (residue u + residue v)) / step +
            (if residue u = residue v then 0 else separation) := by
          simp only [low, hu, partnerU]
        rw [hU, hV, hlow]
        omega
      · have hVU : residue v ≤ residue u := le_of_not_ge her
        have hu : pairKey u = residue v := by simp [pairKey, partnerU, min_eq_right hVU]
        have hv : pairKey v = residue v := hpair.symm.trans hu
        have hU : shifted u = quot u + (if residue v = residue u then 0 else separation) := by
          simp [shifted, hu, eq_comm]
        have hV : shifted v = quot v := by simp [shifted, hv]
        have hlow : low (pairKey u) = (start - (residue u + residue v)) / step +
            (if residue v = residue u then 0 else separation) := by
          simp only [low, hu, partnerV, add_comm (residue v) (residue u)]
        rw [hU, hV, hlow]
        omega
    let L := low (pairKey u)
    let t := center (pairKey u)
    have hcenter : -3 ≤ 2 * L + (count : ℤ) - 1 + 4*t ∧
        2 * L + (count : ℤ) - 1 + 4*t ≤ 0 := by
      dsimp only [t, center, L]
      omega
    have hfDiff : g u - g v = folded u - folded v := by
      dsimp only [g]
      rw [hpair]
      ring
    have hpos : 0 < (g u - g v).natAbs := Int.natAbs_pos.mpr
      (sub_ne_zero.mpr (fun he => edge.ne (gInj he)))
    have ranges := fold_difference_ranges (x := shifted u + t) (y := shifted v + t)
      (lower := L + 2*t) (upper := L + (count : ℤ) - 1 + 2*t) (count := count)
      (by dsimp only [L]; omega) (by dsimp only [L]; omega)
      (by omega) (by omega) (by omega)
    have hranges : ((count % 2 = 0 → (g u - g v).natAbs ≤ count + 1 ∧
        (g u - g v).natAbs ≠ count) ∧
        (count % 2 = 1 → (g u - g v).natAbs ≤ count)) := by
      rw [hfDiff]
      simpa only [folded, t, ← hpair] using ranges
    unfold permittedDifferences
    split
    · rename_i evenCount
      exact Finset.mem_erase.mpr ⟨(hranges.1 evenCount).2,
        Finset.mem_Icc.mpr ⟨hpos, (hranges.1 evenCount).1⟩⟩
    · rename_i oddCount
      exact Finset.mem_Icc.mpr ⟨hpos, hranges.2 (by omega)⟩
  exact ⟨g, gInj, good⟩

/-- An injective labelling with sums in a progression gives at most its length
many absolute edge differences. -/
theorem difference_bound_of_sum_progression {n : ℕ} (G : SimpleGraph (Fin n))
    (label : Fin n → ℤ) (inj : Function.Injective label) {start step : ℤ}
    {count : ℕ} (stepPos : 0 < step) (countPos : 0 < count)
    (allowed : ∀ u v, G.Adj u v →
      ∃ j : ℤ, 0 ≤ j ∧ j < (count : ℤ) ∧ label u + label v = start + j * step) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      Set.ncard {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ≤ count := by
  obtain ⟨g, injG, good⟩ := progression_label_in_common_differences G label inj stepPos allowed
  refine ⟨g, injG, ?_⟩
  have subset : {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ⊆
      (permittedDifferences count : Set ℕ) := by
    rintro _ ⟨u,v,edge,rfl⟩
    exact good u v edge
  simpa only [Set.ncard_coe_finset, permittedDifferences_card countPos] using
    Set.ncard_le_ncard subset (permittedDifferences count).finite_toSet

def sumProgression (start step : ℤ) (count : ℕ) : Finset ℤ :=
  (Finset.range count).image fun (j : ℕ) => start + (j : ℤ) * step

/-- The fixed-label inequality when the edge-sum set itself is an arithmetic progression. -/
theorem difference_le_sum_of_progression {n : ℕ} (G : SimpleGraph (Fin n))
    (label : Fin n → ℤ) (inj : Function.Injective label) {start step : ℤ} {count : ℕ}
    (stepPos : 0 < step) (countPos : 0 < count)
    (full : {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} =
      (sumProgression start step count : Set ℤ)) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      Set.ncard {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ≤
        Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} := by
  have cardProgression : (sumProgression start step count).card = count := by
    unfold sumProgression
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    exact_mod_cast mul_right_cancel₀ stepPos.ne' (add_left_cancel h)
  rw [full, Set.ncard_coe_finset, cardProgression]
  apply difference_bound_of_sum_progression G label inj stepPos countPos
  intro u v edge
  have hmem : label u + label v ∈ (sumProgression start step count : Set ℤ) := by
    rw [← full]
    exact ⟨u, v, edge, rfl⟩
  obtain ⟨j, hlt, hj⟩ := Finset.mem_image.mp hmem
  exact ⟨j, by exact_mod_cast Nat.zero_le j, by exact_mod_cast Finset.mem_range.mp hlt, hj.symm⟩

end HaslegraveProgressionSums

#print axioms HaslegraveProgressionSums.difference_bound_of_sum_progression
#print axioms HaslegraveProgressionSums.difference_le_sum_of_progression
