import ProgressionSums

namespace HaslegraveProgressionSums

open HaslegraveIntervalSums
open scoped BigOperators

/-- Different components can use unrelated arithmetic progressions. The common
length bound gives a single set of allowed differences for the whole graph. -/
theorem component_progressions_share_differences {V : Type*} [Fintype V]
    (G : SimpleGraph V) {p : Nat} (part : V → Fin p)
    (within : ∀ u v, G.Adj u v → part u = part v)
    (label : V → ℤ) (injective : Function.Injective label)
    {count : Nat} (start step : Fin p → ℤ) (positive : ∀ c, 0 < step c)
    (allowed : ∀ u v, G.Adj u v →
      ∃ j : ℤ, 0 ≤ j ∧ j < (count : ℤ) ∧
        label u + label v = start (part u) + j * step (part u)) :
    ∃ g : V → ℤ, Function.Injective g ∧
      ∀ u v, G.Adj u v → (g u - g v).natAbs ∈ permittedDifferences count := by
  classical
  let Vertex (c : Fin p) := {v : V // part v = c}
  have pieces (c : Fin p) : ∃ f : Vertex c → ℤ, Function.Injective f ∧
      ∀ u v : Vertex c, G.Adj u.val v.val → (f u - f v).natAbs ∈ permittedDifferences count := by
    refine progression_label_in_common_differences (start := start c) (G.induce {v | part v = c})
      (fun v => label v.val) (fun _ _ eq => Subtype.ext (injective eq)) (positive c) ?_
    intro u v edge
    have same : part u.val = c := u.property
    obtain ⟨j, nonneg, below, hsum⟩ := allowed u.val v.val edge
    rw [same] at hsum
    exact ⟨j, nonneg, below, hsum⟩
  choose piece pieceInj good using pieces
  let basic (v : V) : ℤ := piece (part v) ⟨v, rfl⟩
  have evaluate (c : Fin p) (v : Vertex c) : basic v.val = piece c v := by
    rcases v with ⟨v, hv⟩
    change part v = c at hv
    subst c
    rfl
  let spread : ℤ := ∑ v, |basic v|
  let block : ℤ := 2 * spread + 1
  let g (v : V) : ℤ := basic v + spread + (part v).val * block
  have blockPos : 0 < block := by
    dsimp [block, spread]
    positivity
  have coordinate (v : V) : g v / block = (part v).val := by
    have bound : |basic v| ≤ spread := Finset.single_le_sum
      (fun u _ => abs_nonneg (basic u)) (Finset.mem_univ v)
    have both := abs_le.mp bound
    unfold g
    rw [Int.add_mul_ediv_right _ _ blockPos.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by dsimp [block]; omega), zero_add]
  refine ⟨g, ?_, ?_⟩
  · intro u v equal
    have parts : part u = part v := by
      apply Fin.ext
      exact_mod_cast (coordinate u).symm.trans ((congrArg (· / block) equal).trans (coordinate v))
    have values : basic u = basic v := by
      simpa only [g, parts, add_left_inj] using equal
    let x : Vertex (part u) := ⟨u, rfl⟩
    let y : Vertex (part u) := ⟨v, parts.symm⟩
    rw [evaluate _ x, evaluate _ y] at values
    exact congrArg Subtype.val (pieceInj (part u) values)
  · intro u v edge
    have parts := within u v edge
    let x : Vertex (part u) := ⟨u, rfl⟩
    let y : Vertex (part u) := ⟨v, parts.symm⟩
    have differences : g u - g v = basic u - basic v := by
      unfold g
      rw [parts]
      ring
    rw [differences, evaluate _ x, evaluate _ y]
    exact good (part u) x y edge

/-- If the local length bound does not exceed the number of distinct global
edge sums, this proves the fixed-label sum-to-difference inequality. -/
theorem difference_le_sum_of_component_progressions {n p : Nat}
    (G : SimpleGraph (Fin n)) (part : Fin n → Fin p)
    (within : ∀ u v, G.Adj u v → part u = part v)
    (label : Fin n → ℤ) (injective : Function.Injective label)
    {count : Nat} (nonempty : 0 < count)
    (start step : Fin p → ℤ) (positive : ∀ c, 0 < step c)
    (allowed : ∀ u v, G.Adj u v →
      ∃ j : ℤ, 0 ≤ j ∧ j < (count : ℤ) ∧
        label u + label v = start (part u) + j * step (part u))
    (budget : count ≤ Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s}) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      Set.ncard {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ≤
        Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} := by
  obtain ⟨g, injG, good⟩ := component_progressions_share_differences
    G part within label injective start step positive allowed
  refine ⟨g, injG, ?_⟩
  have subset : {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ⊆
      (permittedDifferences count : Set ℕ) := by
    rintro _ ⟨u,v,edge,rfl⟩
    exact good u v edge
  have bound := Set.ncard_le_ncard subset (permittedDifferences count).finite_toSet
  rw [Set.ncard_coe_finset, permittedDifferences_card nonempty] at bound
  exact bound.trans budget

end HaslegraveProgressionSums

#print axioms HaslegraveProgressionSums.component_progressions_share_differences
#print axioms HaslegraveProgressionSums.difference_le_sum_of_component_progressions
