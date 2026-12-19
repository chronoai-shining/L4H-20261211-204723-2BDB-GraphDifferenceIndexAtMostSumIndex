import CutBudget

namespace HaslegraveCutObstruction

open Finset

def label (v : Fin 11) : ℤ := (v.val : ℤ)-4

def graph : SimpleGraph (Fin 11) where
  Adj x y := x ≠ y ∧ (label x+label y) ∈ ({1,2,3} : Finset ℤ)
  symm := ⟨by intro x y; simp [ne_comm, add_comm]⟩
  loopless := ⟨by simp⟩

instance : DecidableRel graph.Adj := by
  intro x y
  unfold graph
  infer_instance

private def pairs : Finset (Fin 11 × Fin 11) :=
  ((univ : Finset (Fin 11)).product univ).filter (fun p => graph.Adj p.1 p.2)

private def crosses (paint : Fin 11 → Bool) : Finset ℤ :=
  (pairs.filter fun p => paint p.1 ≠ paint p.2).image
    fun p => label p.1+label p.2

private def sameSide (paint : Fin 11 → Bool) : Finset ℕ :=
  (pairs.filter fun p => paint p.1 = paint p.2).image
    fun p => (label p.1-label p.2).natAbs

private def classDiffs (sum : ℤ) : Finset ℕ :=
  (pairs.filter fun p => label p.1+label p.2 = sum).image
    fun p => (label p.1-label p.2).natAbs

private theorem pair_mem {x y : Fin 11} : (x,y) ∈ pairs ↔ graph.Adj x y := by
  simp [pairs]

private theorem min_class_card (s : ℤ) (hs : s ∈ ({1,2,3} : Finset ℤ)) :
    5 ≤ (classDiffs s).card := by
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> decide

private theorem mono_of_absent (paint : Fin 11 → Bool) (s : ℤ) (absent : s ∉ crosses paint) :
    classDiffs s ⊆ sameSide paint := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
  obtain ⟨pair, eq⟩ := mem_filter.1 hp
  have same : paint p.1 = paint p.2 := by
    by_contra diff
    exact absent (mem_image.2 ⟨p, mem_filter.2 ⟨pair,diff⟩,eq⟩)
  exact mem_image.2 ⟨p, mem_filter.2 ⟨pair,same⟩,rfl⟩

private theorem triangle_obstruction (paint : Fin 11 → Bool) : (sameSide paint).Nonempty := by
  have h01 : graph.Adj 4 5 := by decide
  have h02 : graph.Adj 4 6 := by decide
  have h12 : graph.Adj 5 6 := by decide
  have pair (x y : Fin 11) (adj : graph.Adj x y) (same : paint x = paint y) :
    (sameSide paint).Nonempty :=
      ⟨(label x-label y).natAbs, mem_image.2 ⟨(x,y), mem_filter.2 ⟨pair_mem.2 adj,same⟩,rfl⟩⟩
  by_cases same01 : paint 4 = paint 5
  · exact pair 4 5 h01 same01
  by_cases same02 : paint 4 = paint 6
  · exact pair 4 6 h02 same02
  have same12 : paint 5 = paint 6 := by
    cases h0 : paint 4 <;> cases h1 : paint 5 <;> cases h2 : paint 6 <;> simp_all
  exact pair 5 6 h12 same12

theorem every_cut_exceeds_three (paint : Fin 11 → Bool) :
    3 < (crosses paint).card + (sameSide paint).card := by
  classical
  by_cases present : ({1,2,3} : Finset ℤ) ⊆ crosses paint
  · have count := card_le_card present
    have length : ({1,2,3} : Finset ℤ).card = 3 := by decide
    have positive := card_pos.2 (triangle_obstruction paint)
    omega
  · obtain ⟨s, hs, absent⟩ := not_subset.1 present
    have lower := (min_class_card s hs).trans (card_le_card (mono_of_absent paint s absent))
    omega

theorem label_injective : Function.Injective label := by decide

theorem original_sum_count : (pairs.image fun p => label p.1+label p.2).card = 3 := by decide

theorem any_label_three_sums (f : Fin 11 → ℤ) (inj : Function.Injective f) :
    3 ≤ (pairs.image fun p => f p.1+f p.2).card := by
  let triangleSums : Finset ℤ := {f 4+f 5, f 4+f 6, f 5+f 6}
  have different12 : f 4+f 5 ≠ f 4+f 6 :=
    fun eq => by have same := inj (by omega : f 5=f 6); exact (by decide : (5 : Fin 11) ≠ 6) same
  have different13 : f 4+f 5 ≠ f 5+f 6 :=
    fun eq => by have same := inj (by omega : f 4=f 6); exact (by decide : (4 : Fin 11) ≠ 6) same
  have different23 : f 4+f 6 ≠ f 5+f 6 :=
    fun eq => by have same := inj (by omega : f 4=f 5); exact (by decide : (4 : Fin 11) ≠ 5) same
  have size : triangleSums.card = 3 := by
    simp [triangleSums, Finset.card_insert_of_notMem, different12, different13, different23]
  have sub : triangleSums ⊆ (pairs.image fun p => f p.1+f p.2) := by
    intro s hs
    simp only [triangleSums, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact mem_image.2 ⟨(4,5), by decide,rfl⟩
    · exact mem_image.2 ⟨(4,6), by decide,rfl⟩
    · exact mem_image.2 ⟨(5,6), by decide,rfl⟩
  simpa only [size] using card_le_card sub

def differenceLabel : Fin 11 → ℤ := ![9,7,5,4,0,1,2,3,6,8,10]

theorem difference_label_valid :
    Function.Injective differenceLabel ∧
      (pairs.image fun p => (differenceLabel p.1-differenceLabel p.2).natAbs).card = 3 := by
  decide

private theorem cut_bound_of_pairs {V : Type*} [Fintype V]
    (pairs : Finset (V × V)) (pairSize : pairs.card = 30)
    (vertexCount : (univ : Finset V).card = 11)
    (f : V → ℤ) (inj : Function.Injective f)
    (optimal : (pairs.image fun p => f p.1+f p.2).card = 3)
    (paint : V → Bool) (sameSideEdge : ∃ p ∈ pairs, paint p.1 = paint p.2) :
    3 < ((pairs.filter fun p => paint p.1 ≠ paint p.2).image fun p => f p.1+f p.2).card +
      ((pairs.filter fun p => paint p.1 = paint p.2).image fun p => (f p.1-f p.2).natAbs).card := by
  classical
  let total := pairs.image fun p => f p.1+f p.2
  let cross := (pairs.filter fun p => paint p.1 ≠ paint p.2).image fun p => f p.1+f p.2
  let mono := (pairs.filter fun p => paint p.1 = paint p.2).image fun p => (f p.1-f p.2).natAbs
  change 3 < cross.card + mono.card
  by_cases covered : total ⊆ cross
  · have crossSize : 3 ≤ cross.card := by
      have bound := card_le_card covered
      change total.card = 3 at optimal
      omega
    obtain ⟨p, hp, same⟩ := sameSideEdge
    have positive : 0 < mono.card := card_pos.2
      ⟨(f p.1-f p.2).natAbs, mem_image.2 ⟨p,mem_filter.2 ⟨hp,same⟩,rfl⟩⟩
    omega
  · obtain ⟨s, hs, absent⟩ := not_subset.1 covered
    let fiber (s : ℤ) := pairs.filter fun p => f p.1+f p.2=s
    have allSize : (∑ t ∈ total, (fiber t).card) = 30 := by
      have whole := sum_fiberwise_of_maps_to (s := pairs) (t := total)
        (g := fun p => f p.1+f p.2) (fun p hp => mem_image_of_mem _ hp) (fun _ => (1 : ℕ))
      simpa only [fiber, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, pairSize] using whole
    have limit (t : ℤ) : (fiber t).card ≤ 11 := by
      have bound : (fiber t).card ≤ (univ : Finset V).card := by
        apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
        intro p hp q hq first
        have eqp := (mem_filter.mp hp).2
        have eqq := (mem_filter.mp hq).2
        exact Prod.ext first (inj (by rw [first] at eqp; omega))
      exact bound.trans_eq vertexCount
    have others : (∑ t ∈ total.erase s, (fiber t).card) ≤ 22 := by
      calc
        _ ≤ ∑ _t ∈ total.erase s, (11 : ℕ) := sum_le_sum (fun t _ => limit t)
        _ = 22 := by simp [card_erase_of_mem hs, show total.card=3 from optimal]
    have decomposition := sum_erase_add total (fun t => (fiber t).card) hs
    have lower : 8 ≤ (fiber s).card := by omega
    have pairBound : (fiber s).card ≤ (mono.product (univ : Finset Bool)).card := by
      let encode (p : V × V) : ℕ × Bool :=
        ((f p.1-f p.2).natAbs, decide (f p.1 ≤ f p.2))
      apply card_le_card_of_injOn encode
      · intro p hp
        have eq := (mem_filter.mp hp).2
        have joint := (mem_filter.mp hp).1
        have same : paint p.1 = paint p.2 := by
          by_contra different
          exact absent (mem_image.2 ⟨p,mem_filter.2 ⟨joint,different⟩,eq⟩)
        exact mem_product.2 ⟨mem_image.2 ⟨p,mem_filter.2 ⟨joint,same⟩,rfl⟩,mem_univ _⟩
      · intro p hp q hq same
        have sumP := (mem_filter.mp hp).2
        have sumQ := (mem_filter.mp hq).2
        have absEq := (Prod.ext_iff.1 same).1
        have cmpEq := (Prod.ext_iff.1 same).2
        change decide (f p.1 ≤ f p.2) = decide (f q.1 ≤ f q.2) at cmpEq
        have sameSign : (f p.1 ≤ f p.2) ↔ (f q.1 ≤ f q.2) := by
          simpa only [decide_eq_decide] using cmpEq
        have diff : f p.1-f p.2 = f q.1-f q.2 := by
          change (f p.1-f p.2).natAbs = (f q.1-f q.2).natAbs at absEq
          by_cases h : f p.1 ≤ f p.2
          · have pNonpos : f p.1 - f p.2 ≤ 0 := sub_nonpos.mpr h
            have qNonpos : f q.1 - f q.2 ≤ 0 := sub_nonpos.mpr (sameSign.mp h)
            exact (Int.natAbs_inj_of_nonpos_of_nonpos pNonpos qNonpos).mp absEq
          · have pNonneg : 0 ≤ f p.1 - f p.2 := sub_nonneg.mpr (le_of_not_ge h)
            have qNonneg : 0 ≤ f q.1 - f q.2 := sub_nonneg.mpr (le_of_not_ge (mt sameSign.mpr h))
            exact (Int.natAbs_inj_of_nonneg_of_nonneg pNonneg qNonneg).mp absEq
        exact Prod.ext (inj (by omega)) (inj (by omega))
    have cardProduct : (mono.product (univ : Finset Bool)).card = mono.card*2 := by simp
    omega

theorem every_sum_minimizer_exceeds_three (f : Fin 11 → ℤ) (inj : Function.Injective f)
    (optimal : (pairs.image fun p => f p.1+f p.2).card = 3) (paint : Fin 11 → Bool) :
    3 < ((pairs.filter fun p => paint p.1 ≠ paint p.2).image fun p => f p.1+f p.2).card +
      ((pairs.filter fun p => paint p.1 = paint p.2).image fun p => (f p.1-f p.2).natAbs).card := by
  apply cut_bound_of_pairs pairs (by decide) (by decide) f inj optimal paint
  obtain ⟨d, hd⟩ := triangle_obstruction paint
  obtain ⟨p, hp, _⟩ := mem_image.1 hd
  exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩

end HaslegraveCutObstruction

#print axioms HaslegraveCutObstruction.every_cut_exceeds_three
#print axioms HaslegraveCutObstruction.any_label_three_sums

#print axioms HaslegraveCutObstruction.difference_label_valid

#print axioms HaslegraveCutObstruction.every_sum_minimizer_exceeds_three
