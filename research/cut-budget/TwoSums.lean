import Target
import CutBudget
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace HaslegraveTwoSums

/-- The graph with two allowed sums has no cycle. On a cycle, start at a maximum
label and take the edge with the smaller sum. The following vertex is larger. -/
theorem acyclic_of_two_sums {V : Type*} (G : SimpleGraph V) (label : V → ℤ)
    (hinj : Function.Injective label) {lo hi : ℤ} (hlt : lo < hi)
    (hallowed : ∀ u v, G.Adj u v →
      label u + label v = lo ∨ label u + label v = hi) : G.IsAcyclic := by
  classical
  intro v cycle hcycle
  let support := cycle.support.toFinset
  have hv : v ∈ support := by simp [support]
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image support label ⟨v, hv⟩
  have hxCycle : x ∈ cycle.support := List.mem_toFinset.mp hx
  let p := cycle.rotate x hxCycle
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_rotate hxCycle).mpr hcycle
  have hmax (y : V) (hy : y ∈ p.support) : label y ≤ label x := by
    apply hxmax
    exact List.mem_toFinset.mpr ((cycle.mem_support_rotate_iff x hxCycle).mp hy)
  have impossible (q : G.Walk x x) (hq : q.IsCycle)
      (hmaxq : ∀ y ∈ q.support, label y ≤ label x)
      (hlo : label x + label q.snd = lo) : False := by
    have hlength := hq.three_le_length
    have hadj : G.Adj q.snd (q.getVert 2) := q.adj_getVert_succ (i := 1) (by omega)
    have hne : q.getVert 2 ≠ x := by
      intro heq
      have he := (hq.getVert_endpoint_iff (by omega : 2 ≤ q.length)).mp heq
      omega
    have hnext : label q.snd + label (q.getVert 2) = hi := by
      rcases hallowed _ _ hadj with he | he
      · exact False.elim (hne (hinj (by omega)))
      · exact he
    have hle := hmaxq _ (q.getVert_mem_support 2)
    omega
  have hfirst := hallowed _ _ (p.adj_snd hp.not_nil)
  rcases hfirst with hlo | hhi
  · exact impossible p hp hmax hlo
  · let q := p.reverse
    have hq : q.IsCycle := hp.reverse
    have hmaxq (y : V) (hy : y ∈ q.support) : label y ≤ label x := by
      exact hmax y (by simpa only [q, SimpleGraph.Walk.support_reverse, List.mem_reverse] using hy)
    rcases hallowed _ _ (q.adj_snd hq.not_nil) with hlo | hlast
    · exact impossible q hq hmaxq hlo
    · have hsnd : label q.snd = label p.snd := by omega
      apply hp.snd_ne_penultimate
      rw [← p.snd_reverse]
      exact (hinj hsnd).symm

theorem difference_bound_of_two_sums {n : ℕ} (G : SimpleGraph (Fin n)) (label : Fin n → ℤ)
    (hinj : Function.Injective label) {lo hi : ℤ} (hlt : lo < hi)
    (hallowed : ∀ u v, G.Adj u v → label u + label v = lo ∨ label u + label v = hi) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      Set.ncard {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ≤
        Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} := by
  have hforest := acyclic_of_two_sums G label hinj hlt hallowed
  let coloring := hforest.coloringTwo
  let boolColor (i : Fin n) := decide (coloring i = 0)
  have hcol (u v : Fin n) (h : G.Adj u v) : boolColor u ≠ boolColor v := by
    intro he
    have hne := coloring.valid h
    apply hne
    have hz : (coloring u = 0) ↔ coloring v = 0 := by simpa [boolColor] using he
    have hu := (coloring u).isLt
    have hv := (coloring v).isLt
    apply Fin.ext
    by_cases hzero : coloring u = 0
    · rw [hzero, hz.mp hzero]
    · have hzero' := fun h => hzero (hz.mpr h)
      have hu' : (coloring u).val ≠ 0 := fun h => hzero (Fin.ext h)
      have hv' : (coloring v).val ≠ 0 := fun h => hzero' (Fin.ext h)
      omega
  exact haslegrave_bipartite_bound G label hinj boolColor hcol


theorem edge_sums_contained_in_two {n : ℕ} (G : SimpleGraph (Fin n)) (label : Fin n → ℤ)
    (hcard : Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} ≤ 2) :
    ∃ lo hi : ℤ, lo < hi ∧ ∀ u v, G.Adj u v →
      label u + label v = lo ∨ label u + label v = hi := by
  classical
  let sums : Set ℤ := {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s}
  have hfinite : sums.Finite := (Set.finite_range (fun p : Fin n × Fin n =>
    label p.1 + label p.2)).subset (by
      rintro s ⟨u, v, _, rfl⟩
      exact ⟨(u,v), rfl⟩)
  have htwo : hfinite.toFinset.card ≤ 2 := (Set.ncard_eq_toFinset_card sums hfinite) ▸ hcard
  have hmem (u v : Fin n) (h : G.Adj u v) : label u + label v ∈ hfinite.toFinset :=
    hfinite.mem_toFinset.mpr ⟨u, v, h, rfl⟩
  by_cases hsmall : hfinite.toFinset.card ≤ 1
  · obtain ⟨lo, hlo⟩ := Finset.card_le_one_iff_subset_singleton.mp hsmall
    refine ⟨lo, lo+1, by omega, ?_⟩
    exact fun u v h => Or.inl (Finset.mem_singleton.mp (hlo (hmem u v h)))
  · obtain ⟨a, b, hab, hsets⟩ := Finset.card_eq_two.mp (by omega : hfinite.toFinset.card = 2)
    have hcases (u v : Fin n) (h : G.Adj u v) :
        label u + label v = a ∨ label u + label v = b := by
      have hm := hmem u v h
      simpa only [hsets, Finset.mem_insert, Finset.mem_singleton] using hm
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact ⟨a,b,hl,hcases⟩
    · exact ⟨b,a,hl,fun u v h => (hcases u v h).symm⟩

theorem difference_bound_of_at_most_two_sums {n : ℕ}
    (G : SimpleGraph (Fin n)) (label : Fin n → ℤ) (hinj : Function.Injective label)
    (hcard : Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} ≤ 2) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      Set.ncard {d : ℕ | ∃ u v, G.Adj u v ∧ (g u - g v).natAbs = d} ≤
        Set.ncard {s : ℤ | ∃ u v, G.Adj u v ∧ label u + label v = s} := by
  obtain ⟨lo, hi, hlt, hallowed⟩ := edge_sums_contained_in_two G label hcard
  exact difference_bound_of_two_sums G label hinj hlt hallowed

end HaslegraveTwoSums

#print axioms HaslegraveTwoSums.acyclic_of_two_sums
#print axioms HaslegraveTwoSums.difference_bound_of_two_sums
#print axioms HaslegraveTwoSums.difference_bound_of_at_most_two_sums
