import Mathlib

namespace HaslegraveSumDegeneracy

noncomputable def neighborsIn {V : Type*} (G : SimpleGraph V) (vertices : Finset V)
    (u : V) : Finset V := by
  classical
  exact vertices.filter (G.Adj u)

@[simp] theorem mem_neighborsIn {V : Type*} (G : SimpleGraph V) (vertices : Finset V)
    (u v : V) : v ∈ neighborsIn G vertices u ↔ v ∈ vertices ∧ G.Adj u v := by
  classical
  exact Finset.mem_filter

/-- If distinct integer vertex labels give at most k allowed edge sums, each nonempty
induced subgraph has a vertex of degree below k, provided k is at least two. -/
theorem exists_degree_lt_allowed_sums {V : Type*}
    (G : SimpleGraph V) (label : V → ℤ) (hinj : Function.Injective label)
    {vertices : Finset V} (hvertices : vertices.Nonempty) {allowed : Finset ℤ}
    (hallowed_size : 2 ≤ allowed.card)
    (hallowed : ∀ u ∈ vertices, ∀ v ∈ vertices,
      G.Adj u v → label u + label v ∈ allowed) :
    ∃ u ∈ vertices, (neighborsIn G vertices u).card < allowed.card := by
  classical
  by_contra! hdegrees
  let sums (u : V) := (neighborsIn G vertices u).image (fun v => label u + label v)
  have hsurj (u : V) (hu : u ∈ vertices) : sums u = allowed := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      have hv' := (mem_neighborsIn G vertices u v).mp hv
      exact hallowed u hu v hv'.1 hv'.2
    · have hcard : (sums u).card = (neighborsIn G vertices u).card :=
        Finset.card_image_of_injective _ (fun _ _ he => hinj (add_left_cancel he))
      rw [hcard]
      exact hdegrees u hu
  obtain ⟨a, b, ha, hb, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < allowed.card)
  have hpairs : ∃ lo ∈ allowed, ∃ hi ∈ allowed, lo < hi := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  obtain ⟨lo, hlo, hi, hhi, hordered⟩ := hpairs
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image vertices label hvertices
  have hxlo : lo ∈ sums x := (hsurj x hx).symm ▸ hlo
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hxlo
  have hy' := ((mem_neighborsIn G vertices x y).mp hy).1
  have hyhi : hi ∈ sums y := (hsurj y hy').symm ▸ hhi
  obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp hyhi
  have hz' := ((mem_neighborsIn G vertices y z).mp hz).1
  exact (not_lt_of_ge (hxmax z hz')) (by omega)

end HaslegraveSumDegeneracy

#print axioms HaslegraveSumDegeneracy.exists_degree_lt_allowed_sums
