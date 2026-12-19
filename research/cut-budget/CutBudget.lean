import Target

private def haslegraveSums {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ) : Set ℤ :=
  {s | ∃ u v, G.Adj u v ∧ f u + f v = s}

private def haslegraveDiffs {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ) : Set ℕ :=
  {d | ∃ u v, G.Adj u v ∧ (f u - f v).natAbs = d}

private theorem haslegraveSums_finite {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ) :
    (haslegraveSums G f).Finite := by
  apply (Set.finite_range fun p : Fin n × Fin n => f p.1 + f p.2).subset
  rintro s ⟨u, v, _, rfl⟩
  exact ⟨(u, v), rfl⟩

private theorem shiftSigned_injective {n : ℕ} (f : Fin n → ℤ) (hf : Function.Injective f)
    (color : Fin n → Bool) :
    ∃ B : ℤ, Function.Injective (fun x => if color x then f x + B else -(f x + B)) := by
  let B : ℤ := (Finset.univ.sup fun x : Fin n => (f x).natAbs : ℕ) + 1
  have hB (x : Fin n) : 0 < f x + B := by
    have hsup : (f x).natAbs ≤ (Finset.univ : Finset (Fin n)).sup (fun y => (f y).natAbs) :=
      Finset.le_sup (f := fun y : Fin n => (f y).natAbs) (Finset.mem_univ x)
    have hcast : ((f x).natAbs : ℤ) ≤ (Finset.univ.sup fun y : Fin n => (f y).natAbs : ℕ) := by
      exact_mod_cast hsup
    dsimp [B]
    omega
  refine ⟨B, ?_⟩
  intro x y h
  have hx := hB x
  have hy := hB y
  apply hf
  cases hxcol : color x <;> cases hycol : color y <;> simp [hxcol, hycol] at h <;> omega

private theorem signedDiff_cross {n : ℕ} (f : Fin n → ℤ) (B : ℤ) (color : Fin n → Bool)
    (u v : Fin n) (hcol : color u ≠ color v) :
    ((if color u then f u + B else -(f u + B)) -
      (if color v then f v + B else -(f v + B))).natAbs =
        (f u + f v + 2 * B).natAbs := by
  cases hu : color u <;> cases hv : color v
  · exact (hcol (hu.trans hv.symm)).elim
  · have h : -(f u + B) - (f v + B) = -(f u + f v + 2 * B) := by ring
    simp only [Bool.false_eq_true, ite_false, ite_true, h, Int.natAbs_neg]
  · have h : f u + B - -(f v + B) = f u + f v + 2 * B := by ring
    simp only [Bool.false_eq_true, ite_false, ite_true, h]
  · exact (hcol (hu.trans hv.symm)).elim

theorem haslegrave_bound_of_unique_monochromatic_sums {n : ℕ}
    (G : SimpleGraph (Fin n)) (f : Fin n → ℤ) (hf : Function.Injective f) (color : Fin n → Bool)
    (hunique : ∀ x y u v, G.Adj x y → color x = color y → G.Adj u v →
      f x + f y = f u + f v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      (haslegraveDiffs G g).ncard ≤ (haslegraveSums G f).ncard := by
  classical
  obtain ⟨B, hinj⟩ := shiftSigned_injective f hf color
  let g : Fin n → ℤ := fun x => if color x then f x + B else -(f x + B)
  let mono (s : ℤ) := ∃ p : Fin n × Fin n,
    G.Adj p.1 p.2 ∧ color p.1 = color p.2 ∧ f p.1 + f p.2 = s
  let transfer (s : ℤ) : ℕ := if h : mono s then
    (g (Classical.choose h).1 - g (Classical.choose h).2).natAbs else (s + 2 * B).natAbs
  have hsub : haslegraveDiffs G g ⊆ transfer '' haslegraveSums G f := by
    intro d hd
    obtain ⟨u, v, huv, he⟩ := hd
    refine ⟨f u + f v, ⟨u, v, huv, rfl⟩, ?_⟩
    rw [← he]
    by_cases hmono : mono (f u + f v)
    · have hchoose := Classical.choose_spec hmono
      obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := hunique _ _ u v hchoose.1 hchoose.2.1 huv hchoose.2.2
      · dsimp [transfer]
        rw [dite_eq_left hmono, hx, hy]
      · dsimp [transfer]
        rw [dite_eq_left hmono, hx, hy, show g v - g u = -(g u - g v) by ring, Int.natAbs_neg]
    · have hcol : color u ≠ color v := fun h => hmono ⟨(u, v), huv, h, rfl⟩
      dsimp [transfer]
      rw [dite_eq_right hmono]
      exact (signedDiff_cross f B color u v hcol).symm
  have hfinite := haslegraveSums_finite G f
  exact ⟨g, hinj, (Set.ncard_le_ncard hsub (hfinite.image _)).trans (Set.ncard_image_le hfinite)⟩

theorem haslegrave_bipartite_bound {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ)
    (hf : Function.Injective f) (color : Fin n → Bool)
    (hcolor : ∀ u v, G.Adj u v → color u ≠ color v) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      (haslegraveDiffs G g).ncard ≤ (haslegraveSums G f).ncard :=
  haslegrave_bound_of_unique_monochromatic_sums G f hf color
    (fun x y _ _ hxy hsame _ _ => (hcolor x y hxy hsame).elim)

def haslegraveCrossSums {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ)
    (color : Fin n → Bool) : Set ℤ :=
  {s | ∃ u v, G.Adj u v ∧ color u ≠ color v ∧ f u + f v = s}

def haslegraveSameSideDiffs {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ)
    (color : Fin n → Bool) : Set ℕ :=
  {d | ∃ u v, G.Adj u v ∧ color u = color v ∧ (f u - f v).natAbs = d}

private theorem signedDiff_same_side {n : ℕ} (f : Fin n → ℤ) (B : ℤ)
    (color : Fin n → Bool) (u v : Fin n) (same : color u = color v) :
    ((if color u then f u + B else -(f u + B)) -
      (if color v then f v + B else -(f v + B))).natAbs = (f u - f v).natAbs := by
  rw [same]
  cases color v with
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [show -(f u+B) - -(f v+B) = -(f u-f v) by ring, Int.natAbs_neg]
  | true =>
      simp only [ite_true]
      rw [show (f u+B)-(f v+B)=f u-f v by ring]

theorem haslegrave_cut_budget {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ)
    (hf : Function.Injective f) (color : Fin n → Bool) :
    ∃ g : Fin n → ℤ, Function.Injective g ∧
      (haslegraveDiffs G g).ncard ≤
        (haslegraveCrossSums G f color).ncard + (haslegraveSameSideDiffs G f color).ncard := by
  obtain ⟨B, hinj⟩ := shiftSigned_injective f hf color
  let g : Fin n → ℤ := fun x => if color x then f x + B else -(f x + B)
  let cross := haslegraveCrossSums G f color
  let mono := haslegraveSameSideDiffs G f color
  let shift : ℤ → ℕ := fun s => (s+2*B).natAbs
  have crossFinite : cross.Finite := (haslegraveSums_finite G f).subset (by
    rintro s ⟨u, v, adj, _, value⟩
    exact ⟨u, v, adj, value⟩)
  have monoFinite : mono.Finite := by
    apply (Set.finite_range fun p : Fin n × Fin n => (f p.1-f p.2).natAbs).subset
    rintro s ⟨u, v, _, _, rfl⟩
    exact ⟨(u,v), rfl⟩
  have included : haslegraveDiffs G g ⊆ (shift '' cross) ∪ mono := by
    rintro d ⟨u, v, adj, rfl⟩
    by_cases same : color u = color v
    · exact Or.inr ⟨u, v, adj, same, (signedDiff_same_side f B color u v same).symm⟩
    · exact Or.inl ⟨f u+f v, ⟨u, v, adj, same, rfl⟩, (signedDiff_cross f B color u v same).symm⟩
  refine ⟨g, hinj, ?_⟩
  calc
    _ ≤ ((shift '' cross) ∪ mono).ncard :=
      Set.ncard_le_ncard included ((crossFinite.image _).union monoFinite)
    _ ≤ (shift '' cross).ncard + mono.ncard := Set.ncard_union_le _ _
    _ ≤ cross.ncard + mono.ncard := Nat.add_le_add_right (Set.ncard_image_le crossFinite) _

#print axioms haslegrave_cut_budget

namespace HaslegraveCutExample

open Finset

private def edges : Finset (Fin 11 × Fin 11) :=
  { (0, 1), (0, 2), (1, 2), (3, 4), (5, 6), (7, 8), (9, 10) }

def graph : SimpleGraph (Fin 11) where
  Adj x y := (x,y) ∈ edges ∨ (y,x) ∈ edges
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by intro x; fin_cases x <;> decide⟩

instance : DecidableRel graph.Adj := by
  intro x y
  unfold graph
  infer_instance

def label : Fin 11 → ℤ :=
  ![0, 2, 5, -10, 12, -20, 25, -30, 37, 50, 52]

def color : Fin 11 → Bool :=
  ![true, true, false, true, false, true, false, true, false, true, true]

private def pairs : Finset (Fin 11 × Fin 11) :=
  ((univ : Finset (Fin 11)).product univ).filter (fun p => graph.Adj p.1 p.2)

private def sums : Finset ℤ :=
  pairs.image fun p => label p.1 + label p.2

private def crossSums : Finset ℤ :=
  (pairs.filter fun p => color p.1 ≠ color p.2).image fun p => label p.1 + label p.2

private def monoDiffs : Finset ℕ :=
  (pairs.filter fun p => color p.1 = color p.2).image fun p => (label p.1 - label p.2).natAbs

private theorem label_injective : Function.Injective label := by decide

theorem counts :
    sums.card = 4 ∧ crossSums.card = 3 ∧ monoDiffs.card = 1 := by decide

theorem budget_applies :
    ∃ g : Fin 11 → ℤ, Function.Injective g ∧
      (haslegraveDiffs graph g).ncard ≤ (haslegraveSums graph label).ncard := by
  have pair : ∀ a b : Fin 11, (a,b) ∈ pairs ↔ graph.Adj a b := by
    intro a b
    simp [pairs]
  have hsum : haslegraveSums graph label = (sums : Set ℤ) := by
    ext s
    simp only [haslegraveSums, Set.mem_ofPred, sums, Finset.mem_coe, mem_image, Prod.exists, pair]
  have hcross : haslegraveCrossSums graph label color = (crossSums : Set ℤ) := by
    ext s
    simp only [haslegraveCrossSums, Set.mem_ofPred, crossSums, Finset.mem_coe, mem_image,
      Prod.exists, mem_filter, pair, and_assoc]
  have hmono : haslegraveSameSideDiffs graph label color = (monoDiffs : Set ℕ) := by
    ext d
    simp only [haslegraveSameSideDiffs, Set.mem_ofPred, monoDiffs, Finset.mem_coe, mem_image,
      Prod.exists, mem_filter, pair, and_assoc]
  obtain ⟨g, inj, bound⟩ := haslegrave_cut_budget graph label label_injective color
  refine ⟨g, inj, bound.trans ?_⟩
  rw [hsum, hcross, hmono, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset,
    counts.1, counts.2.1, counts.2.2]

/-- The repeated-sum subgraph contains all three triangle edges. -/
theorem no_coloring_cuts_all_repeated_sums (paint : Fin 11 → Bool)
    (unique : ∀ x y u v, graph.Adj x y → paint x = paint y → graph.Adj u v →
      label x + label y = label u + label v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) : False := by
  have h01 : paint 0 ≠ paint 1 := fun same => by
    have impossible := unique 0 1 3 4 (by decide) same (by decide) (by decide)
    exact (by decide : ¬ ((0 : Fin 11) = 3 ∧ (1 : Fin 11) = 4 ∨ (0 : Fin 11) = 4 ∧ (1 : Fin 11) = 3)) impossible
  have h02 : paint 0 ≠ paint 2 := fun same => by
    have impossible := unique 0 2 5 6 (by decide) same (by decide) (by decide)
    exact (by decide : ¬ ((0 : Fin 11) = 5 ∧ (2 : Fin 11) = 6 ∨ (0 : Fin 11) = 6 ∧ (2 : Fin 11) = 5)) impossible
  have h12 : paint 1 ≠ paint 2 := fun same => by
    have impossible := unique 1 2 7 8 (by decide) same (by decide) (by decide)
    exact (by decide : ¬ ((1 : Fin 11) = 7 ∧ (2 : Fin 11) = 8 ∨ (1 : Fin 11) = 8 ∧ (2 : Fin 11) = 7)) impossible
  cases h0 : paint 0 <;> cases h1 : paint 1 <;> cases h2 : paint 2 <;> simp_all

end HaslegraveCutExample

#print axioms HaslegraveCutExample.budget_applies
#print axioms HaslegraveCutExample.no_coloring_cuts_all_repeated_sums
