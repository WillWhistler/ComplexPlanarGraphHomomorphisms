module

public import SymPlGH.Paper.Census.IsomorphicValues
public import SymPlGH.Paper.OrderEight.PlanarStrandsPlane

/-!
# Multigraphs with at most thirteen edges that are not plane, connected or not

Section 50.4. The same holds for multigraphs that are not connected, since values multiply and
cuts split over the components. For a set of vertices closed under the edges (`EdgeClosed`), the
multigraph is the disjoint union of its parts on the set and on the complement (`closedPart`):

* `partitionFunction_split`: the value of `C₈` (of any matrix) is the product of the values of the
  two parts.
* `harmonic_closedPart`, `harmonic_extendZero`, `inRadical_closedPart`: a harmonic vector, or a vector
  of the radical, restricts to one of each part; a harmonic vector of a part, extended by zero, is
  harmonic.
* `cutCount_split`: a common cut is the sum of the common cuts of the restrictions to the two parts.
* `parities_atMostThirteen`: every multigraph with at most thirteen edges has an even `t₄` for all
  harmonic vectors and a `t₃` divisible by four on its radical.
* `values_atMostThirteen`: every multigraph with at most thirteen edges that is not plane has a
  value of `C₈` in `Ω`, an even `t₄` for all harmonic vectors and a `t₃` divisible by four on its
  radical.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example

section Split

variable {V E : Type} (G : MultiGraph V E)
  (p : V → Prop)

/-- A set of vertices closed under the edges: the two ends of every edge occurrence lie both in
the set or both outside it. -/
def EdgeClosed : Prop := ∀ e, p (G.src e) ↔ p (G.dst e)

variable {G p}

theorem EdgeClosed.compl (hp : EdgeClosed G p) : EdgeClosed G (fun v => ¬ p v) :=
  fun e => not_congr (hp e)

variable (G p)

/-- The part of `G` on a set of vertices closed under the edges: its vertices, and the edge
occurrences with their ends there. -/
def closedPart (hp : EdgeClosed G p) : MultiGraph {v // p v} {e // p (G.src e)} where
  src e := ⟨G.src e.1, e.2⟩
  dst e := ⟨G.dst e.1, (hp e.1).1 e.2⟩

variable [DecidablePred p]

/-- A vector of a part extended by zero. -/
def extendZero (r : {v // p v} → ZMod 2) : V → ZMod 2 := fun v => if h : p v then r ⟨v, h⟩ else 0

variable {G p} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Values multiply**: the value of a matrix on `G` is the product of its values on the parts
on a set closed under the edges and on its complement. -/
theorem partitionFunction_split (hp : EdgeClosed G p) {C R : Type} [Fintype C] [CommRing R]
    (M : Matrix C C R) :
    partitionFunction G M =
      partitionFunction (closedPart G p hp) M * partitionFunction (closedPart G (fun v => ¬ p v) hp.compl) M := by
  unfold partitionFunction
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => C)) _ _ (fun σ => ?_)
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => p (G.src e))]
  rfl

omit [Fintype V] in
theorem laplacian_closedPart (hp : EdgeClosed G p) (y : V → ZMod 2) (v : {v // p v}) :
    laplacian (closedPart G p hp) (fun w => y w.1) v = laplacian G y v.1 := by
  unfold laplacian
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => p (G.src e))]
  have h0 : ∑ e : {e // ¬ p (G.src e)}, ends G e.1 v.1 * (y (G.src e.1) + y (G.dst e.1)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have h1 : G.src e.1 ≠ v.1 := fun h => e.2 (h ▸ v.2)
    have h2 : G.dst e.1 ≠ v.1 := fun h => e.2 ((hp e.1).2 (h ▸ v.2))
    simp [ends, h1, h2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ends, closedPart, Subtype.ext_iff]

omit [Fintype V] in
theorem harmonic_closedPart (hp : EdgeClosed G p) {y : V → ZMod 2} (hy : IsHarmonic G y) :
    IsHarmonic (closedPart G p hp) (fun w => y w.1) := by
  funext v
  rw [laplacian_closedPart hp, hy]
  rfl

omit [Fintype V] in
theorem harmonic_extendZero (hp : EdgeClosed G p) {r : {v // p v} → ZMod 2}
    (hr : IsHarmonic (closedPart G p hp) r) : IsHarmonic G (extendZero p r) := by
  funext v
  by_cases hv : p v
  · have hrr : (fun w : {v // p v} => extendZero p r w.1) = r := by
      funext w
      simp [extendZero, w.2]
    have := laplacian_closedPart hp (extendZero p r) ⟨v, hv⟩
    rw [hrr, hr] at this
    exact this.symm
  · unfold laplacian
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hs : p (G.src e)
    · have h1 : G.src e ≠ v := fun h => hv (h ▸ hs)
      have h2 : G.dst e ≠ v := fun h => hv (h ▸ (hp e).1 hs)
      simp [ends, h1, h2]
    · have hd : ¬ p (G.dst e) := fun h => hs ((hp e).2 h)
      simp [extendZero, hs, hd]

omit [Fintype V] [DecidableEq V] in
variable (G p) in
theorem cutCount_split (hp : EdgeClosed G p) {k : ℕ} (w : Fin k → V → ZMod 2) :
    cutCount G w = cutCount (closedPart G p hp) (fun j v => w j v.1) +
      cutCount (closedPart G (fun v => ¬ p v) hp.compl) (fun j v => w j v.1) := by
  unfold cutCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Fintype.sum_subtype_add_sum_subtype (fun e => p (G.src e))]
  rfl

omit [Fintype V] in
theorem inRadical_closedPart (hp : EdgeClosed G p) {y : V → ZMod 2} (hy : InRadical G y) :
    InRadical (closedPart G p hp) (fun w => y w.1) := by
  refine ⟨harmonic_closedPart hp hy.1, fun r hr => ?_⟩
  have h := hy.2 (extendZero p r) (harmonic_extendZero hp hr)
  have hcut : cutCount G ![extendZero p r, y] = cutCount (closedPart G p hp) ![r, fun w => y w.1] := by
    rw [cutCount_split G p hp]
    have e1 : (fun (j : Fin 2) (v : {v // p v}) => ![extendZero p r, y] j v.1) = ![r, fun w => y w.1] := by
      funext j v
      fin_cases j <;> simp [extendZero, v.2]
    have e2 : cutCount (closedPart G (fun v => ¬ p v) hp.compl)
        (fun j v => ![extendZero p r, y] j v.1) = 0 := by
      unfold cutCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ he
      have hs : ¬ p (G.src e.1) := e.2
      have hd : ¬ p (G.dst e.1) := fun h => hs ((hp e.1).2 h)
      apply he 0
      simp [closedPart, extendZero, hs, hd]
    rw [e1, e2, add_zero]
  unfold cutPairing at h ⊢
  rw [← hcut]
  exact h

end Split

section Parities

variable {V W : Type}

theorem comp_vec_four (x y₁ y₂ y₃ : V → ZMod 2) (q : W → V) :
    (fun (j : Fin 4) (v : W) => ![x, y₁, y₂, y₃] j (q v)) =
      ![fun v => x (q v), fun v => y₁ (q v), fun v => y₂ (q v), fun v => y₃ (q v)] := by
  funext j v
  fin_cases j <;> rfl

theorem comp_vec_three (y₁ y₂ y₃ : V → ZMod 2) (q : W → V) :
    (fun (j : Fin 3) (v : W) => ![y₁, y₂, y₃] j (q v)) =
      ![fun v => y₁ (q v), fun v => y₂ (q v), fun v => y₃ (q v)] := by
  funext j v
  fin_cases j <;> rfl

/-- The two parities on a multigraph without edges. -/
theorem parities_of_isEmpty {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [IsEmpty E]
    (G : MultiGraph V E) : FourCutsEvenAt G ∧ ThreeCutsDivisibleAt G := by
  have h0 : ∀ {k : ℕ} (w : Fin k → V → ZMod 2), cutCount G w = 0 := fun w => by
    unfold cutCount
    rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  exact ⟨fun x y₁ y₂ y₃ _ _ _ _ => by rw [h0]; exact ⟨0, rfl⟩,
    fun y₁ y₂ y₃ _ _ _ => by rw [h0]; exact dvd_zero 4⟩

/-- The two parities on `G` from the two parities on its parts on a set closed under the edges and on
its complement. -/
theorem parities_of_parts {E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : MultiGraph V E}
    {p : V → Prop} [DecidablePred p] (hp : EdgeClosed G p)
    (h₁ : FourCutsEvenAt (closedPart G p hp) ∧ ThreeCutsDivisibleAt (closedPart G p hp))
    (h₂ : FourCutsEvenAt (closedPart G (fun v => ¬ p v) hp.compl) ∧
      ThreeCutsDivisibleAt (closedPart G (fun v => ¬ p v) hp.compl)) :
    FourCutsEvenAt G ∧ ThreeCutsDivisibleAt G := by
  refine ⟨fun x y₁ y₂ y₃ hx hy₁ hy₂ hy₃ => ?_, fun y₁ y₂ y₃ hy₁ hy₂ hy₃ => ?_⟩
  · rw [cutCount_split G p hp, comp_vec_four, comp_vec_four]
    exact (h₁.1 _ _ _ _ (harmonic_closedPart hp hx) (harmonic_closedPart hp hy₁)
      (harmonic_closedPart hp hy₂) (harmonic_closedPart hp hy₃)).add
      (h₂.1 _ _ _ _ (harmonic_closedPart hp.compl hx) (harmonic_closedPart hp.compl hy₁)
        (harmonic_closedPart hp.compl hy₂) (harmonic_closedPart hp.compl hy₃))
  · rw [cutCount_split G p hp, comp_vec_three, comp_vec_three]
    exact dvd_add (h₁.2 _ _ _ (inRadical_closedPart hp hy₁) (inRadical_closedPart hp hy₂)
      (inRadical_closedPart hp hy₃))
      (h₂.2 _ _ _ (inRadical_closedPart hp.compl hy₁) (inRadical_closedPart hp.compl hy₂)
        (inRadical_closedPart hp.compl hy₃))

end Parities

/-- **The two parities on every multigraph with at most thirteen edges** (Section 50.4): an even
`t₄` for all harmonic vectors and a `t₃` divisible by four on the radical. A plane component has
them by the parities of plane multigraphs, a component that is not plane by the census, and cuts
split over the components. -/
theorem parities_atMostThirteen (n : ℕ) : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E), Fintype.card V = n → Fintype.card E ≤ 13 →
      FourCutsEvenAt G ∧ ThreeCutsDivisibleAt G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ G hn hE
  classical
  by_cases hE0 : IsEmpty E
  · exact parities_of_isEmpty G
  by_cases hc : MultiGraph.Connected G
  · by_cases hpl : G.IsPlane
    · exact ⟨fun x y₁ y₂ y₃ => fourCutsEven G hpl x y₁ y₂ y₃,
        fun y₁ y₂ y₃ => threeCutsDivisible G hpl y₁ y₂ y₃⟩
    · exact (connected_atMostThirteen G hc hpl hE).2.2
  have hV : Nonempty V := ⟨G.src (not_isEmpty_iff.mp hE0).some⟩
  have hnc : ¬ G.Preconnected := fun h => hc ⟨hV, h⟩
  unfold MultiGraph.Preconnected at hnc
  push Not at hnc
  obtain ⟨u, w, huw⟩ := hnc
  let p : V → Prop := fun x => Relation.ReflTransGen G.EdgeStep u x
  have hp : EdgeClosed G p := fun e =>
    ⟨fun h => h.tail ⟨e, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨e, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hu : p u := Relation.ReflTransGen.refl
  have c₁ : Fintype.card {v // p v} < n := hn ▸ Fintype.card_subtype_lt (p := p) huw
  have c₂ : Fintype.card {v // ¬ p v} < n := hn ▸ Fintype.card_subtype_lt (p := fun v => ¬ p v) (not_not_intro hu)
  have e₁ : Fintype.card {e // p (G.src e)} ≤ 13 := (Fintype.card_subtype_le _).trans hE
  have e₂ : Fintype.card {e // ¬ p (G.src e)} ≤ 13 := (Fintype.card_subtype_le _).trans hE
  exact parities_of_parts hp (ih _ c₁ (closedPart G p hp) rfl e₁)
    (ih _ c₂ (closedPart G (fun v => ¬ p v) hp.compl) rfl e₂)

/-- **Multigraphs with at most thirteen edges that are not plane** (Section 50.4), connected or
not: each has a value of `C₈` in `Ω`, an even `t₄` for all harmonic vectors and a `t₃` divisible
by four on its radical. -/
theorem values_atMostThirteen {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (_hnp : ¬ G.IsPlane) (hE : Fintype.card E ≤ 13) :
    IsGaussValue (partitionFunction G orderEight) ∧ FourCutsEvenAt G ∧ ThreeCutsDivisibleAt G := by
  obtain ⟨h4, h3⟩ := parities_atMostThirteen _ G rfl hE
  exact ⟨valueOfParities G h4 h3, h4, h3⟩

end SymPlGH.Paper.Census
