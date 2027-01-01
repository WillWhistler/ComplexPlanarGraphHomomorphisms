module

public import SymPlGH.Paper.GadgetsClosingMatrices
public import SymPlGH.Paper.LegsEncodingSided

/-!
# Gluing a gadget to a conjugate copy of another: the bipartite kind

The constructions of `GadgetsGluing` (the seam join, conjugate edges, renaming of
terminals) are statements about graphs and drawings. Here they are evaluated for
a twinned Hadamard block on gadgets with a side at every vertex, all terminals on
the left, through the value on twin classes with sides (`sidedClassValue`).

* The seam join, with the closed vertices on the left and neutral, has the value
  on twin classes `t ^ b` times the sum over the indices of the closed vertices
  of the product of the values of the two pieces
  (`IsPeriod.sidedClassValue_seamGadget`); `t` is the number of colours of a left
  twin class.
* Conjugate edges conjugate the value on twin classes under any complex embedding
  (`IsPeriod.sidedClassValue_conjEdges`); renaming the terminals renames the
  indices (`sidedClassValue_reindexTerminals`).
* **The gluing lemma, bipartite kind** (7.7): `IsPeriod.sidedGluing`, and after
  all closings `IsPeriod.sidedGluing_closed`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators ComplexConjugate

/-- All terminals on the left. -/
abbrev leftWord (n : ℕ) : Fin n → Fin 2 := fun _ => 0

theorem append_leftWord (p q : ℕ) :
    Fin.append (fun _ : Fin p => (0 : Fin 2)) (fun _ : Fin q => (0 : Fin 2)) = fun _ => 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B}

/-! ### Moments and entries under conjugation -/

theorem star_of_pow_eq_one {ℓ : ℕ} (hℓ : 0 < ℓ) (ι : Qbar →+* ℂ) {z : Qbar} (hz : z ^ ℓ = 1) :
    star (ι z) = ι (z ^ (ℓ - 1)) := by
  rw [map_pow]
  exact SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ ℓ hℓ
    (by rw [← map_pow, hz, map_one])

/-- **A neutral left vertex has the moment `t` at every index.** -/
theorem IsPeriod.sideMoment_left_of_dvd {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (a : Fin T.order) {d : ℕ}
    (hd : ℓ ∣ d) : T.sideMoment 0 a d = T.rowSize := by
  obtain ⟨k, rfl⟩ := hd
  unfold sideMoment
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have h1 : ∀ x : Fin l, (if T.colourClass (.inl x) = a then
      (if shoreOf (Sum.inl x : Fin l ⊕ Fin r) = 0 then (1 : Qbar) else 0) *
        T.colourPhase (.inl x) ^ (ℓ * k) else 0) = if T.rowClass x = a then 1 else 0 := by
    intro x
    rw [pow_mul, T.colourPhase_pow hℓ, one_pow, shoreOf_inl' x]
    simp [colourClass]
  have h2 : ∀ y : Fin r, (if T.colourClass (.inr y) = a then
      (if shoreOf (Sum.inr y : Fin l ⊕ Fin r) = 0 then (1 : Qbar) else 0) *
        T.colourPhase (.inr y) ^ (ℓ * k) else 0) = 0 := by
    intro y
    rw [shoreOf_inr' y]
    simp
  simp only [h1, h2, Finset.sum_const_zero, add_zero, Finset.sum_boole]
  rw [← Fintype.card_subtype, T.rowClass_card]

/-- At the degree `(ℓ - 1) d` the moment of a side is the complex conjugate of the
moment at `d`. -/
theorem IsPeriod.sideMoment_pred_mul {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) (s : Fin 2)
    (a : Fin T.order) (d : ℕ) :
    ι (T.sideMoment s a ((ℓ - 1) * d)) = conj (ι (T.sideMoment s a d)) := by
  unfold sideMoment
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, map_mul]
  congr 1
  · split_ifs <;> simp
  · have hz : (T.colourPhase u ^ d) ^ ℓ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, T.colourPhase_pow hℓ, one_pow]
    change _ = star _
    rw [star_of_pow_eq_one hℓ.pos ι hz, ← pow_mul, mul_comm]

/-- The entries on the edges, raised to the power `ℓ - 1`, are their complex
conjugates (zero on an edge inside one side). -/
theorem IsPeriod.sideRead_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) (s s' : Fin 2)
    (a b : Fin T.order) :
    ι (T.sideRead s s' a b ^ (ℓ - 1)) = conj (ι (T.sideRead s s' a b)) := by
  have h1 : ℓ - 1 ≠ 0 := by have := hℓ.two_le; omega
  unfold sideRead
  split_ifs
  · exact (star_of_pow_eq_one hℓ.pos ι (hℓ.core_pow a b)).symm
  · exact (star_of_pow_eq_one hℓ.pos ι (hℓ.core_pow b a)).symm
  · simp [zero_pow h1]

/-! ### Conjugate edges and renaming -/

open scoped Classical in
/-- **Conjugate edges on twin classes, bipartite kind**: under any complex
embedding, the value on twin classes with sides of the gadget with every edge
replaced by `ℓ - 1` parallel edges is the complex conjugate of that of the
gadget. -/
theorem IsPeriod.sidedClassValue_conjEdges {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {k : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E)
    (sort : Fin k ⊕ V → Fin 2) (α : Fin k → Fin T.order) :
    ι (T.sidedClassValue (conjEdges G ℓ) sort α) = conj (ι (T.sidedClassValue G sort α)) := by
  unfold sidedClassValue
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [vertexDegree_conjEdges, hℓ.sideMoment_pred_mul]
  · rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [conjEdges_src, conjEdges_dst, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← map_pow, hℓ.sideRead_pow_pred]

variable (T) in
open scoped Classical in
/-- Renaming the terminals renames the indices of the value on twin classes. -/
theorem sidedClassValue_reindexTerminals {n n' : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (σ : Fin n ≃ Fin n') (G : MultiGraph (Fin n ⊕ V) E) (s : V → Fin 2)
    (α : Fin n' → Fin T.order) :
    T.sidedClassValue (reindexTerminals σ G) (Sum.elim (leftWord n') s) α =
      T.sidedClassValue G (Sum.elim (leftWord n) s) (α ∘ σ) := by
  unfold sidedClassValue
  refine Finset.sum_congr rfl fun β _ => ?_
  have h (u : Fin n ⊕ V) : Sum.elim α β (Sum.map σ id u) = Sum.elim (α ∘ σ) β u := by
    rcases u with k | v <;> rfl
  have hs (u : Fin n ⊕ V) :
      Sum.elim (leftWord n') s (Sum.map σ id u) = Sum.elim (leftWord n) s u := by
    rcases u with k | v <;> rfl
  simp only [vertexDegree_reindexTerminals_inr, reindexTerminals_src, reindexTerminals_dst, h, hs,
    Sum.elim_inr]

/-! ### The seam join -/

section Seam

variable {a b c : ℕ} {V W E F : Type}

theorem sides_seamLeftVertex (s₁ : V → Fin 2) (s₂ : W → Fin 2) (u : Fin (a + b) ⊕ V) :
    Sum.elim (leftWord (a + c)) (Sum.elim (leftWord b) (Sum.elim s₁ s₂)) (seamLeftVertex u) =
      Sum.elim (leftWord (a + b)) s₁ u := by
  rcases u with i | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [seamLeftVertex]
  · rfl

theorem sides_seamRightVertex (s₁ : V → Fin 2) (s₂ : W → Fin 2) (u : Fin (c + b) ⊕ W) :
    Sum.elim (leftWord (a + c)) (Sum.elim (leftWord b) (Sum.elim s₁ s₂)) (seamRightVertex u) =
      Sum.elim (leftWord (c + b)) s₂ u := by
  rcases u with i | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [seamRightVertex]
  · rfl

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open scoped Classical in
/-- **The seam join on twin classes, bipartite kind**: with all terminals and the
closed vertices on the left, if every closed vertex is neutral, the value on twin
classes is `t ^ b` times the sum over the indices of the closed vertices of the
product of the values of the two pieces. -/
theorem IsPeriod.sidedClassValue_seamGadget {ℓ : ℕ} (hℓ : T.IsPeriod ℓ)
    (G : MultiGraph (Fin (a + b) ⊕ V) E) (H : MultiGraph (Fin (c + b) ⊕ W) F)
    (s₁ : V → Fin 2) (s₂ : W → Fin 2)
    (neutral : ∀ j : Fin b,
      ℓ ∣ vertexDegree G (.inl (Fin.natAdd a j)) + vertexDegree H (.inl (Fin.natAdd c j)))
    (α : Fin (a + c) → Fin T.order) :
    T.sidedClassValue (seamGadget G H)
        (Sum.elim (leftWord (a + c)) (Sum.elim (leftWord b) (Sum.elim s₁ s₂))) α =
      (T.rowSize : Qbar) ^ b * ∑ γ : Fin b → Fin T.order,
        T.sidedClassValue G (Sum.elim (leftWord (a + b)) s₁)
            (Fin.append (fun i => α (Fin.castAdd c i)) γ) *
          T.sidedClassValue H (Sum.elim (leftWord (c + b)) s₂)
            (Fin.append (fun i => α (Fin.natAdd a i.rev)) γ) := by
  unfold sidedClassValue
  rw [sum_sumArrow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [sum_sumArrow, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₂ _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, seamGadget_src_inl, seamGadget_dst_inl,
    seamGadget_src_inr, seamGadget_dst_inr, TwinnedHadamard.elim_seamLeftVertex,
    TwinnedHadamard.elim_seamRightVertex, leftWord, append_leftWord,
    vertexDegree_seamGadget_shared, vertexDegree_seamGadget_innerLeft,
    vertexDegree_seamGadget_innerRight]
  rw [Finset.prod_congr rfl fun j _ => hℓ.sideMoment_left_of_dvd (γ j) (neutral j),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end Seam

/-! ### The gluing lemma -/

open scoped Classical in
/-- The value on twin classes of the glued gadget, bipartite kind. -/
theorem IsPeriod.sidedClassValue_glued {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {m j : ℕ}
    {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
    (G₁ : MultiGraph (Fin (m + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + j) ⊕ V₂) E₂)
    (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2)
    (neutral : ∀ i : Fin j, ℓ ∣ vertexDegree G₁ (.inl (Fin.natAdd m i)) +
      (ℓ - 1) * vertexDegree G₂ (.inl (Fin.natAdd m i)))
    (A C : Fin m → Fin T.order) :
    ι (T.sidedClassValue (TwinnedHadamard.glued G₁ G₂ ℓ)
        (Sum.elim (leftWord (m + m)) (Sum.elim (leftWord j) (Sum.elim s₁ s₂)))
        (Fin.append A (C ∘ Fin.rev))) =
      (T.rowSize : ℂ) ^ j *
        seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + j)) s₁) α))
          (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + j)) s₂) α)) m j rfl A C := by
  have neutral' : ∀ i : Fin j, ℓ ∣ vertexDegree G₁ (.inl (Fin.natAdd m i)) +
      vertexDegree (conjEdges G₂ ℓ) (.inl (Fin.natAdd m i)) := fun i => by
    rw [vertexDegree_conjEdges]; exact neutral i
  rw [TwinnedHadamard.glued, hℓ.sidedClassValue_seamGadget G₁ _ s₁ s₂ neutral', map_mul, map_pow,
    map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_mul, hℓ.sidedClassValue_conjEdges ι, TwinnedHadamard.append_comp_cast_refl,
    TwinnedHadamard.append_comp_cast_refl]
  have e1 : (fun i => Fin.append A (C ∘ Fin.rev) (Fin.castAdd m i)) = A :=
    funext fun i => by simp
  have e2 : (fun i => Fin.append A (C ∘ Fin.rev) (Fin.natAdd m i.rev)) = C :=
    funext fun i => by rw [Fin.append_right, Function.comp_apply, Fin.rev_rev]
  rw [e1, e2]

open scoped Classical in
/-- **The gluing lemma on twin classes, bipartite kind** (7.7). Let `Ψ₁`, `Ψ₂` be
plane gadgets of a twinned Hadamard block with `w = m + j` left terminals and
sides `s₁`, `s₂` at their inner vertices, and `ℓ` a period, such that for every
`i` the degree of the `i`th terminal of `Ψ₁` and the degree `(ℓ - 1) d` of the
corresponding terminal of `Ψ₂*` add up to a multiple of `ℓ`. After the `j`
innermost pairs are closed, the result is a plane gadget with sides whose
terminals are on the left: the first `m` terminals of `Ψ₁`, with their degrees,
followed by their partners in `Ψ₂*` in the reverse order, with the degrees
`(ℓ - 1) d`. Its value on twin classes, at the indices `A` of the first `m`
terminals and `C` of their partners, is `t ^ j` times the tensor `f ⊗ conj g` with
the `j` closed pairs of indices summed, under any complex embedding; `t` is the
number of colours of a left twin class. -/
theorem IsPeriod.sidedGluing {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {m j : ℕ}
    {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
    (G₁ : MultiGraph (Fin (m + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + j) ⊕ V₂) E₂)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2)
    (degrees : ∀ i : Fin (m + j),
      ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin (m + m) ⊕ V) E)
      (sort : V → Fin 2),
      Nonempty (TerminalDrawing G) ∧
      (∀ i : Fin m, vertexDegree G (.inl (Fin.castAdd m i)) =
        vertexDegree G₁ (.inl (Fin.castAdd j i))) ∧
      (∀ i : Fin m, vertexDegree G (.inl (Fin.natAdd m i.rev)) =
        (ℓ - 1) * vertexDegree G₂ (.inl (Fin.castAdd j i))) ∧
      ∀ A C : Fin m → Fin T.order,
        ι (T.sidedClassValue G (Sum.elim (leftWord (m + m)) sort) (Fin.append A (C ∘ Fin.rev))) =
          (T.rowSize : ℂ) ^ j *
            seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + j)) s₁) α))
              (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + j)) s₂) α))
              m j rfl A C := by
  refine ⟨_, _, inferInstance, inferInstance, TwinnedHadamard.glued G₁ G₂ ℓ,
    Sum.elim (leftWord j) (Sum.elim s₁ s₂),
    seamGadget_drawing _ _ hG₁ (conjEdges_drawing G₂ hG₂ ℓ), fun i => ?_, fun i => ?_,
    hℓ.sidedClassValue_glued ι G₁ G₂ s₁ s₂ (fun i => degrees _)⟩
  · exact vertexDegree_seamGadget_left _ _ i
  · rw [TwinnedHadamard.glued, vertexDegree_seamGadget_right, Fin.rev_rev,
      vertexDegree_conjEdges]

open scoped Classical in
/-- **The gluing lemma, all pairs closed, bipartite kind** (7.7, last clause):
after all `w` closings the result is a plane graph with sides, a gadget without
terminals, whose value on twin classes is `t ^ w ⟨g, f⟩` under any complex
embedding. -/
theorem IsPeriod.sidedGluing_closed {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {w : ℕ}
    {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
    (G₁ : MultiGraph (Fin w ⊕ V₁) E₁) (G₂ : MultiGraph (Fin w ⊕ V₂) E₂)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2)
    (degrees : ∀ i : Fin w,
      ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 0 ⊕ V) E)
      (sort : V → Fin 2), Nonempty (TerminalDrawing G) ∧
      ι (T.sidedClassValue G (Sum.elim (leftWord 0) sort) Fin.elim0) = (T.rowSize : ℂ) ^ w *
        ∑ x : Fin w → Fin T.order,
          ι (T.sidedClassValue G₁ (Sum.elim (leftWord w) s₁) x) *
            conj (ι (T.sidedClassValue G₂ (Sum.elim (leftWord w) s₂) x)) := by
  let σ : Fin w ≃ Fin (0 + w) := finCongr (Nat.zero_add w).symm
  have mono : StrictMono σ.symm := fun i j h => h
  obtain ⟨V, E, _, _, G, sort, hG, -, -, val⟩ := hℓ.sidedGluing ι (m := 0) (j := w)
    (reindexTerminals σ G₁) (reindexTerminals σ G₂)
    (reindexTerminals_drawing σ mono G₁ hG₁) (reindexTerminals_drawing σ mono G₂ hG₂) s₁ s₂
    (fun i => by
      rw [vertexDegree_reindexTerminals_inl, vertexDegree_reindexTerminals_inl]
      exact degrees _)
  refine ⟨V, E, inferInstance, inferInstance, G, sort, hG, ?_⟩
  have e0 : (Fin.elim0 : Fin 0 → Fin T.order) = Fin.append Fin.elim0 (Fin.elim0 ∘ Fin.rev) :=
    funext fun i => i.elim0
  have v0 := val Fin.elim0 Fin.elim0
  rw [← e0] at v0
  refine v0.trans ?_
  rw [seamDisk]
  refine congrArg ((T.rowSize : ℂ) ^ w * ·) ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [TwinnedHadamard.append_comp_cast_refl, sidedClassValue_reindexTerminals]
  have hc : Fin.append (Fin.elim0 : Fin 0 → Fin T.order) c ∘ σ = c := by
    funext i
    simp [σ, Fin.elim0_append]
  rw [hc]

end TwinnedHadamardBlock

end SymPlGH.Paper
