module

public import SymPlGH.Paper.GadgetsBundles

/-!
# The conjugate of a gadget

For a gadget `Ψ` let `Ψ*` be its mirror image (the drawing reflected in a
vertical line, so the terminals come in the reverse order) with every edge
replaced by a conjugate edge, `ℓ - 1` parallel edges (`conjGadget`). It is
again a plane gadget (`conjGadget_drawing`), and every degree is multiplied by
`ℓ - 1` (`vertexDegree_conjGadget`).

* For a **weighted Hadamard matrix** `𝒲 = (C; 𝒲_r, 𝒲'_r)` with period `ℓ`
  (`WeightedHadamard`) and a gadget `Ψ` of `𝒲` (`WeightedGadget`), `Ψ*` with
  every weight replaced by its complex conjugate is a gadget of `𝒲`, and its
  value is the complex conjugate of that of `Ψ` with the terminals in the
  reverse order (`WeightedGadget.conj`, `WeightedGadget.value_conj`).
* For a **twinned Hadamard matrix** `M` with a period `ℓ`, under any complex
  embedding, the value on twin classes of `Ψ*` is the complex conjugate of that
  of `Ψ` (`IsPeriod.classValue_conjGadget`), and the value of `Ψ*` is the
  complex conjugate of that of `Ψ` times `(c ^ (ℓ - 1) / c̄) ^ |E|`, one when
  `c = 1` (`IsPeriod.gadgetValue_conjGadget`).

(Sections 6 and 26.)
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators

/-! ### The conjugate gadget -/

section ConjGadget

variable {k : ℕ} {V E : Type}

/-- The mirror image of a vertex: terminals in the reverse order. -/
def mirrorVertex : Fin k ⊕ V → Fin k ⊕ V := Sum.map Fin.rev id

theorem mirrorVertex_mirrorVertex (u : Fin k ⊕ V) : mirrorVertex (mirrorVertex u) = u := by
  rcases u with _ | _ <;> simp [mirrorVertex]

theorem elim_mirrorVertex {C : Type} (α : Fin k → C) (β : V → C) (u : Fin k ⊕ V) :
    Sum.elim α β (mirrorVertex u) = Sum.elim (α ∘ Fin.rev) β u := by
  rcases u with _ | _ <;> rfl

/-- **The conjugate gadget** `Ψ*`: the mirror image of `Ψ` with every edge
replaced by `ℓ - 1` parallel edges. -/
def conjGadget (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ) :
    MultiGraph (Fin k ⊕ V) (Σ _ : E, Fin (ℓ - 1)) :=
  ofLibGraph ((SymPlGH.reflectedBoundaryGraph (toLibGraph G)).replicateOccurrences fun _ => ℓ - 1)

theorem conjGadget_src (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ) (p : Σ _ : E, Fin (ℓ - 1)) :
    (conjGadget G ℓ).src p = mirrorVertex (G.src p.1) := rfl

theorem conjGadget_dst (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ) (p : Σ _ : E, Fin (ℓ - 1)) :
    (conjGadget G ℓ).dst p = mirrorVertex (G.dst p.1) := rfl

/-- **The conjugate gadget is a plane gadget.** -/
theorem conjGadget_drawing (G : MultiGraph (Fin k ⊕ V) E) (hG : Nonempty (TerminalDrawing G))
    (ℓ : ℕ) [Finite V] [Finite E] : Nonempty (TerminalDrawing (conjGadget G ℓ)) := by
  obtain ⟨d⟩ := hG
  let D := d.toOrdered.reflectBoundary
  have nonnegative : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (i | v)
    · rw [D.boundaryAxis i]
    · exact (D.privateVertices v).le
  obtain ⟨out, same, inside⟩ :=
    D.drawing.exists_replicateDrawing_upperHalfPlane nonnegative D.privateCurves fun _ => ℓ - 1
  exact ⟨TerminalDrawing.ofOrdered
    ⟨out, fun i => by rw [same]; exact D.boundaryAxis i, by rw [same]; exact D.boundaryOrder,
      fun v => by rw [same]; exact D.privateVertices v, inside⟩⟩

open scoped Classical in
/-- **Every degree of `Ψ*` is `ℓ - 1` times the degree of the mirror vertex
of `Ψ`.** -/
theorem vertexDegree_conjGadget [Fintype E] (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ)
    (w : Fin k ⊕ V) : vertexDegree (conjGadget G ℓ) w =
    (ℓ - 1) * vertexDegree G (mirrorVertex w) := by
  have hm : ∀ u, mirrorVertex u = w ↔ u = mirrorVertex w := fun u => by
    constructor
    · rintro rfl; rw [mirrorVertex_mirrorVertex]
    · rintro rfl; rw [mirrorVertex_mirrorVertex]
  rw [vertexDegree_eq_sum, vertexDegree_eq_sum, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change ∑ _y : Fin (ℓ - 1), ((if mirrorVertex (G.src e) = w then 1 else 0) +
    (if mirrorVertex (G.dst e) = w then 1 else 0)) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1
  congr 1 <;> exact if_congr (hm _) rfl rfl

end ConjGadget

/-! ### Weighted Hadamard matrices -/

/-- **A weighted Hadamard matrix** `𝒲 = (C; 𝒲_r, 𝒲'_r)` of order `n` and
period `ℓ`: a complex Hadamard matrix `C` whose entries are `ℓ`th roots of
unity, with `ℓ` positive and even, and for each side `s` (`0` the rows, `1`
the columns) and each class `r` of degrees modulo `ℓ` a finite set of
*weights*, functions on the indices, containing `1` at degree `0` and closed
under complex conjugation, which sends the class `r` to `-r`. -/
structure WeightedHadamard (n ℓ : ℕ) where
  core : Matrix (Fin n) (Fin n) ℂ
  core_pow : ∀ a b, core a b ^ ℓ = 1
  core_orthogonal : ∀ a b, ∑ c, core a c * star (core b c) = if a = b then (n : ℂ) else 0
  period_pos : 0 < ℓ
  period_even : Even ℓ
  weights : Fin 2 → ZMod ℓ → Set (Fin n → ℂ)
  weights_finite : ∀ s r, (weights s r).Finite
  one_mem : ∀ s, (fun _ => (1 : ℂ)) ∈ weights s 0
  star_mem : ∀ s r w, w ∈ weights s r → (fun a => star (w a)) ∈ weights s (-r)

namespace WeightedHadamard

variable {n ℓ : ℕ} (W : WeightedHadamard n ℓ)

/-- The entry on an edge between ends of sides `s`, `s'` with indices `a`,
`b`: `C` read with the row index at the end of side `0`. -/
def read (s s' : Fin 2) (a b : Fin n) : ℂ := if s = 1 ∧ s' = 0 then W.core b a else W.core a b

theorem read_pow (s s' : Fin 2) (a b : Fin n) : W.read s s' a b ^ ℓ = 1 := by
  unfold read
  split_ifs <;> exact W.core_pow _ _

theorem read_pow_pred (s s' : Fin 2) (a b : Fin n) :
    W.read s s' a b ^ (ℓ - 1) = star (W.read s s' a b) :=
  (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ ℓ W.period_pos
    (W.read_pow s s' a b)).symm

end WeightedHadamard

/-- **A gadget of a weighted Hadamard matrix** with `k` terminals: a plane
gadget with a side at every vertex and, at every inner vertex, a weight of
its side at its degree modulo `ℓ`; a terminal carries no weight. For a
two-sided matrix the edges join vertices of opposite sides; for a one-sided
one `C` is symmetric and the sides are immaterial. -/
structure WeightedGadget {n ℓ : ℕ} (W : WeightedHadamard n ℓ) (k : ℕ) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  graph : MultiGraph (Fin k ⊕ V) E
  drawing : Nonempty (TerminalDrawing graph)
  side : Fin k ⊕ V → Fin 2
  weight : V → Fin n → ℂ
  weight_mem : ∀ v, weight v ∈ W.weights (side (.inr v)) (vertexDegree graph (.inr v))

attribute [instance] WeightedGadget.fv WeightedGadget.fe

namespace WeightedGadget

variable {n ℓ : ℕ} {W : WeightedHadamard n ℓ} {k : ℕ}

open scoped Classical in
/-- **The value of a gadget** of a weighted Hadamard matrix at indices `α` of
its terminals: the sum over the indices of the inner vertices of the product
of the weights and of the entries of `C` on the edges. -/
def value (Ψ : WeightedGadget W k) (α : Fin k → Fin n) : ℂ :=
  ∑ β : Ψ.V → Fin n, (∏ v, Ψ.weight v (β v)) *
    ∏ e, W.read (Ψ.side (Ψ.graph.src e)) (Ψ.side (Ψ.graph.dst e))
      (Sum.elim α β (Ψ.graph.src e)) (Sum.elim α β (Ψ.graph.dst e))

/-- **The conjugate gadget** `Ψ*` of a gadget of a weighted Hadamard matrix:
the mirror image with every edge replaced by `ℓ - 1` parallel edges, every
side kept at the mirror vertex and every weight replaced by its complex
conjugate. It is a gadget of the same matrix. -/
def conj (Ψ : WeightedGadget W k) : WeightedGadget W k where
  V := Ψ.V
  E := Σ _ : Ψ.E, Fin (ℓ - 1)
  graph := conjGadget Ψ.graph ℓ
  drawing := conjGadget_drawing Ψ.graph Ψ.drawing ℓ
  side u := Ψ.side (mirrorVertex u)
  weight v a := star (Ψ.weight v a)
  weight_mem v := by
    have h := W.star_mem _ _ _ (Ψ.weight_mem v)
    have hl : ((ℓ - 1 : ℕ) : ZMod ℓ) = -1 := by
      rw [Nat.cast_sub W.period_pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hdeg : (((ℓ - 1) * vertexDegree Ψ.graph (mirrorVertex (Sum.inr v)) : ℕ) : ZMod ℓ) =
        -(vertexDegree Ψ.graph (.inr v) : ZMod ℓ) := by
      rw [Nat.cast_mul, hl, neg_one_mul]
      rfl
    rw [vertexDegree_conjGadget, hdeg]
    exact h

/-- **The terminals of `Ψ*`** are those of `Ψ` in the reverse order, with
degrees multiplied by `ℓ - 1`. -/
theorem vertexDegree_conj_terminal (Ψ : WeightedGadget W k) (i : Fin k) :
    vertexDegree Ψ.conj.graph (.inl i) = (ℓ - 1) * vertexDegree Ψ.graph (.inl i.rev) :=
  vertexDegree_conjGadget Ψ.graph ℓ (.inl i)

/-- The conjugate keeps edges between opposite sides. -/
theorem conj_sides (Ψ : WeightedGadget W k)
    (h : ∀ e, Ψ.side (Ψ.graph.src e) ≠ Ψ.side (Ψ.graph.dst e)) :
    ∀ e, Ψ.conj.side (Ψ.conj.graph.src e) ≠ Ψ.conj.side (Ψ.conj.graph.dst e) := by
  intro p
  change Ψ.side (mirrorVertex (mirrorVertex _)) ≠ Ψ.side (mirrorVertex (mirrorVertex _))
  rw [mirrorVertex_mirrorVertex, mirrorVertex_mirrorVertex]
  exact h p.1

open scoped Classical in
/-- **The value of the conjugate gadget**: the value of `Ψ*` at
`α` is the complex conjugate of the value of `Ψ` at the reversed indices. -/
theorem value_conj (Ψ : WeightedGadget W k) (α : Fin k → Fin n) :
    Ψ.conj.value α = star (Ψ.value (α ∘ Fin.rev)) := by
  unfold value
  rw [star_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [star_mul', star_prod, star_prod]
  congr 1
  change ∏ p : Σ _ : Ψ.E, Fin (ℓ - 1), W.read
    (Ψ.side (mirrorVertex (mirrorVertex (Ψ.graph.src p.1))))
      (Ψ.side (mirrorVertex (mirrorVertex (Ψ.graph.dst p.1))))
      (Sum.elim α β (mirrorVertex (Ψ.graph.src p.1)))
        (Sum.elim α β (mirrorVertex (Ψ.graph.dst p.1))) = _
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [mirrorVertex_mirrorVertex, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, W.read_pow_pred]
  congr 2 <;> exact elim_mirrorVertex α β _

end WeightedGadget

/-! ### The conjugate gadget of a twinned Hadamard matrix -/

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

theorem IsPeriod.star_of_pow {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {z : Qbar}
    (hz : z ^ ℓ = 1) : star (ι z) = ι (z ^ (ℓ - 1)) := by
  rw [map_pow]
  exact SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ ℓ hℓ.pos
    (by rw [← map_pow, hz, map_one])

/-- At the degree `(ℓ - 1) d` the moment is the complex conjugate of the
moment at `d`. -/
theorem IsPeriod.moment_pred_mul {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) (a : Fin T.order)
    (d : ℕ) : ι (T.moment a ((ℓ - 1) * d)) = star (ι (T.moment a d)) := by
  unfold moment
  rw [map_sum, map_sum, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hℓ.star_of_pow ι (by rw [← pow_mul, mul_comm, pow_mul, hℓ.phase_pow, one_pow]), ← pow_mul,
    mul_comm]

open scoped Classical in
/-- **The conjugate gadget on twin classes**: under any complex embedding the
value on twin classes of `Ψ*` at `α` is the complex conjugate of that of `Ψ`
at the reversed indices. -/
theorem IsPeriod.classValue_conjGadget {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {k : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E)
    (α : Fin k → Fin T.order) :
    ι (T.classValue (conjGadget G ℓ) α) = star (ι (T.classValue G (α ∘ Fin.rev))) := by
  unfold classValue
  rw [map_sum, map_sum, star_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [map_mul, map_prod, star_mul', star_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [vertexDegree_conjGadget, hℓ.moment_pred_mul]
    rfl
  · rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [conjGadget_src, conjGadget_dst, elim_mirrorVertex, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [hℓ.star_of_pow ι (hℓ.core_pow _ _), map_pow]

open scoped Classical in
/-- **The value of the conjugate gadget**: under any complex embedding the
value of `Ψ*` at colours `x` is the complex conjugate of the value of `Ψ` at
the reversed colours, times `(c ^ (ℓ - 1) / c̄) ^ |E|` (one when `c = 1`). -/
theorem IsPeriod.gadgetValue_conjGadget {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ) {k : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E) (x : Fin k → Fin q) :
    ι (gadgetValue (Matrix.of M) (conjGadget G ℓ) x) =
      (ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E *
        star (ι (gadgetValue (Matrix.of M) G (x ∘ Fin.rev))) := by
  unfold gadgetValue
  rw [map_sum, map_sum, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod, map_prod, star_prod, Fintype.prod_sigma, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [conjGadget_src, conjGadget_dst, elim_mirrorVertex, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Matrix.of_apply]
  rw [← map_pow, hℓ.complex_entry_pow_pred]

end TwinnedHadamard

end SymPlGH.Paper
