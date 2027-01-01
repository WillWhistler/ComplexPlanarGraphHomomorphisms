module

public import SymPlGH.Paper.SharpCertificate.PadFreeColumns

@[expose] public section

attribute [local simp] Function.swap

/-!
# The weights of the capped closing pads

Leaving a closing pad out of a state (`Realized.drop`) contracts the state at the pad with the weight
`p ↦ Σ_b K_b conj(T(p, b))` of the costate `K`. For the four costates of the closing pads the weights are, up to
nonzero constants, the coordinates of the vacua: at a pad summed against the vector of its string the weight is a
multiple of the vector of the pad, and at a pad of a string left free its pairing with the vector of the pad is not
zero. A law over `ℂ` with one nonzero constant gives a law in the table field (`exists_field_const`).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

/-- **A law over `ℂ` with one nonzero constant is a law in the field.** -/
theorem exists_field_const {α K : Type} [Field K] (emb : K →+* ℂ) (P : α → Prop) (Lf Rf : α → K) (μ : ℂ)
    (hμ : μ ≠ 0) (h : ∀ a, P a → emb (Lf a) = μ * emb (Rf a)) : ∃ κ : K, κ ≠ 0 ∧ ∀ a, P a → Lf a = κ * Rf a := by
  by_cases ex : ∃ a, P a ∧ Rf a ≠ 0
  · obtain ⟨a₀, ha₀, hr⟩ := ex
    have hκ : emb (Lf a₀ / Rf a₀) = μ := by
      rw [map_div₀, h a₀ ha₀, mul_div_assoc, div_self ((map_ne_zero emb).mpr hr), mul_one]
    refine ⟨Lf a₀ / Rf a₀, fun e => hμ (by rw [← hκ, e, map_zero]), fun a ha => emb.injective ?_⟩
    rw [map_mul, hκ, h a ha]
  · push Not at ex
    refine ⟨1, one_ne_zero, fun a ha => ?_⟩
    have hr := ex a ha
    apply emb.injective
    rw [h a ha, hr, map_zero, mul_zero, one_mul, map_zero]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The weight of the plain closing pad of the row strings is its read. -/
theorem weight_capR (p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1)) :
    ∑ b, ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuumᴴ) () b *
        star ((E.padChainR divides twoPower).coord (p, ()) b) = E.rowPadRead divides twoPower p.val := by
  rw [E.rowPadRead_eq, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply, star_mul']
  ring

/-- The weight of the flagged closing pad of the row strings. -/
theorem weight_capRd (p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1)) :
    ∑ b, (emptyDualScale D.residuePalette embed *
        ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum)ᵀ) () b *
        star ((E.padChainRd divides twoPower).coord (p, ()) b) =
      emptyDualScale D.residuePalette embed () () * star (E.rowPadRead divides twoPower p.val) := by
  rw [E.rowPadRead_eq, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [E.dual_single_coord, star_star]
  simp only [Matrix.mul_apply, Fintype.univ_unit, Finset.sum_singleton, Matrix.transpose_apply]
  ring

/-- The weight of the plain closing pad of the padded carries. -/
theorem weight_capL (p : Fin (E.dim (columnPadLetter D DL DR C).1)) :
    ∑ b, (DL.identityCutVacuum.vacuumᴴ) () b * star ((E.padChainL).coord (p, ()) b) =
      star (E.columnPadRead p.val) := by
  rw [columnPadRead, dite_eq_left p.isLt, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply, star_mul']
  rw [mul_comm]
  rfl

/-- The weight of the flagged closing pad of the padded carries. -/
theorem weight_capLd (p : Fin (E.dim (columnPadLetter D DL DR C).1)) :
    ∑ b, (emptyDualScale D.residuePalette embed * (DL.identityCutVacuum.vacuum)ᵀ) () b *
        star ((E.padChainLd).coord (p, ()) b) =
      emptyDualScale D.residuePalette embed () () * E.columnPadRead p.val := by
  rw [columnPadRead, dite_eq_left p.isLt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [E.dual_single_coord, star_star]
  simp only [Matrix.mul_apply, Fintype.univ_unit, Finset.sum_singleton, Matrix.transpose_apply]
  rw [mul_assoc, mul_comm (DL.identityCutVacuum.vacuum b ())]
  rfl

/-- The row pad reads have norm one. -/
theorem rowPadRead_norm :
    ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
      star (E.rowPadRead divides twoPower p.val) * E.rowPadRead divides twoPower p.val = 1 := by
  have h := norm_coord_vacuum (E.padChainR divides twoPower).coord
    ((E.padChainR divides twoPower).transport true).iso _ (padLastR D DL DR C (rowLetter C divides twoPower)).norm
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [E.rowPadRead_eq, star_star]
  ring

/-- The column pad reads have norm one. -/
theorem columnPadRead_norm :
    ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
      star (E.columnPadRead p.val) * E.columnPadRead p.val = 1 := by
  have h := norm_coord_vacuum (E.padChainL).coord ((E.padChainL).transport true).iso _ DL.identityCutVacuum.norm
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [columnPadRead, dite_eq_left p.isLt]
  rfl

end EvenTableLetters

end SymPlGH.Record.Direct
