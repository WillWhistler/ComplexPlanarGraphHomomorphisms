module

public import SymPlGH.Paper.Section14StepsSideAlgebraClauses

/-!
# Lemma 14.17 (d) and (e), for either side (Section 14.6, Step 4)

* `vector_clause` (d): for a realisable passage of the colour through a string `𝕐` and a realisable vector
  `ψ ≠ 0` on `𝕐`, the matrices `K_μ(z, x) = ⟨μ, P_{zx}[𝕐] ψ⟩` of `ψ` lie in one displacement wire;
* `ownPassage_clause` (e): the passage of the own colour through a displacement wire, with the entries
  `(P_{zx}[𝕄])_{gg'} = n conj(X_g(x, z)) X_{g'}(x, z)`, is realisable; each entry is zero or a projection of rank one,
  the entries have the sum `I` in every row and column; `δ_x X = ∑_z (P_{zx}[𝕄] X) δ_z` (14.chart); and for
  `𝕄 = 𝒜` the identity matrix is transparent to it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSideAlgebraClauses

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsDisplacementWireClass
open scoped Kronecker ComplexConjugate

section Algebra

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **Each entry of the own passage is zero or a projection of rank one.** -/
theorem pass_zero_or_rank_one (M : DisplacementWire A) (z x : ι) :
    StepsDisplacement.pass M z x = 0 ∨ trace (StepsDisplacement.pass M z x) = 1 := by
  have hc := basis_inner_col M x z x
  simp only [and_true] at hc
  by_cases h : A.part x = M.τ (A.part z)
  · right
    rw [if_pos h] at hc
    haveI : Nonempty ι := ⟨x⟩
    have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [trace, diag_apply, StepsDisplacement.pass, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hc, mul_inv_cancel₀ hn]
  · left
    ext g g'
    simp only [StepsDisplacement.pass, Matrix.of_apply, Matrix.zero_apply, WE_vanish M _ x z h, basis, Matrix.smul_apply,
      smul_eq_mul, mul_zero, map_zero, zero_mul]

/-- The identity matrix in the basis of `𝒜`: `I = ∑_g √d X_g`. -/
theorem elt_one_sqd [Nonempty ι] : elt (StepsDecompositions.DisplacementWire.one A) (fun _ => sqd d) = 1 := by
  have hd : sqd d ≠ 0 := StepsBaseVector.sqd_ne_zero A (Classical.arbitrary ι)
  simp only [elt, basis, smul_smul, mul_inv_cancel₀ hd, one_smul, StepsDecompositions.DisplacementWire.one,
    Matrix.one_mul, A.sum_one]

/-- **For `𝕄 = 𝒜` the identity matrix is transparent to the own passage**: `P_{zx}[𝒜] I = [z = x] I`. -/
theorem pass_one_transparent [Nonempty ι] (z x : ι) :
    StepsDisplacement.pass (StepsDecompositions.DisplacementWire.one A) z x *ᵥ (fun _ => sqd d) =
      if z = x then (fun _ => sqd d) else (0 : Fin r → ℂ) := by
  set N := StepsDecompositions.DisplacementWire.one A
  -- `∑_{g'} √d X_{g'}(x, z) = I(x, z)`
  have hsum : ∀ x z : ι, ∑ g', sqd d * basis N g' x z = if x = z then 1 else 0 := fun x z => by
    have := congrFun (congrFun (elt_one_sqd (A := A)) x) z
    simpa [elt, Matrix.sum_apply, Matrix.one_apply] using this
  funext g
  simp only [mulVec, dotProduct, StepsDisplacement.pass, Matrix.of_apply]
  have e : ∑ g', (Fintype.card ι : ℂ) * conj (basis N g x z) * basis N g' x z * sqd d =
      (Fintype.card ι : ℂ) * conj (basis N g x z) * ∑ g', sqd d * basis N g' x z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g' _ => ?_; ring
  rw [e, hsum]
  by_cases h : z = x
  · subst h
    simp only [if_true]
    -- `X_g(z, z) = (r √d)⁻¹`
    have hb : basis N g z z = (sqd d)⁻¹ * (r : ℂ)⁻¹ := by
      simp [basis, N, StepsDecompositions.DisplacementWire.one, StepsCommutant.E_diag_apply]
    rw [hb, map_mul, map_inv₀, map_inv₀, StepsDisplacement.conj_sqd, map_natCast, card_eq A]
    have hd : sqd d ≠ 0 := StepsBaseVector.sqd_ne_zero A z
    have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    have hsq := sqd_sq (d := d)
    push_cast
    field_simp
    rw [← hsq]; ring
  · simp [h, Ne.symm h]

end Algebra

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **Lemma 14.17 (d), the matrices of a vector**: for a realisable passage `f` of the colour through `𝕐`, whose
entries are orthogonal projections with sum `I` in every row and column, and a realisable vector `ψ ≠ 0` on `𝕐`,
the matrices `K_μ(z, x) = ⟨μ, P_{zx}[𝕐] ψ⟩` lie in one displacement wire. -/
theorem vector_clause [Nonempty (Fin q)] (hA : IsSideAlgebra D (controlWire D c) A)
    (hE : IsChannel D (controlWire D c) A.E) (finite : FiniteAt D (controlWire D c).matricesWord)
    {Y : Type} [Fintype Y] [DecidableEq Y] (Wy : FramedWire D Y) {f : Matrix (Y × Fin q) (Fin q × Y) ℂ}
    (hf : RealisablePassage (controlWire D c) Wy f) (blocks : StepsChannelBridge.PassageBlocks (passageBlock f))
    {ψ : Y → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) :
    ∃ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M ∧
      ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈ Submodule.span ℂ (Set.range (basis M)) := by
  obtain ⟨M₀, hM₀, hmem⟩ := StepsBaseVectorMap.exists_displacementWire_of_vector_left entryPeriod positive periodic
    hA hE finite Wy hf blocks hψ0 hψ
  refine ⟨StepsBaseVectorMap.ofConj hA.2 (StepsBaseVectorMap.transposeWire M₀),
    isDisplacementWire_transpose entryPeriod positive periodic
      (StepsClassChannelDatum.controlWire_chart_mapStar D c) hE hA.2 hM₀, fun μ => ?_⟩
  rw [StepsBaseVectorMap.span_ofConj]
  exact hmem μ

/-- **Lemma 14.17 (e), the passage of the own colour**: through a displacement wire with a realisable projection,
the passage `P_{zx}[𝕄]` is realisable, its entries are orthogonal projections, each zero or of rank one, with the
sum `I` in every row and column, and it satisfies `δ_x X = ∑_z (P_{zx}[𝕄] X) δ_z` (14.chart). -/
theorem ownPassage_clause [Nonempty (Fin q)] (M : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D c) (dispProj M)) :
    RealisablePassage (controlWire D c) (dispFrame (controlWire D c) M proj) (StepsFromRight.passM M) ∧
      CheckerboardBlockProjections (StepsFromRight.passM M) ∧
      (∀ z x, StepsDisplacement.pass M z x = 0 ∨ trace (StepsDisplacement.pass M z x) = 1) ∧
      ∀ x cf, StepsDisplacementRuns.dlt x * elt M cf =
        ∑ z, elt M (StepsDisplacement.pass M z x *ᵥ cf) * StepsDisplacementRuns.dlt z :=
  ⟨StepsOwnPassage.passM_realisable c M proj, StepsOwnColour.passM_blocks M, pass_zero_or_rank_one M,
    StepsDisplacementRuns.chart M⟩

end Datum

end SymPlGH.Paper.StepsSideAlgebraClauses
