module

public import SymPlGH.Paper.Section15StepsLiftsEmpty
public import SymPlGH.Paper.Section15StepsLiftsPassingGen

/-!
# Section 15.11, Lemma 15.45 (proof): the passage of a lift through the empty string

For a lift `X^♮` at a place (Lemma 15.43(iv)), the passage `R_{X,∅}` through the empty string is the
canonical identification `X^♮ ⊗_𝒩 𝒩 = X^♮ = 𝒩 ⊗_𝒩 X^♮`.

* `liftSrcProj`, `liftTgtProj`: the projections onto `X^♮ ⊗_𝒩 (𝒩 ⊗ ∅)` and `(𝒩 ⊗ ∅) ⊗_𝒩 X^♮`.
* `emptyInR`, `emptyInL`: `x ↦ x ⊗ 𝟙` and `x ↦ 𝟙 ⊗ x`.
* `emptyPassage`: the canonical identification `X^♮ ⊗_𝒩 𝒩 → X^♮ → 𝒩 ⊗_𝒩 X^♮`.
* `emptyPassage_isLiftPassage`: it is a passage of the lift through the empty string (when some
  passage through the empty string exists, the two projections being then self-adjoint).
* `liftPassage_emptyGen`: by the uniqueness of Lemma 15.43(iv), `R_{X,∅}` is the canonical
  identification: it passes the identity of `𝒩` unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The empty string -/

/-! ### The canonical identification -/

section Shore

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The passage of a lift through the empty string is the canonical identification**
(Lemma 15.45, proof): by the uniqueness of the passages (Lemma 15.43(iv)), `R_{X,∅}` is the
identification `X^♮ ⊗_𝒩 𝒩 = X^♮ = 𝒩 ⊗_𝒩 X^♮`, so it passes the identity of `𝒩` unchanged. -/
theorem liftPassage_emptyGen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (hU : liftPassage_statement Y.Λ) :
    liftPassage_empty_statementGen (K := K) Y := by
  have hE := emptyPassage_isLiftPassage Y.Λ (Y.isPass [])
  obtain ⟨R', -, huniq⟩ := hU []
  have hY : Y.R [] = emptyPassage Y.Λ := (huniq _ (Y.isPass [])).trans (huniq _ hE).symm
  unfold liftPassage_empty_statementGen LiftPassesUnchangedGen emptyIns
  rw [hY]
  exact emptyPassage_unchanged Y.Λ

end Shore

end SymPlGH.Paper.Section15Steps
