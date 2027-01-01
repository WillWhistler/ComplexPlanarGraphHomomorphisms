module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidShoreZero
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramShoreConj
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramWholeClosure
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The middle identity for the whole marginal at the copied pin, both fused letters

See Section 15.

With `U = f fᴴ` on the whole code, the middle identity holds at every head when every first unit insertion
`Eᴴ (v ⊗ η)` is `f z` with `fᴴ f z = κ z` (`cellMid_shoreZero_iso`, through `mid_of_legForm_iso` and the leg form;
`cellMid_shoreOne_iso` along the unitary of the pair). From the reading `h1 : d₁ᴴ E = (I₀ E₀) fᴴ` and the scaled
isometry of `f` on the vectors `E₀ᴴ y`, every first unit insertion is of this form (`isoRange_of_reading`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

section GenericIso

variable {Pn A H W : Type} [Fintype Pn] [Fintype A] [Fintype H] [Fintype W] {Zc : FrobCode}

end GenericIso

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY

/-- **The middle identity for the whole marginal at the copied pin of the first fused letter.** -/
theorem cellMid_shoreZero_iso {w₀ : List (Fin (Charged.dLetters period))} {Hc : Type} [Fintype Hc]
    [DecidableEq Hc] (emb : Matrix (openedIdx S w₀) Hc ℂ) (hw : w₀ = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (Dh : Matrix (Fin q) (Fin q) ℂ) {Zc : FrobCode} (f : Matrix Hc Zc.H ℂ) {κ : ℂ} (hκ : star κ = κ)
    (hrange : ∀ v : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ, ∃ z : Zc.H → ℂ, fᴴ *ᵥ (f *ᵥ z) = κ • z ∧
      f *ᵥ z = (cellRowE Y emb hw)ᴴ *ᵥ fun p => v p.1 * pairStateBlock Y (hostWireUnit Y) p.2) :
    ∀ l (B : Matrix (Fin q) (Fin q) ℂ), ∑ j, (f * fᴴ) j l *
        ((Dh ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
          middleAction emb (fun x => c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (cast (congrArg (openedIdx S) hw) x)) j * (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace =
      κ * ((Dh ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
          middleAction emb (fun x => c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (cast (congrArg (openedIdx S) hw) x)) l * (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace :=
  mid_of_legForm_iso (cellRowE Y emb hw) c (star (cSY))⁻¹ (cellLegRChart Y Y.jHostChartW)
    (fun b => ComplexRecordData.padLetter (cellLegRChart Y Y.jHostChartW b)ᵀ) (pairStateBlock Y (hostWireUnit Y))
    (fun b => by rw [← cellMidL_eq_padLetter Y b]; exact cellMidL_trace Y b)
    _ (middleAction_pinLegForm Y emb hw c) Dh f hκ hrange

/-- **The middle identity for the whole marginal at the copied pin of the second fused letter.** -/
theorem cellMid_shoreOne_iso (M : pair.ShoreMatrices C finite S.charts) {w₀ : List (Fin (Charged.dLetters period))}
    {Hc : Type} [Fintype Hc] [DecidableEq Hc]
    (emb : Matrix (openedIdx S w₀) Hc ℂ) (hw : w₀ = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (Dh : Matrix (Fin q) (Fin q) ℂ) {Zc : FrobCode} (f : Matrix Hc Zc.H ℂ) {κ : ℂ} (hκ : star κ = κ)
    (hrange : ∀ v : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ, ∃ z : Zc.H → ℂ, fᴴ *ᵥ (f *ᵥ z) = κ • z ∧
      f *ᵥ z = (cellRowE Y emb hw)ᴴ *ᵥ fun p => v p.1 * pairStateBlock Y (hostWireUnit Y) p.2) :
    ∀ l (B : Matrix (Fin q) (Fin q) ℂ), ∑ j, (f * fᴴ) j l *
        ((Dh ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
          middleAction emb (fun x => (pairOneSrc (period := period) D)ᴴ *
            (c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
              (cast (congrArg (openedIdx S) hw) x)) * pairOneSrc (period := period) D) j *
          (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace =
      κ * ((Dh ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
          middleAction emb (fun x => (pairOneSrc (period := period) D)ᴴ *
            (c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
              (cast (congrArg (openedIdx S) hw) x)) * pairOneSrc (period := period) D) l *
          (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))).trace := by
  intro l B
  have hU : (pairOneSrc (period := period) D)ᴴ * pairOneSrc (period := period) D = 1 :=
    mul_eq_one_comm.1 (pairOneSrc_unitary (period := period) M)
  have h₂ : (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
        (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, srcMat_unitary M, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have h0 := cellMid_shoreZero_iso Y emb hw c
  exact mid_of_conj _ _ h₂ hU _ _ (fun j => middleAction_conj_pair emb _ _ j) (f * fᴴ) κ
    (fun D' l' B' => h0 D' f hκ hrange l' B') Dh l B

end RNatCell

end SymPlGH.Evaluation.Odd.Record
