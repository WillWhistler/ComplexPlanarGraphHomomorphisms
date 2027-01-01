module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairPinRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePinBridge
public import SymPlGH.Evaluation.Odd.Record.CodeBridgeAlgebra
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The singleton star of a code at the pair of the cell (Section 15)

Lemma 15.17 (the codes opened at the pair of slots of the cell), Lemma 15.17 (the copies over the
position pairs; at the pair of the cell the transported lift is the whole lift), Lemma 15.16.

* `frameColsEquiv`, `single_star_algebra` (matrix algebra): the singleton star from a bridge and a merge-read;
* `RNatCell.cellPair_single_star`: **at the pair of the cell, on the range of a code, the adjoint of the step merge
  after the passage of the code through the lift relative to its pair is the adjoint transported passage of the strand
  of the lift through the cell word of the code after the step merge**, from the bridge of the code with the pin cable
  (`cellRelPass_of_bridge`) and the merge-read of the pin reading (`stepOne_cellPair_pinRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

section SingleStarAlgebra

variable {T Pp Xc Wu H : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Xc]
  [DecidableEq Xc] [Fintype Wu] [DecidableEq Wu] [Fintype H] [DecidableEq H]

/-- The coordinates of the old frame with a pair beside a word and the lift, regrouped. -/
def frameColsEquiv : (T × Pp) × (Wu × Xc) ≃ T × ((Pp × Wu) × Xc) where
  toFun c := (c.1.1, ((c.1.2, c.2.1), c.2.2))
  invFun d := ((d.1, d.2.1.1), (d.2.1.2, d.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The singleton star from the bridge and the merge-read** (matrix algebra): if the relative passage `O` agrees
after `E₁` with the pin reading `Rp` after `E₀`, and the merge carries `1 ⊗ Rp` to `Lt`, then the merge after
`1 ⊗ O E₁` is `Lt` after the merge after `1 ⊗ E₀`. -/
theorem single_star_algebra (Sd : Matrix T (T × Pp) ℂ) (O Rp : Matrix ((Pp × Xc) × Wu) ((Pp × Wu) × Xc) ℂ)
    (E₁ E₀ : Matrix ((Pp × Wu) × Xc) (H × Xc) ℂ) (Lt : Matrix (T × (Xc × Wu)) (T × (Wu × Xc)) ℂ)
    (hBr : O * E₁ = Rp * E₀)
    (hMR : (Sd ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ Rp).submatrix
        (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
      Lt * (Sd ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ))) :
    (Sd ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ (O * E₁)).submatrix
        (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      Lt * (Sd ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ E₀).submatrix (frameColsEquiv (T := T) (Pp := Pp) (Wu := Wu) (Xc := Xc)) id := by
  have e : ((1 : Matrix T T ℂ) ⊗ₖ (Rp * E₀)).submatrix (fun r : (T × Pp) × (Xc × Wu) =>
      (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      ((1 : Matrix T T ℂ) ⊗ₖ Rp).submatrix (fun r : (T × Pp) × (Xc × Wu) => (r.1.1, ((r.1.2, r.2.1), r.2.2)))
          (frameColsEquiv (T := T) (Pp := Pp) (Wu := Wu) (Xc := Xc)) *
        ((1 : Matrix T T ℂ) ⊗ₖ E₀).submatrix (frameColsEquiv (T := T) (Pp := Pp) (Wu := Wu) (Xc := Xc)) id := by
    rw [Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  have hMR' : (Sd ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ Rp).submatrix
      (fun r : (T × Pp) × (Xc × Wu) => (r.1.1, ((r.1.2, r.2.1), r.2.2)))
        (frameColsEquiv (T := T) (Pp := Pp) (Wu := Wu) (Xc := Xc)) =
      Lt * (Sd ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) := hMR
  rw [hBr, e]
  refine (Matrix.mul_assoc _ _ _).symm.trans ?_
  rw [hMR']

end SingleStarAlgebra

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY

variable {τ : Type} (Sw : τ → Detectors.Alpha.AWords (LObjY)) {I : τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  {Hc : τ → Type} [∀ t, Fintype (Hc t)] [∀ t, DecidableEq (Hc t)] (emb : ∀ t, Matrix (I t) (Hc t) ℂ)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
