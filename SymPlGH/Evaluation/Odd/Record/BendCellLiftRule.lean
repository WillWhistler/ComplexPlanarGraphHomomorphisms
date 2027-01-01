module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRuleRange
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCopyCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeCrossRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRelPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassYOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRegroup
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# Lemma 15.16 for the vacuum lifts of the bend cell at the frame with the pairs (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle, with `K′` the product of the old slots; an `A`-bimodule projection on `F_A(T)` is a `K′`-bimodule projection
of this realisation, so that Lemma 15.16 applies), Section 15.

At the new codes of the cell given at their left letters (`openedNewCodes (cellCodes …) L`), a frame resolution of
their regular frame and a word `V` over the alphabet of the cell:

* `cellRegroupWordV`, `cellRegroupEquivV`: the cell word of the summands beside `V` and its coordinates, a regrouping
  (`cellRegroupV_regroup`, `_compPass`, `_bank`, `cellRegroupWordV_coiso`);
* `bendCell_lift_rule`: **a cable of a vacuum lift through the frame with the pairs, beside the cell word of the new
  codes and the base word of `V`, is natural for the compression of the lift of a full-power representative**, when
  it restricts along the merges to copies of the old cable satisfying the rule of the lift. The pair relations of the
  codes (`cellCodes_relLeft`, `_relMix`, `_relCross`, `_relMixOpened`, `_pairRightCarried`) and the passages of the
  codes through `V` (`relPassYOld_cell`, `relPassY_cellCodes` scaled by the unit scale) are those of the cell; the
  rest is `cellPairs_lift_rule_copies`;
* `bendCell_fullPowerRep`, `bendCell_lift_mem`: the full-power representative and the membership of its lift, from
  their forms on the coordinates of the record word of `V` (`cellWordEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY_2 Notation.BBY Notation.LObjY Notation.AlphY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.RngY Notation.EDagCY Notation.LiftsY_2 Notation.jCY Notation.DbY
  Notation.K_Pab Notation.Wab Notation.cExtY_cLiftY_etc

section Generic

variable {Kc B A Z : Type} [Fintype Kc] [DecidableEq Kc] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]

end Generic

section GenericLift

variable {A H Y Y' : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **A lift beside an identity factor read on new coordinates** is the lift of the map read on them:
`(P ⊗ 1) (G read through e) (P ⊗ 1)ᴴ = ((P ⊗ 1) G (P ⊗ 1)ᴴ) read through e`. -/
theorem kron_one_conj_submatrix (Pm : Matrix A H ℂ) (Gm : Matrix (H × Y) (H × Y) ℂ) (e : Y' ≃ Y) :
    (Pm ⊗ₖ (1 : Matrix Y' Y' ℂ)) * Gm.submatrix ((Equiv.refl H).prodCongr e) ((Equiv.refl H).prodCongr e) *
        (Pm ⊗ₖ (1 : Matrix Y' Y' ℂ))ᴴ =
      ((Pm ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm * (Pm ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ).submatrix ((Equiv.refl A).prodCongr e)
        ((Equiv.refl A).prodCongr e) := by
  rw [kronecker_one_submatrix_equiv Pm e, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

/-- **A lift read on new coordinates of the identity factor, regrouped**, is the lift of the original map regrouped
through the new coordinates. -/
theorem kron_one_conj_regroup {T W : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    (Pm : Matrix (T × W) H ℂ) (Gm : Matrix (H × Y) (H × Y) ℂ) (e : Y ≃ Y') :
    ((Pm ⊗ₖ (1 : Matrix Y' Y' ℂ)) * Gm.submatrix ((Equiv.refl H).prodCongr e.symm)
        ((Equiv.refl H).prodCongr e.symm) * (Pm ⊗ₖ (1 : Matrix Y' Y' ℂ))ᴴ).submatrix
        ((Equiv.prodAssoc T W Y').symm.trans ((Equiv.refl _).prodCongr (Equiv.refl Y').symm))
        ((Equiv.prodAssoc T W Y').symm.trans ((Equiv.refl _).prodCongr (Equiv.refl Y').symm)) =
      ((Pm ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm * (Pm ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ).submatrix
        ((Equiv.prodAssoc T W Y').symm.trans ((Equiv.refl _).prodCongr e.symm))
        ((Equiv.prodAssoc T W Y').symm.trans ((Equiv.refl _).prodCongr e.symm)) := by
  rw [kron_one_conj_submatrix Pm Gm e.symm, Matrix.submatrix_submatrix]
  rfl

end GenericLift

section RegroupV

variable {τ : Type} (Sw : τ → Detectors.Alpha.AWords (LObjY))

/-- **The cell word of the summands beside a word**: the words of a list of new codes, then a word `V`. -/
abbrev cellRegroupWordV (ts : List τ) (V : Detectors.Alpha.AWords (LObjY)) : Detectors.Alpha.AWords (LObjY) :=
  (ts.foldr (fun t A => Sw t ⊗ A) (𝟙_ _)) ⊗ V

/-- **The coordinates of the base word of the cell word of the summands beside a word** as those of the base words
of the new codes side by side, beside the base word of the word. -/
def cellRegroupEquivV (ts : List τ) (V : Detectors.Alpha.AWords (LObjY)) :
    Fine.wordTy (YB) ((CBaseY) (cellRegroupWordV Y Sw ts V)) ≃
      Fine.wordTy (YB) (.tensor (Codes.regroupWord (fun t => (CBaseY) (Sw t)) ts) ((CBaseY) V)) :=
  (cellAppendEquiv Y _ _).trans ((regroupFoldEquiv Y Sw ts).prodCongr (Equiv.refl _))

end RegroupV

section Bend

open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes

variable (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws (cellCodes Y fun t => (sc t).leftCode hper))

open scoped Notation.NY_2 Notation.TAY_3

set_option hygiene false in
local notation "WvY" => Fine.wordTy (YB) ((CBaseY) V)

set_option hygiene false in
local notation "JY" => (Σ t, Cd.X (Sum.inr t))

set_option hygiene false in
local notation "UY" => cellRegroupWordV Y (fun t => (sc t).U) (FrameChain.newSorts S.outer (NY).G (NY).mixed Cd) V

set_option hygiene false in
local notation "eY" => (cellRegroupEquivV Y (fun t => (sc t).U) (FrameChain.newSorts S.outer (NY).G (NY).mixed Cd)
  V).symm

open scoped Notation.LiftY

end Bend

end RNatCell

end SymPlGH.Evaluation.Odd.Record
