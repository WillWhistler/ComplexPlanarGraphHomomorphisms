module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymmOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The symmetry of the crossings of the codes of a cell from the double crossings of their lift words (Lemma 15.17)

See Section 15.

Lift data of a code give its bridge to the anchored range of the word of two lifts, realized along `k K`
(`CellLiftData.toSortBridge`). The code of the centre has the lift data of the word of the two vacuum lifts, which is
its host word (`centreLiftData`). With lift data for the codes at every sort, the double crossings of the lift words of
every pair of codes give the symmetry conjunct of the codes of the cell at the old data (`oldCodes_symm_of_liftData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY Notation.YB Notation.PcY Notation.passcY
  Notation.BBY


/-- **The bridge of a code with lift data** to the anchored range of the word of its two lifts, realized along `k K`. -/
def CellLiftData.toSortBridge {c : Y.CellSortCode} (L : Y.CellLiftData c) : Y.CellSortBridge c where
  a := L.a
  b := L.b
  R := L.R
  k := L.k
  e := L.e
  hk := L.hk
  hke := L.hke
  he := L.he
  ι := L.k ≫ L.K
  hE := L.hE
  hι := L.ι_iso
  hb := L.hb

/-- **The lift data of the code of the centre** (Lemma 15.17): the word of the two vacuum lifts is the host
word of the code, its passages through the letters are those of the word, and the identity is the inclusion. -/
def centreLiftData (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    Y.CellLiftData (Y.centreSortCode Hz) :=
  CellLiftData.ofIncl Y (Y.centreSortCode Hz) (.inl true) (.inl false) (𝟙 (Y.liftPairWord (.inl true) (.inl false)))
    ((Category.id_comp _).trans ((EDagY).adjoint_id _)) ((EActY).id_mem _)
    ((congrArg (fun f => (Y.centreSortCode Hz).e.hom ≫ f)
      ((Category.comp_id _).trans ((EDagY).adjoint_id _))).trans (Category.comp_id _))
    ((congrArg (fun f => f ≫ 𝟙 _ ≫ (Y.centreSortCode Hz).e.hom) ((EDagY).adjoint_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)))
    (fun β => ObjNatural.congr rfl (Y.centrePass_eq_liftPair β).symm (ObjNatural.id _))

open scoped Notation.XY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
