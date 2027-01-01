module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeInputsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagNatQ
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The bridge of the code of the centre of a cell (Lemma 15.17)

Lemma 15.17 (the codes of the cell on the anchored ranges of words of lifts), Lemma 15.16 (the
host passes a letter by the cable of the passages of the two vacuum lifts), Lemma 15.17 (the code
of the centre on the host).

The host word of the cell is the word of its two vacuum lifts, and its passage through a letter is the passage of
that word (`centrePass_eq_liftPair`, from `cellHost_wire_lifts`). So the code of the centre is bridged to the anchored
range of the word of the two vacuum lifts, with the identity as the inclusion (`centreSortBridge`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

/-- A passage is determined by its map. -/
theorem passage_eq_of_map {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {A Z : 𝒞}
    {p p' : Structure.Passage d A Z} (h : p.map = p'.map) : p = p' := by
  cases p; cases p'; cases h; rfl

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.HostY Notation.CHPY

set_option maxHeartbeats 850000 in
/-- **The passage of the host word of the cell through a letter is the passage of the word of its two vacuum lifts**
(for Lemma 15.17). -/
theorem centrePass_eq_liftPair (b : Bool) : ((CHPY) b).map = Y.liftPairPass (.inl true) (.inl false) b := by
  have e : ((CHPY) b).map = (((Y.codeLifts (.inl true)).letterPassage b).tensorLeft
      ((Y.codeLifts (.inl false)).letterPassage b)).map :=
    cellHost_wire_lifts Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b
  have h₁ : (Y.cellCodeFamily).letters (.inl true) (.inl b) = (Y.codeLifts (.inl true)).letterPassage b :=
    passage_eq_of_map (Y.codeLetters_inl_map (.inl true) b)
  have h₂ : (Y.cellCodeFamily).letters (.inl false) (.inl b) = (Y.codeLifts (.inl false)).letterPassage b :=
    passage_eq_of_map (Y.codeLetters_inl_map (.inl false) b)
  rw [e]
  exact (congrArg₂ (fun p p' => (Structure.Passage.tensorLeft p p').map) h₁ h₂).symm

/-- **The code of the centre is bridged to the anchored range of the word of the two vacuum lifts**
(Lemma 15.17): the host word is that word, its passages through the letters are those of the word, and the identity is
the inclusion. -/
def centreSortBridge (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    Y.CellSortBridge (Y.centreSortCode Hz) :=
  CellSortBridge.ofIncl Y (Y.centreSortCode Hz) (.inl true) (.inl false) (𝟙 (Y.liftPairWord (.inl true) (.inl false)))
    ((Category.id_comp _).trans ((EDagY).adjoint_id _)) ((EActY).id_mem _)
    ((congrArg (fun f => (Y.centreSortCode Hz).e.hom ≫ f)
      ((Category.comp_id _).trans ((EDagY).adjoint_id _))).trans (Category.comp_id _))
    ((congrArg (fun f => f ≫ 𝟙 _ ≫ (Y.centreSortCode Hz).e.hom) ((EDagY).adjoint_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)))
    (fun β => ObjNatural.congr rfl (Y.centrePass_eq_liftPair β).symm (ObjNatural.id _))

/-! ### The data of the codes of the cell from the bridges -/

section Sources

variable (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (hper : 2 < period)

/-- **The data of the codes of the cell from the bridges** (Lemma 15.17): the grade code and the code of the centre are
bridged (`gradeSortBridge`, `centreSortBridge`); with bridges for the comparison codes, the self-passage laws of the
grade code and of the comparison codes, the slot-conjugate classes of the passages of the codes carried by the lifts,
the symmetry of the crossings, sub-code data of the comparison codes with their ranges kept and readers at the codes
with the comparison codes on their sub-codes, the frame readings of the squares of the cut crossings with the ranges,
the projections and the passages of the codes come from the bridges (`sortBridge_readings`,
`sortBridge_readings_of_conj`). -/
noncomputable def codeSourcesOfBridges (hgrade : (Y.gradeSortCode Hg).SelfPassMul)
    (hcomp : ∀ j, (comp j).SelfPassMul) (Bc : ∀ j, Y.CellSortBridge (comp j)) (hJ : Y.CutComp comp)
    (hpass : ∀ t b, Y.ConjLiftNatural ((Y.sortsRealized hper (Y.cellSorts Hg Hz comp) t).pass b))
    (Dt : RNatSort → OpenedCode S) (hDt : Dt = cellCodes Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp)))
    (symm : ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
      (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P))
    (kc : Fin 2 → ℕ) (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j))
    (hQ : Y.DiagNatQ hper (Y.cellSorts Hg Hz comp) kc Dd)
    (J : ∀ L : CrossLaws (cellCodes Y (Y.sortsLeftD hper (Y.cellSorts Hg Hz comp) kc Dd)),
      RNatCell.CellReadersActP Y (cellCodes Y (Y.sortsLeftD hper (Y.cellSorts Hg Hz comp) kc Dd)) L)
    (hJc : Y.JCutCodesAtD (Y.sortsLeftD hper (Y.cellSorts Hg Hz comp) kc Dd)) :
    Y.CellCodeSources hper :=
  ⟨Hg, Hz, comp, fun j => (Bc j).sortBridged hper, hJ, kc, Dd, hQ, hJc,
    Y.cellSorts_selfPassMul Hg Hz comp hgrade hcomp,
    fun s t => sortBridge_readings (Y.cellSortBridges Hg Hz comp (Y.centreSortBridge Hz) Bc s)
      (Y.cellSortBridges Hg Hz comp (Y.centreSortBridge Hz) Bc t) hper,
    fun s t => sortBridge_readings (Y.cellSortBridges Hg Hz comp (Y.centreSortBridge Hz) Bc s)
      (Y.cellSortBridges Hg Hz comp (Y.centreSortBridge Hz) Bc t) hper,
    fun s t b => sortBridge_readings_of_conj (Y.cellSortBridges Hg Hz comp (Y.centreSortBridge Hz) Bc s) hper
      (x := .tensor (WireTree.ofList (Y.sortsRealized hper (Y.cellSorts Hg Hz comp) t).l) (.letter b))
      (x' := .tensor (.letter b) (WireTree.ofList (Y.sortsRealized hper (Y.cellSorts Hg Hz comp) t).l))
      ((Y.sortsRealized hper (Y.cellSorts Hg Hz comp) t).pass_act b) (hpass t b),
    Dt, hDt, symm, J⟩

end Sources

end RNatCell

end SymPlGH.Evaluation.Odd.Record
