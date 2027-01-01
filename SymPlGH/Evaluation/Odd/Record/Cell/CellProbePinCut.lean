module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeCut
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinOrth
public import SymPlGH.Evaluation.Odd.Chains.CutFirstLetter
public import SymPlGH.Evaluation.Odd.Fine.PinDiagCut
public import SymPlGH.Evaluation.Odd.Chains.CornerHost
public import SymPlGH.Evaluation.Odd.Record.PairReadLactDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation


/-!
# The pin blocks of the probe letters of the cell, through the cuts of their words (Lemmas 15.16 and 15.17)

Lemma 15.16 (each probe is realized in `Wᵛ W Wᵛ W` through the wire cut by the position of
its own code), Lemma 15.17 (the positions read as indicators of the copied points).

At the cell of a support pair (`RNatCell`):

* `realize_probeId_cut`, `realize_probeId_cutFirst_true`, `realize_probeId_cutFirst_false`: the realization of the
  identity of a probe letter is fixed by the cut of its word, and by the cut of its first letter `W`;
* `extHom_pos_true`, `cellRead_pos_true`: the position of the mirror probe reads as the indicator of the left copied
  point at the first of the last two slots;
* `cellRead_unitLeft_pos_true`: the cut of `W` by that position reads as the indicator beside the identity;
* `cellRead_cutW_true`: the cut of the letter `W` behind `Wᵛ` reads through the passage past `Wᵛ`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY Notation.EWY Notation.crComp
  Notation.crId_crAppHom_etc Notation.crWord Notation.UReal Notation.crLetterY

/-- The probe letter of side `b` as a word over the alphabet of the cell. -/
abbrev probeAW (b : Bool) : Detectors.Alpha.AWords (LObjY) := FreeMonoidalCategory.of (Sum.inr (Sum.inl b))

/-- **The realization of the identity of a probe letter is fixed by the cut of its word by its position.** -/
theorem realize_probeId_cut (b : Bool) :
    (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW b))) ≫ (ExtCY).cutPair ((UReal) b).pos =
      (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW b))) := by
  cases b
  · have h := Y.probeIncl_cutPair_false
    simp only [Detectors.Alpha.Realized.realize, Category.assoc, Category.id_comp]
    exact congrArg (fun t => _ ≫ t) h
  · have h := Y.probeIncl_cutPair_true
    simp only [Detectors.Alpha.Realized.realize, Category.assoc, Category.id_comp]
    exact congrArg (fun t => _ ≫ t) h

/-- **The realization of the identity of the probe letter `true` is fixed by the cut of its first letter `W`.** -/
theorem realize_probeId_cutFirst_true :
    (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW true))) ≫ (ExtCY).cutFirst ((UReal) true).pos =
      (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW true))) := by
  have h1 := Y.realize_probeId_cut true
  have h2 := (ExtCY).cutPair_cutFirst (cellUnitReal_pos Y true).2
  have h3 := congrArg (fun t => t ≫ (ExtCY).cutFirst ((UReal) true).pos) h1
  have h4 := congrArg (fun t => (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW true))) ≫ t) h2
  simp only [Category.assoc] at h3
  exact h3.symm.trans (h4.trans h1)

/-- **The realization of the identity of the probe letter `false` is fixed by the cut of its first letter `W`.** -/
theorem realize_probeId_cutFirst_false :
    (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW false))) ≫ (ExtCY).cutFirst ((UReal) false).pos =
      (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW false))) := by
  have h1 := Y.realize_probeId_cut false
  have h2 := (ExtCY).cutPair_cutFirst (cellUnitReal_pos Y false).2
  have h3 := congrArg (fun t => t ≫ (ExtCY).cutFirst ((UReal) false).pos) h1
  have h4 := congrArg (fun t => (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj (Y.probeAW false))) ≫ t) h2
  simp only [Category.assoc] at h3
  exact h3.symm.trans (h4.trans h1)

/-- The transport of the position of the mirror probe is the left position of the cell. -/
theorem extHom_pos_true : ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) true).pos =
    (InducedCategory.homMk (Y.M.leftPosS Y.O (corner_one Y.O.res) Y.lastSlotL) :
      @Quiver.Hom (Chains.ReadWords.Words (jointRead Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M)
        (rightFine Y.M Y.xfer) Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
        (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
        (cpass_whole Y.O.res Y.M.DR))) _ .empty .empty) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint (𝟙 _) ≫
      (𝟙 _ ≫ Y.M.toPair.leftPosS Y.O (corner_one Y.O.res) Y.lastSlotL ≫ 𝟙 _) ≫ 𝟙 _ =
    Y.M.leftPosS Y.O (corner_one Y.O.res) Y.lastSlotL
  rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint_id]
  simp only [Category.id_comp, Category.comp_id]

/-- **The position of the mirror probe reads as the indicator of the left copied point at the first of the last two
slots.** -/
theorem cellRead_pos_true :
    (CRc) ((UReal) true).pos =
      Matrix.diagonal (fun τ : S.outer.Tup (Fine.lastTwo Y.O.sort) =>
        if (⟨Fine.lastTwo Y.O.sort 0, τ 0⟩ : S.outer.Pt) = ⟨false, S.charts.left.referenceClass⟩ then (1 : ℂ)
          else 0) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have e1 := Y.extHom_pos_true
  have eL := cell_pairRead_posCastSucc Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) Y.M.flipsL
    (cell_sortL Y.M Y.O Y.lastSlotL Y.lastSlotL_spec) (outerCode_pointLeft Y.xfer S.charts C finite Y.roots)
  rw [← Y.lastSlotL_spec] at eL
  unfold cellRead
  rw [e1]
  exact eL

/-- The indicator of the left copied point at the first of the last two slots. -/
abbrev leftPtInd (τ : S.outer.Tup (Fine.lastTwo Y.O.sort)) : ℂ :=
  if (⟨Fine.lastTwo Y.O.sort 0, τ 0⟩ : S.outer.Pt) = ⟨false, S.charts.left.referenceClass⟩ then 1 else 0

/-- **The cut of the wire `W` on its left by the position of the mirror probe reads as the indicator of the left
copied point.** -/
theorem cellRead_unitLeft_pos_true :
    (CRc) (unitLeft ((UReal) true).pos ((ExtCY).wordObj [false])) =
      Matrix.diagonal Y.leftPtInd ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false])))
          (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false]))) ℂ) := by
  have hpa : ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) true).pos ∈
      (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
        (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
        (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite).actual := by
    rw [Y.extHom_pos_true]
    exact cellOpenedAct_posUnitCellL Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec
  exact cellRead_lact_diag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) _ hpa
    Y.cellRead_pos_true (crWord [false])

/-- **The cut of the letter `W` behind `Wᵛ` by the position of the mirror probe reads through the passage past
`Wᵛ`.** -/
theorem cellRead_cutW_true :
    (CRc) ((ExtCY).cutW ((UReal) true).pos) =
      ltensorMat (S.outer.framePassage (wordCar (PBY) ((BWY) ((ExtCY).letter true))) (Fine.lastTwo Y.O.sort))
        (Matrix.diagonal Y.leftPtInd ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false])))
            (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false]))) ℂ)) := by
  have hpos := (cellUnitReal_pos Y true).1
  have hl : unitLeft ((UReal) true).pos ((ExtCY).wordObj [false]) ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ hpos) ((EActY).leftUnitor_mem _))
  have h := crWhiskerLeft (crLetterY true) hl
  have h2 := Y.cellRead_unitLeft_pos_true
  exact h.trans (congrArg (ltensorMat _) h2)


end RNatCell

end SymPlGH.Evaluation.Odd.Record
