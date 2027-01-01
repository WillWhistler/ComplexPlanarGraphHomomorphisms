module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbePinCut
public import SymPlGH.Evaluation.Odd.Fine.BlockSep
public import SymPlGH.Core.Matrix.MatrixUnitaries
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The probe letters separate the pins: the pin cuts of the host letters (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `framePassage_magic_lastTwo`: the passage of the frame of two slots of the sorts `false`, `true` through a carrier
  of the outer codes is magic;
* `RNatCell.cellRead_cutFirst_true_sep`, `cellRead_cutFirst_false_sep`: the reading of the cut of the first letter
  `W` of `Wᵛ W Wᵛ W` by the position of the mirror (left) probe is separated across different left (right) points;
* `RNatCell.mirrorCutL`, `leftCutR`: **the mirror probe separates the left points and the left probe the right
  points**: the realization of the identity of each probe letter is fixed by the cut of its first letter;
* `RNatCell.hostPinCuts`, `pairPinCuts`: **the blocks of the identity of the host letters and of the word of two host
  letters are pin cuts.**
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

section Frame

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The passage of the frame of two slots of the sorts `false`, `true` through a carrier is magic.** -/
theorem framePassage_magic_lastTwo {t : Fin 2 → Bool} (ht : t = ![false, true]) (Pc : S.outer.Carrier Z) :
    CheckerboardBlockProjections (S.outer.framePassage Pc t) := by
  subst ht
  refine Opened.cablePass_magic _ (fun i => Pc.magic _) fun i j hij a c a' c' => ?_
  have hc := outer_blocks_commute Pc
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hc a c a' c'
  · exact (hc a' c' a c).symm
  · exact absurd rfl hij

/-- The tuple of a pair of outer points at the first slot is the left point. -/
theorem pairTupEquivAt_zero_ne {t : Fin 2 → Bool} (ht : t = ![false, true]) {a b : oneSlotPt S} (h : a.1 ≠ b.1) :
    (pairTupEquivAt ht a) 0 ≠ (pairTupEquivAt ht b) 0 := by
  subst ht
  intro e
  apply h
  have ea := pairTupEquiv_pairTupEquivAt (S := S) a
  have eb := pairTupEquiv_pairTupEquivAt (S := S) b
  have h1 : (pairTupEquiv S (pairTupEquivAt rfl a)).1 = (pairTupEquivAt rfl a) 0 := rfl
  have h2 : (pairTupEquiv S (pairTupEquivAt rfl b)).1 = (pairTupEquivAt rfl b) 0 := rfl
  rw [← congrArg Prod.fst ea, ← congrArg Prod.fst eb, h1, h2, e]

/-- The blocks of the passages of the two slots of sorts `false`, `true` commute. -/
theorem framePassage_slots_commute {t : Fin 2 → Bool} (ht : t = ![false, true]) (Pc : S.outer.Carrier Z) :
    ∀ a c a' c', passageBlock (Pc.pass (t 0)) a c * passageBlock (Pc.pass (t 1)) a' c' =
      passageBlock (Pc.pass (t 1)) a' c' * passageBlock (Pc.pass (t 0)) a c := by
  subst ht
  exact outer_blocks_commute Pc

/-- The tuple of a pair of outer points at the second slot is the right point. -/
theorem pairTupEquivAt_one_ne {t : Fin 2 → Bool} (ht : t = ![false, true]) {a b : oneSlotPt S} (h : a.2 ≠ b.2) :
    (pairTupEquivAt ht a) 1 ≠ (pairTupEquivAt ht b) 1 := by
  subst ht
  intro e
  apply h
  have ea := pairTupEquiv_pairTupEquivAt (S := S) a
  have eb := pairTupEquiv_pairTupEquivAt (S := S) b
  have h1 : (pairTupEquiv S (pairTupEquivAt rfl a)).2 =
      SymPlGH.Record.Direct.oneSlotEquiv _ (Fin.tail (pairTupEquivAt rfl a)) := rfl
  have h2 : (pairTupEquiv S (pairTupEquivAt rfl b)).2 =
      SymPlGH.Record.Direct.oneSlotEquiv _ (Fin.tail (pairTupEquivAt rfl b)) := rfl
  have ht : Fin.tail (pairTupEquivAt rfl a) = Fin.tail (pairTupEquivAt rfl b) := by
    funext i
    fin_cases i
    exact e
  rw [← congrArg Prod.snd ea, ← congrArg Prod.snd eb, h1, h2, ht]

end Frame

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY Notation.EWY Notation.crComp
  Notation.crId_crAppHom_etc Notation.crWord Notation.UReal Notation.crLetterY Notation.AWY

/-- The weight of the left copied point is supported on one first point. -/
theorem leftPtInd_supp (A B : S.outer.Tup (Fine.lastTwo Y.O.sort)) (hA : Y.leftPtInd A ≠ 0)
    (hB : Y.leftPtInd B ≠ 0) : A 0 = B 0 := by
  unfold leftPtInd at hA hB
  split_ifs at hA hB with h1 h2
  · exact eq_of_heq ((Sigma.mk.inj (h1.trans h2.symm)).2)
  all_goals simp at hA hB

set_option maxHeartbeats 400000 in
/-- **The cut of the letter `W` behind `Wᵛ`, beside `Wᵛ W`, is separated across different left points.** -/
theorem cellRead_cutW_whisker_sep :
    BlockSep (fun x y : S.outer.Tup (Fine.lastTwo Y.O.sort) => x 0 ≠ y 0)
      ((CRc) ((ExtCY).cutW ((UReal) true).pos ▷ (ExtCY).wordObj [true, false])) := by
  have hpos := (cellUnitReal_pos Y true).1
  have hl : unitLeft ((UReal) true).pos ((ExtCY).wordObj [false]) ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ hpos) ((EActY).leftUnitor_mem _))
  have hcw : (ExtCY).cutW ((UReal) true).pos ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hl
  have hw := Y.cellRead_whiskerRight_wordObj [true, false] hcw
  have hct := Y.cellRead_cutW_true
  have hs := blockSep_rtensor_ltensor_diag
    (fun i => (wordCar (PBY) ((BWY) ((ExtCY).letter true))).pass (Fine.lastTwo Y.O.sort i))
    ((wordCar (PBY) ((BWY) ((ExtCY).letter true))).magic _) ((wordCar (PBY) ((BWY) ((ExtCY).letter true))).magic _)
    (framePassage_magic_lastTwo (cell_last_two Y) _) Y.leftPtInd Y.leftPtInd_supp
    (Y := Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false])))
    (W := Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [true, false])))
  rw [hw, hct]
  exact hs

set_option maxHeartbeats 500000 in
/-- **The reading of the cut of the first letter `W` by the position of the mirror probe is separated across
different left points.** -/
theorem cellRead_cutFirst_true_sep :
    BlockSep (fun x y : S.outer.Tup (Fine.lastTwo Y.O.sort) => x 0 ≠ y 0)
      ((CRc) ((ExtCY).cutFirst ((UReal) true).pos)) := by
  have hpos := (cellUnitReal_pos Y true).1
  have hl : unitLeft ((UReal) true).pos ((ExtCY).wordObj [false]) ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ hpos) ((EActY).leftUnitor_mem _))
  have hcw : (ExtCY).cutW ((UReal) true).pos ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hl
  have hwr := (EActY).whiskerRight_mem ((ExtCY).wordObj [true, false]) hcw
  have h1 := crComp ((ExtCY).appendIso_hom_actual [true, false] [true, false])
    ((EActY).comp_mem hwr ((ExtCY).appendIso_inv_actual [true, false] [true, false]))
  have h2 := crComp hwr ((ExtCY).appendIso_inv_actual [true, false] [true, false])
  unfold ChainData.cutFirst
  rw [h1, h2]
  exact Y.cellRead_cutW_whisker_sep.conj_oneKron _ _ (crAppInv [true, false] [true, false])
    (crAppHom [true, false] [true, false]) (SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj_mul _)

set_option maxHeartbeats 650000 in
/-- **The mirror probe separates the left points** (Section 15): the blocks of the identity of its letter at pins
with different left points are orthogonal. -/
theorem mirrorCutL : Y.MirrorCutL := by
  intro x y hxy
  have hR := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY)
    ((EActY).id_mem (Detectors.Alpha.aread (AlphY).obj (Y.probeAW true)))
  have h := crComp hR ((ExtCY).cutFirst_actual (cellUnitReal_pos Y true).1)
  rw [Y.realize_probeId_cutFirst_true] at h
  have hne := pairTupEquivAt_zero_ne (cell_last_two Y) hxy
  have key := blockSep_of_fix h ?_ Y.cellRead_cutFirst_true_sep hne
  · exact key
  · have ha := cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
      (g := 𝟙 (Y.probeAW true)) ((EActY).id_mem _)
    rw [(AWY).adjoint_id] at ha
    exact ha.symm

/-- The transport of the position of the left probe is the right position of the cell. -/
theorem extHom_pos_false : ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) false).pos =
    (InducedCategory.homMk (Y.M.rightPosS Y.O (corner_one Y.O.res) Y.lastSlotR) :
      @Quiver.Hom (Chains.ReadWords.Words (jointRead Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M)
        (rightFine Y.M Y.xfer) Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
        (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
        (cpass_whole Y.O.res Y.M.DR))) _ .empty .empty) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint (𝟙 _) ≫
      (𝟙 _ ≫ Y.M.toPair.rightPosS Y.O (corner_one Y.O.res) Y.lastSlotR ≫ 𝟙 _) ≫ 𝟙 _ =
    Y.M.rightPosS Y.O (corner_one Y.O.res) Y.lastSlotR
  rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint_id]
  simp only [Category.id_comp, Category.comp_id]

/-- **The position of the left probe reads as the indicator of the right copied point at the second of the last two
slots.** -/
theorem cellRead_pos_false :
    (CRc) ((UReal) false).pos =
      Matrix.diagonal (fun τ : S.outer.Tup (Fine.lastTwo Y.O.sort) =>
        if (⟨Fine.lastTwo Y.O.sort 1, τ 1⟩ : S.outer.Pt) = ⟨true, S.charts.right.referenceClass⟩ then (1 : ℂ)
          else 0) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have e1 := Y.extHom_pos_false
  have eR := cell_pairRead_posLast Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) Y.M.flipsR
    (cell_sortR Y.M Y.O Y.lastSlotR Y.lastSlotR_spec) (outerCode_pointRight Y.xfer S.charts C finite Y.roots)
  rw [← Y.lastSlotR_spec] at eR
  unfold cellRead
  rw [e1]
  exact eR

/-- The indicator of the right copied point at the second of the last two slots. -/
abbrev rightPtInd (τ : S.outer.Tup (Fine.lastTwo Y.O.sort)) : ℂ :=
  if (⟨Fine.lastTwo Y.O.sort 1, τ 1⟩ : S.outer.Pt) = ⟨true, S.charts.right.referenceClass⟩ then 1 else 0

/-- The weight of the right copied point is supported on one second point. -/
theorem rightPtInd_supp (A B : S.outer.Tup (Fine.lastTwo Y.O.sort)) (hA : Y.rightPtInd A ≠ 0)
    (hB : Y.rightPtInd B ≠ 0) : A 1 = B 1 := by
  unfold rightPtInd at hA hB
  split_ifs at hA hB with h1 h2
  · exact eq_of_heq ((Sigma.mk.inj (h1.trans h2.symm)).2)
  all_goals simp at hA hB

/-- **The cut of the wire `W` on its left by the position of the left probe reads as the indicator of the right
copied point.** -/
theorem cellRead_unitLeft_pos_false :
    (CRc) (unitLeft ((UReal) false).pos ((ExtCY).wordObj [false])) =
      Matrix.diagonal Y.rightPtInd ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false])))
          (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false]))) ℂ) := by
  have hpa : ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) false).pos ∈
      (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
        (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
        (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite).actual := by
    rw [Y.extHom_pos_false]
    exact cellOpenedAct_posUnitCell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotR
      Y.lastSlotR_spec
  exact cellRead_lact_diag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) _ hpa
    Y.cellRead_pos_false (crWord [false])

/-- **The cut of the letter `W` behind `Wᵛ` by the position of the left probe reads through the passage past
`Wᵛ`.** -/
theorem cellRead_cutW_false :
    (CRc) ((ExtCY).cutW ((UReal) false).pos) =
      ltensorMat (S.outer.framePassage (wordCar (PBY) ((BWY) ((ExtCY).letter true))) (Fine.lastTwo Y.O.sort))
        (Matrix.diagonal Y.rightPtInd ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false])))
            (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false]))) ℂ)) := by
  have hpos := (cellUnitReal_pos Y false).1
  have hl : unitLeft ((UReal) false).pos ((ExtCY).wordObj [false]) ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ hpos) ((EActY).leftUnitor_mem _))
  have h := crWhiskerLeft (crLetterY true) hl
  have h2 := Y.cellRead_unitLeft_pos_false
  exact h.trans (congrArg (ltensorMat _) h2)

set_option maxHeartbeats 400000 in
/-- **The cut of the letter `W` behind `Wᵛ` by the position of the left probe, beside `Wᵛ W`, is separated across
different right points.** -/
theorem cellRead_cutW_whisker_sep_false :
    BlockSep (fun x y : S.outer.Tup (Fine.lastTwo Y.O.sort) => x 1 ≠ y 1)
      ((CRc) ((ExtCY).cutW ((UReal) false).pos ▷ (ExtCY).wordObj [true, false])) := by
  have hpos := (cellUnitReal_pos Y false).1
  have hl : unitLeft ((UReal) false).pos ((ExtCY).wordObj [false]) ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ hpos) ((EActY).leftUnitor_mem _))
  have hcw : (ExtCY).cutW ((UReal) false).pos ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hl
  have hw := Y.cellRead_whiskerRight_wordObj [true, false] hcw
  have hct := Y.cellRead_cutW_false
  have hs := blockSep_rtensor_ltensor_diag_snd
    (fun i => (wordCar (PBY) ((BWY) ((ExtCY).letter true))).pass (Fine.lastTwo Y.O.sort i))
    ((wordCar (PBY) ((BWY) ((ExtCY).letter true))).magic _) ((wordCar (PBY) ((BWY) ((ExtCY).letter true))).magic _)
    (framePassage_magic_lastTwo (cell_last_two Y) _) (framePassage_slots_commute (cell_last_two Y) _)
    Y.rightPtInd Y.rightPtInd_supp
    (Y := Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [false])))
    (W := Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [true, false])))
  rw [hw, hct]
  exact hs

set_option maxHeartbeats 500000 in
/-- **The reading of the cut of the first letter `W` by the position of the left probe is separated across different
right points.** -/
theorem cellRead_cutFirst_false_sep :
    BlockSep (fun x y : S.outer.Tup (Fine.lastTwo Y.O.sort) => x 1 ≠ y 1)
      ((CRc) ((ExtCY).cutFirst ((UReal) false).pos)) := by
  have hpos := (cellUnitReal_pos Y false).1
  have hl : unitLeft ((UReal) false).pos ((ExtCY).wordObj [false]) ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ hpos) ((EActY).leftUnitor_mem _))
  have hcw : (ExtCY).cutW ((UReal) false).pos ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hl
  have hwr := (EActY).whiskerRight_mem ((ExtCY).wordObj [true, false]) hcw
  have h1 := crComp ((ExtCY).appendIso_hom_actual [true, false] [true, false])
    ((EActY).comp_mem hwr ((ExtCY).appendIso_inv_actual [true, false] [true, false]))
  have h2 := crComp hwr ((ExtCY).appendIso_inv_actual [true, false] [true, false])
  unfold ChainData.cutFirst
  rw [h1, h2]
  exact Y.cellRead_cutW_whisker_sep_false.conj_oneKron _ _ (crAppInv [true, false] [true, false])
    (crAppHom [true, false] [true, false]) (SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj_mul _)

set_option maxHeartbeats 650000 in
/-- **The left probe separates the right points** (Section 15): the blocks of the identity of its letter at pins
with different right points are orthogonal. -/
theorem leftCutR : Y.LeftCutR := by
  intro x y hxy
  have hR := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY)
    ((EActY).id_mem (Detectors.Alpha.aread (AlphY).obj (Y.probeAW false)))
  have h := crComp hR ((ExtCY).cutFirst_actual (cellUnitReal_pos Y false).1)
  rw [Y.realize_probeId_cutFirst_false] at h
  have hne := pairTupEquivAt_one_ne (cell_last_two Y) hxy
  have key := blockSep_of_fix h ?_ Y.cellRead_cutFirst_false_sep hne
  · exact key
  · have ha := cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
      (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) (g := 𝟙 (Y.probeAW false)) ((EActY).id_mem _)
    rw [(AWY).adjoint_id] at ha
    exact ha.symm

/-- **The blocks of the identity of the host letters `P_t P_f` are pin cuts** (Lemmas 15.16 and 15.17). -/
theorem hostPinCuts : PinCuts (Y.cellIdBlock Y.jHostLetters) :=
  Y.cell_host_pin_cuts Y.mirrorCutL Y.leftCutR

end RNatCell

end SymPlGH.Evaluation.Odd.Record
