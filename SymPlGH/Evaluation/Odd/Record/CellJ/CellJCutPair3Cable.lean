module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutPair3Keep
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMulPinRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# `r_(J,C)` on the cut range is the cable of the passages of the word through the realization of the
probes (Lemma 15.17)

Lemma 15.17
(the passage of a word through a word is the cable of the passages through its letters), Section 15 (the realization
of a word inside the word of its realization list).

* `pairCross_cable_of_relates`: a crossing of a pair, carried by a map `ι` to the cable of the pair, followed by a map
  `j` that carries the cable of the pair to a cable `HC` after a projection, is carried by `ι ≫ j` to `HC`;
* `RNatCell.realize_probeConjPair3`, `RNatCell.pairReadAll_probeConjPair3`: `r_(J,C)` reads at the cell as its
  conjugate on the wire twins;
* `RNatCell.jCutPair3_hostCable`: **after the cut range on the passing pair, `r_(J,C)` followed by the realization of
  the word of the two probes in the word of its realization list is that realization followed by the cut cable of the
  passages of the word of the code through the letters of the list** (`hostCable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- **A crossing carried to the cable of a pair, transported along a map carrying that cable to another cable**
(Lemma 15.17). -/
theorem pairCross_cable_of_relates {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A W W' : 𝒞} (R : A ⊗ A ⟶ A ⊗ A)
    (ι : A ⟶ W) (j : W ⟶ W') (H : A ⊗ W ⟶ W ⊗ A) (Sw : A ⊗ A ⟶ A ⊗ A) (hrel : (A ◁ ι) ≫ H = Sw ≫ (ι ▷ A))
    (P3 : (A ⊗ A) ⊗ A ⟶ A ⊗ (A ⊗ A))
    (hX : (R ▷ A) ≫ P3 = (R ▷ A) ≫ ((α_ A A A).hom ≫ (A ◁ Sw) ≫ (α_ A A A).inv ≫ (Sw ▷ A) ≫ (α_ A A A).hom))
    (HC : (A ⊗ A) ⊗ W' ⟶ W' ⊗ (A ⊗ A))
    (hHC : ((A ⊗ A) ◁ j) ≫ HC =
      (R ▷ W) ≫ ((α_ A A W).hom ≫ (A ◁ H) ≫ (α_ A W A).inv ≫ (H ▷ A) ≫ (α_ W A A).hom) ≫ (j ▷ (A ⊗ A)))
    (hRR : R ≫ R = R) :
    (R ▷ A) ≫ P3 ≫ ((ι ≫ j) ▷ (A ⊗ A)) = (R ▷ A) ≫ ((A ⊗ A) ◁ (ι ≫ j)) ≫ HC := by
  have hpc := pairCable_restrict ι H Sw hrel
  have e1 : (R ▷ A) ≫ ((A ⊗ A) ◁ ι) ≫ (R ▷ W) = (R ▷ A) ≫ ((A ⊗ A) ◁ ι) := by
    rw [whisker_exchange, ← Category.assoc, ← comp_whiskerRight, hRR]
  calc (R ▷ A) ≫ P3 ≫ ((ι ≫ j) ▷ (A ⊗ A))
      = ((R ▷ A) ≫ P3) ≫ (ι ▷ (A ⊗ A)) ≫ (j ▷ (A ⊗ A)) := by
        rw [comp_whiskerRight, Category.assoc]
    _ = (R ▷ A) ≫ (((α_ A A A).hom ≫ (A ◁ Sw) ≫ (α_ A A A).inv ≫ (Sw ▷ A) ≫ (α_ A A A).hom) ≫
          (ι ▷ (A ⊗ A))) ≫ (j ▷ (A ⊗ A)) := by
        rw [hX]; simp only [Category.assoc]
    _ = (R ▷ A) ≫ (((A ⊗ A) ◁ ι) ≫ (α_ A A W).hom ≫ (A ◁ H) ≫ (α_ A W A).inv ≫ (H ▷ A) ≫
          (α_ W A A).hom) ≫ (j ▷ (A ⊗ A)) := by
        rw [hpc]
    _ = ((R ▷ A) ≫ ((A ⊗ A) ◁ ι) ≫ (R ▷ W)) ≫
          ((α_ A A W).hom ≫ (A ◁ H) ≫ (α_ A W A).inv ≫ (H ▷ A) ≫ (α_ W A A).hom) ≫ (j ▷ (A ⊗ A)) := by
        rw [e1]; simp only [Category.assoc]
    _ = (R ▷ A) ≫ ((A ⊗ A) ◁ (ι ≫ j)) ≫ HC := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hHC]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.CERY_kY Notation.HvY Notation.JCabY
  Notation.JCRY Notation.JCMY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.CoY Notation.Pair3Y
  Notation.PLY_PWY_etc Notation.T0Y_2 Notation.HWCY Notation.QPY_2

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hE : Y.JCutWireNat Dm)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **After the cut range on the passing pair, `r_(J,C)` followed by the realization of the word of the two probes is
the realization followed by the cut cable of the passages of the word of the code** (Section 15), at
the cell, from the readings at a fine cut. -/
theorem jCutPair3_hostCable (c : FineCut Y.d.conjMirror) (hv : HvY) :
    ((JCRY Dm) ▷ (PLY)) ≫ (Pair3Y) ≫ ((hostWireIncl Y probeLetters).hom ▷ Detectors.Alpha.aread (LObjY) Y.jWord) =
      ((JCRY Dm) ▷ (PLY)) ≫ (Detectors.Alpha.aread (LObjY) Y.jWord ◁ (hostWireIncl Y probeLetters).hom) ≫
        (hostCable Y (Y.jCutLetterPasses Dm n h hE) ((AlphY).rword probeLetters)).hom := by
  have hRR := h.2.1.idem
  have hr := Y.jCutRange_comp_range Dm c hv
  have hRT0 := cJRange_comp_cellT0 Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hRT : (JCRY Dm) ≫ (T0Y) = (JCRY Dm) :=
    (congrArg (· ≫ (T0Y)) hr.symm).trans ((Category.assoc _ _ _).trans ((congrArg ((JCRY Dm) ≫ ·) hRT0).trans hr))
  have hP3 := cellJPair3_eq_wireCross Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hrel := cellHostWireCable_relates Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hX : ((JCRY Dm) ▷ (PLY)) ≫ (Pair3Y) = ((JCRY Dm) ▷ (PLY)) ≫ ((α_ (PLY) (PLY) (PLY)).hom ≫
      ((PLY) ◁ (HWCY)) ≫ (α_ (PLY) (PLY) (PLY)).inv ≫ ((HWCY) ▷ (PLY)) ≫ (α_ (PLY) (PLY) (PLY)).hom) :=
    (congrArg (((JCRY Dm) ▷ (PLY)) ≫ ·) hP3.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ (PLY)) hRT))))
  have hcab := Detectors.Alpha.cablePassage_tensorLeft_map (D := ExtCY) (fun b => QPY b) (fun b => QPY b)
    ((AlphY).rword probeLetters)
  have hp : (Y.jCutLetterPasses Dm n h hE).pass = fun b => (QPY b).tensorLeft (QPY b) := rfl
  have hcab' := (congrArg (fun p => ((ExtCY).cablePassage p ((AlphY).rword probeLetters)).map) hp).trans hcab
  have he : (Y.jCutCode Dm n h).e.hom = (JCRY Dm) := Eq.refl (JCRY Dm)
  have hHC0 := hostCable_hom_of_idem Y (Y.jCutLetterPasses Dm n h hE) (Y.jCutCode Dm n h).e_idem
    ((AlphY).rword probeLetters)
  have hHC := hHC0.trans (congrArg₂ (fun x z => (x ▷ (ExtCY).wordObj ((AlphY).rword probeLetters)) ≫ z ≫
    (wireListIncl Y ((AlphY).rword probeLetters) ▷ Detectors.Alpha.aread (LObjY) Y.jWord)) he hcab')
  exact pairCross_cable_of_relates (JCRY Dm) (rWY) (wireListIncl Y ((AlphY).rword probeLetters)) (CabQY).map (HWCY)
    hrel (Pair3Y) hX (hostCable Y (Y.jCutLetterPasses Dm n h hE) ((AlphY).rword probeLetters)).hom hHC hRR

end RNatCell

end SymPlGH.Evaluation.Odd.Record
