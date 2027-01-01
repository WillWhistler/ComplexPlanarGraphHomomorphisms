module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeInputsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCore
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison codes of every cell on the cut range, with their bridges, lift data and B2 (Lemma 15.17)

Lemma 15.17 (the comparison code `J = (D ⊗ D) J′` on the pair of host letters, its unit
`ι ⊗ ι`), Lemma 15.17 (the codes of the cell are the anchored ranges on the total-zero lifts),
Lemma 15.16 (B2 at the passages of a code with a cut unit).

* `jCutUnit₀_eq`, `cutState_jCutUnit₀`, `jCutUnit₀_gram`: the unit `ι ⊗ ι` on the cut range is the product of two
  units of the host, it factors and has a nonzero scalar Gram; `conjLift_jCutSortPass`: so the lifts carry the
  slot-conjugate classes of the passages of the code on the cut range;
* `jCutComp`, `jCutIncl_*`, `jCutBridge`, `jCutLiftData`: **the comparison codes of the cell on the cut range**, the
  inclusion of the lift word into their word, and the bridge and the lift data it gives;
* `JCutCompData`: a choice of the laws of the code on the cut range at a cell (end-cut map, grades, laws, the end cut
  natural for the wires, the scale in the field, the crossing of the lift word fixing the carried product);
  `jCutCompEvery` with `jCutCompEveryBridge`,
  `jCutCompEvery_conjLiftNatural`, `jCutCompEvery_selfPassMul`: **the comparison codes at every cell from such a choice
  at every cell**, bridged, with B2, passing their own words multiplicatively.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.FullCY Notation.EDagY Notation.InclY
  Notation.InclIso Notation.InclAct Notation.RY Notation.CoY Notation.JCRY Notation.PLL_2 Notation.UGY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- The unscaled unit on the cut range is the product of two units of the host on the probe letters. -/
theorem jCutUnit₀_eq :
    Y.jCutUnit₀ Dm n h = (λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) :=
  InducedCategory.hom_ext (Y.jCutUnit₀_hom Dm n h)

/-- **The unscaled unit `ι ⊗ ι` on the cut range factors** (Section 15). -/
theorem cutState_jCutUnit₀ : CutState (Y := Y) (Y.jCutUnit₀ Dm n h) := by
  rw [jCutUnit₀_eq Y Dm n h]
  exact cutState_hostLetterUnit.tensor cutState_hostLetterUnit

set_option maxHeartbeats 1366000 in
/-- **The unit `ι ⊗ ι` on the cut range has a nonzero scalar Gram** (Section 15). -/
theorem jCutUnit₀_gram :
    ∃ z : ℂ, z ≠ 0 ∧ (Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (Y.jCutUnit₀ Dm n h).hom = z • 𝟙 _ := by
  have hQ : (ExtCY).Q.unit ≫ (EDagY).adjoint (ExtCY).Q.unit = (cellVacSupport Y.M true : ℂ) • 𝟙 _ := UGY true
  have hP : (ExtCY).P.unit ≫ (EDagY).adjoint (ExtCY).P.unit = (cellVacSupport Y.M false : ℂ) • 𝟙 _ := UGY false
  have he := RangeFrobenius.tensorState_gram (EDagY) _ _ hQ hP
  have hz : ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (cellVacSupport_pos Y.M true).ne')
      (Nat.cast_ne_zero.2 (cellVacSupport_pos Y.M false).ne')
  refine ⟨_, mul_ne_zero hz hz, ?_⟩
  rw [Y.jCutUnit₀_hom Dm n h]
  exact RangeFrobenius.tensorState_gram (EDagY) _ _ he he

/-- **B2 at the passages of the code on the cut range** (Section 15): the lifts carry the slot-conjugate
classes of its realized passages. -/
theorem conjLift_jCutSortPass
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (Pw : LetterPasses (AlphY) Y.jWord (Y.jCutCode Dm n h).e.hom (Y.jCutCode Dm n h).e.hom (Y.jCutMul₀ Dm n h).hom
      (Y.jCutUnit₀ Dm n h).hom)
    (Hd : CellLetterData Y (Y.jCutWordCode Dm n h hs) Pw) (hper : 2 < period) (b : Bool) :
    ConjLiftForm (Y := Y) ((Y.sortRealized (Y.jCutSortCode Dm n h hs Pw Hd) hper).pass b) := by
  obtain ⟨z, hz, hg⟩ := Y.jCutUnit₀_gram Dm n h
  exact conjLift_sortPass_of_cut (Y.jCutSortCode Dm n h hs Pw Hd) hper (Y.cutState_jCutUnit₀ Dm n h) hz hg b

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm)

/-- **The comparison codes of the cell on the cut range** (Lemma 15.17): the code on the cut range at each of the
two fused letters. -/
def jCutComp : Fin 2 → CellSortCode Y := fun _ => Y.jCutSortCodeOld Dm n h hs hE

/-- The inclusion of the word of the two total-zero lifts into the word of the code on the cut range. -/
abbrev jCutIncl : Y.liftPairWord (.inr true) (.inr false) ⟶
    Detectors.Alpha.aread (AlphY).obj (Y.jCutSortCodeOld Dm n h hs hE).U :=
  Y.jCutLiftInclW Dm n h hs hE

/-- **The inclusion is an isometry**: `j jᴴ = 1`. -/
theorem jCutIncl_iso : Y.jCutIncl Dm n h hs hE ≫ (EDagY).adjoint (Y.jCutIncl Dm n h hs hE) = 𝟙 _ := InclIso

/-- **The inclusion is actual.** -/
theorem jCutIncl_actual : Y.jCutIncl Dm n h hs hE ∈ (EActY).actual := InclAct

set_option maxRecDepth 8000 in
/-- **The cut range lies under the range of the inclusion**, on the right: `e jᴴ j = e`. -/
theorem jCutIncl_e_left :
    (Y.jCutSortCodeOld Dm n h hs hE).e.hom ≫ (EDagY).adjoint (Y.jCutIncl Dm n h hs hE) ≫ Y.jCutIncl Dm n h hs hE =
      (Y.jCutSortCodeOld Dm n h hs hE).e.hom :=
  Y.jCutRange_pdd Dm

set_option maxRecDepth 8000 in
/-- **The cut range lies under the range of the inclusion**, on the left: `jᴴ j e = e`. -/
theorem jCutIncl_e_right :
    (EDagY).adjoint (Y.jCutIncl Dm n h hs hE) ≫ Y.jCutIncl Dm n h hs hE ≫ (Y.jCutSortCodeOld Dm n h hs hE).e.hom =
      (Y.jCutSortCodeOld Dm n h hs hE).e.hom :=
  Y.jCutRange_pdd' Dm

/-- **The inclusion intertwines the passages of the word of the lifts with the passages of the code on the cut
range** through each letter. -/
theorem jCutIncl_natural (β : Bool) :
    ObjNatural (((Y.cellCodeFamily).pairLetters (.inr true) (.inr false)) (.inl β))
      ((Y.jCutSortCodeOld Dm n h hs hE).Pw.pass β) (Y.jCutIncl Dm n h hs hE) :=
  Y.jLiftIncl_objNatural β

/-- **The lifts carry the slot-conjugate classes of the passages of the comparison codes on the cut range**
(Section 15). -/
theorem jCutComp_conjLift (hper : 2 < period) (j : Fin 2) (b : Bool) :
    ConjLiftForm (Y := Y) ((Y.sortRealized (Y.jCutComp Dm n h hs hE j) hper).pass b) :=
  Y.conjLift_jCutSortPass Dm n h hs (Y.jCutLetterPasses Dm n h hE) (Y.jCutLetterData Dm n h hs hE) hper b

/-- **The bridge of the code on the cut range to the word of the two total-zero lifts** (Lemma 15.17). -/
def jCutBridge : Y.CellSortBridge (Y.jCutSortCodeOld Dm n h hs hE) :=
  CellSortBridge.ofIncl Y (Y.jCutSortCodeOld Dm n h hs hE) (.inr true) (.inr false) (Y.jCutIncl Dm n h hs hE)
    (Y.jCutIncl_iso Dm n h hs hE) (Y.jCutIncl_actual Dm n h hs hE) (Y.jCutIncl_e_left Dm n h hs hE)
    (Y.jCutIncl_e_right Dm n h hs hE) (Y.jCutIncl_natural Dm n h hs hE)

/-- **The lift data of the code on the cut range** (Lemma 15.17). -/
def jCutLiftData : Y.CellLiftData (Y.jCutSortCodeOld Dm n h hs hE) :=
  CellLiftData.ofIncl Y (Y.jCutSortCodeOld Dm n h hs hE) (.inr true) (.inr false) (Y.jCutIncl Dm n h hs hE)
    (Y.jCutIncl_iso Dm n h hs hE) (Y.jCutIncl_actual Dm n h hs hE) (Y.jCutIncl_e_left Dm n h hs hE)
    (Y.jCutIncl_e_right Dm n h hs hE) (Y.jCutIncl_natural Dm n h hs hE)

end RNatCell

set_option maxHeartbeats 1000000 in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **A choice of the laws of the comparison code on the cut range at a cell** (for Lemma 15.17): an end-cut
map of the host letter, a number of grades with the laws of the code on the cut range, the end cut natural for the
passages of the wires, the scale of the product the value of a nonzero element of the field, and the crossing of the
lift word fixing the carried product. -/
structure RNatCell.JCutCompData {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite) : Type 1 where
  /-- The end-cut map of the host letter. -/
  Dm : (cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).Q.obj ⊗ (cellExt Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).P.obj ⟶
    (cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).Q.obj ⊗ (cellExt Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).P.obj
  /-- The number of grades. -/
  n : ℕ
  /-- The laws of the code on the cut range. -/
  h : Y.JCutCodeLaws Dm n
  /-- The end cut is natural for the passages of the wires. -/
  hE : Y.JCutWireNat Dm
  /-- The scale of the product is the value of a nonzero element of the field. -/
  hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n
  /-- The crossing of the lift word fixes the carried product of the code on the cut range. -/
  comm : Y.JCutLiftComm Dm n h hs hE

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

/-- **The comparison codes of the cell from a choice of the laws on the cut range.** -/
def JCutCompData.comp (J : Y.JCutCompData) : Fin 2 → CellSortCode Y := Y.jCutComp J.Dm J.n J.h J.hs J.hE

/-- **The bridges of the comparison codes of the cell on the cut range.** -/
def JCutCompData.bridge (J : Y.JCutCompData) (j : Fin 2) : Y.CellSortBridge (J.comp j) :=
  Y.jCutBridge J.Dm J.n J.h J.hs J.hE

/-- **The lift data of the comparison codes of the cell on the cut range.** -/
def JCutCompData.liftData (J : Y.JCutCompData) (j : Fin 2) : Y.CellLiftData (J.comp j) :=
  Y.jCutLiftData J.Dm J.n J.h J.hs J.hE

/-- **The lifts carry the slot-conjugate classes of the passages of the comparison codes on the cut range.** -/
theorem JCutCompData.conj_lift (J : Y.JCutCompData) (hper : 2 < period) (j : Fin 2) (b : Bool) :
    ConjLiftForm (Y := Y) ((Y.sortRealized (J.comp j) hper).pass b) :=
  Y.jCutComp_conjLift J.Dm J.n J.h J.hs J.hE hper j b

end RNatCell

/-- **The comparison codes on the cut range at every cell** from a choice of their laws at every cell. -/
def jCutCompEvery
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Fin 2 → RNatCell.CellSortCode cell :=
  fun C hs finite roots pair _ _ S cell => (hJ C hs finite roots pair S cell).comp

/-- **The bridges of the comparison codes on the cut range at every cell.** -/
def jCutCompEveryBridge
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData)
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) (j : Fin 2) :
    cell.CellSortBridge (jCutCompEvery hJ C hs finite roots pair S cell j) :=
  (hJ C hs finite roots pair S cell).bridge j

/-- **The lifts carry the slot-conjugate classes of the passages of the comparison codes on the cut range at every
cell** (for Lemma 15.17). -/
theorem jCutCompEvery_conjLift
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData)
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (j : Fin 2) (b : Bool) :
    RNatCell.ConjLiftForm (Y := cell)
      ((cell.sortRealized (jCutCompEvery hJ C hs finite roots pair S cell j) (two_lt_two_pow_of_one_lt hs)).pass b) :=
  have e : jCutCompEvery hJ C hs finite roots pair S cell = (hJ C hs finite roots pair S cell).comp := rfl
  e ▸ (hJ C hs finite roots pair S cell).conj_lift (two_lt_two_pow_of_one_lt hs) j b

/-- **The lifts carry the slot-conjugate classes of the passages of the comparison codes on the cut range at every
cell**, in the form of the parts of the codes (for Lemma 15.17). -/
theorem jCutCompEvery_conjLiftNatural
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData)
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (j : Fin 2) (b : Bool) :
    cell.ConjLiftNatural
      ((cell.sortRealized (jCutCompEvery hJ C hs finite roots pair S cell j) (two_lt_two_pow hs)).pass b) :=
  jCutCompEvery_conjLift hJ C hs finite roots pair S cell j b

/-- **The comparison codes on the cut range at every cell pass their own words multiplicatively**
(for Lemma 15.17): the crossing of the lift word fixes the carried product at every choice of the laws. -/
theorem jCutCompEvery_selfPassMul
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData)
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (j : Fin 2) : (jCutCompEvery hJ C hs finite roots pair S cell j).SelfPassMul :=
  cell.jCutSortCode_selfPassMul_of (hJ C hs finite roots pair S cell).Dm (hJ C hs finite roots pair S cell).n
    (hJ C hs finite roots pair S cell).h (hJ C hs finite roots pair S cell).hs (hJ C hs finite roots pair S cell).hE
    (hJ C hs finite roots pair S cell).comm

end SymPlGH.Evaluation.Odd.Record
