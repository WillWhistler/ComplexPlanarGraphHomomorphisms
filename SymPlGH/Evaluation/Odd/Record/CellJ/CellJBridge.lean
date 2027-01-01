module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCutBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison code of the cell with its letter passages and its anchored range (Lemma 15.17)

Lemma 15.17 (the codes of the cell are the anchored ranges on the total-zero lifts, and their
passages through the letters are those of the lifts; the passages of a code through `W` and `Wᵛ`: unitary, actual,
keeping the projection, passing the product and flipping the unit, the passage through `Wᵛ` the genuine mate of the
passage through `W`), Lemma 15.17 (`J` is a range in `X_t ⊗ X_f`).

At the cell of a support pair (`RNatCell`), on the word `(P_R P_L)(P_R P_L)` of the comparison code:

* `jLetterPass`, `jLetterPasses`: **the passages of the word through `W` and `Wᵛ`** (`LetterPasses`), the cable of the
  chains of the two probes, natural for the range `J′`, the product and the unit;
* `jSortCodeOf`: the comparison code as a code of the cell with these passages;
* `jLiftIncl`, `jLiftProj`, `jRange`: the inclusion `j` of `X_t ⊗ X_f` into the two host letters, the range `J′`
  carried to the word of the two total-zero lifts, `e_w = j J′ jᴴ`, natural for the passages of the lift word, and its
  range `k : R → X_t ⊗ X_f`;
* `jAnchor`, `jAnchor_range`, `jAnchor_iso`, `jSortPass_bridge`: **the anchored range `ι = k j ι_c` of the comparison
  code in the word of its realization list**, with `ιᴴ ι = Π` and `ι ιᴴ = 1`, and the passage of the code through each
  letter, cut by `Π`, the passage of the range carried along `ι`: the data of the bridge of the comparison code to the
  word of the two total-zero lifts (`.inr true`, `.inr false`).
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
  SymPlGH.Evaluation.Odd.Detectors

section Absorb

variable {C₀ : Type*} [Category C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀] [MonoidalPreadditive C₀]
  [MonoidalLinear ℂ C₀] (dg : MonoidalDagger C₀)

/-- An endomorphism conjugated by an isometry is absorbed by the range projection of the isometry on the left. -/
theorem conj_absorb_left {A U : C₀} (i : A ⟶ U) (hi : i ≫ dg.adjoint i = 𝟙 A) (Z : A ⟶ A) :
    dg.adjoint i ≫ i ≫ (dg.adjoint i ≫ Z ≫ i) = dg.adjoint i ≫ Z ≫ i := by
  rw [← Category.assoc i, hi, Category.id_comp]

end Absorb

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY

/-! ### The passages of the word of the comparison code through the letters -/

/-- **The passage of the word of two host letters through a letter** (Lemma 15.17): `(P_R P_L)(P_R P_L)` passed factor
after factor by the chains of the two probes. -/
def jLetterPass (c : Bool) :
    Passage (EDagY) (Detectors.Alpha.aread (LObjY) Y.jWord) ((ExtCY).letter c) :=
  (QPY c).tensorLeft (QPY c)

/-- **The passage of the word of the comparison code through each letter is actual.** -/
theorem jLetterPass_actual (c : Bool) : (Y.jLetterPass c).map ∈ (EActY).actual := by
  have h := cellProbe_letterActual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  exact ChainData.tensorLeft_actual (ChainData.tensorLeft_actual (h true c) (h false c))
    (ChainData.tensorLeft_actual (h true c) (h false c))

/-- **The passage of the word of the comparison code through `Wᵛ` is the genuine mate of the passage through `W`.** -/
theorem jLetterPass_mate : CupPasses (ExtCY).cup (Y.jLetterPass false) (Y.jLetterPass true) := by
  have h := fun k => (Alpha.side_laws (ExtCY) k).mate
  exact Fine.cupPasses_tensorLeft (Fine.cupPasses_tensorLeft (h true) (h false))
    (Fine.cupPasses_tensorLeft (h true) (h false))

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

/-- **The passage of the word of the comparison code keeps the range `J′`.** -/
theorem jLetterPass_natE (c : Bool) : ObjNatural (Y.jLetterPass c) (Y.jLetterPass c) (Y.jCode c₀ n h).e.hom :=
  cJRange_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c

set_option maxRecDepth 8000 in
/-- **The passage of the word of the comparison code passes its product before scaling**, passing the two factors in
turn. -/
theorem jLetterPass_natMul (c : Bool) :
    ObjNatural ((Y.jLetterPass c).tensorLeft (Y.jLetterPass c)) (Y.jLetterPass c) (Y.jMul₀ c₀ n h).hom := by
  rw [Y.jMul₀_hom c₀ n h]
  have hR := cJRange_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c
  have hM := cJMulRaw_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c
  exact (ObjNatural.tensor hR hR).comp (hM.comp hR)

set_option maxRecDepth 8000 in
/-- **The passage of the word of the comparison code flips its unit before scaling.** -/
theorem jLetterPass_unitFlip (c : Bool) :
    ObjNatural (Passage.ofUnit ((ExtCY).letter c)) (Y.jLetterPass c) (Y.jUnit₀ c₀ n h).hom := by
  rw [Y.jUnit₀_hom c₀ n h]
  have hu := cellJHostUnit_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c
  exact (ObjNatural.leftUnitor_inv (Passage.ofUnit ((ExtCY).letter c))).comp (ObjNatural.tensor hu hu)

/-- **The passages of the word of the comparison code through `W` and `Wᵛ`** (Lemma 15.17), with the range `J′` as
the projection of the passages. -/
def jLetterPasses :
    LetterPasses (AlphY) Y.jWord (Y.jCode c₀ n h).e.hom (Y.jCode c₀ n h).e.hom (Y.jMul₀ c₀ n h).hom
      (Y.jUnit₀ c₀ n h).hom where
  pass := Y.jLetterPass
  pass_actual := Y.jLetterPass_actual
  natE := Y.jLetterPass_natE c₀ n h
  natPi := Y.jLetterPass_natE c₀ n h
  natMul := Y.jLetterPass_natMul c₀ n h
  natUnit c := (Y.jLetterPass_unitFlip c₀ n h c).trans (Category.assoc _ _ _)
  mate := Y.jLetterPass_mate

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

/-- **The comparison code as a code of the cell with the passages of its word** (Lemma 15.17). -/
def jSortCodeOf (Hd : CellLetterData Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h)) : CellSortCode Y :=
  Y.jSortCode c₀ n h hs (Y.jLetterPasses c₀ n h) Hd

/-! ### The anchored range of the comparison code -/

open scoped Notation.JRgYY Notation.InclIso

/-- **The range `J′` carried to the word of the two total-zero lifts**, `e_w = j J′ jᴴ`. -/
def jLiftProj : (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range ⟶
    (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range :=
  (InclY) ≫ (JRgY) ≫ (EDagY).adjoint (InclY)

/-- The total-zero projection fixes `J′` on the left. -/
theorem jW_pdd' : (EDagY).adjoint (InclY) ≫ (InclY) ≫ (JRgY) = (JRgY) :=
  conj_absorb_left (EDagY) (InclY) (InclIso) (JRgYY)

/-- The projection of the comparison lift is actual. -/
theorem jLiftProj_actual : Y.jLiftProj ∈ (EActY).actual :=
  (EActY).comp_mem (cellJIncl_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)
    ((EActY).comp_mem (cJRange_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)
      ((EActY).adjoint_mem (cellJIncl_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)))

set_option maxHeartbeats 281000 in
/-- The projection of the comparison lift is idempotent. -/
theorem jLiftProj_idem (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n) :
    Y.jLiftProj ≫ Y.jLiftProj = Y.jLiftProj :=
  compressProj_idem _ _ (cJRange_idem_cell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀
    (cellJLambda_reads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
      h.1)
    (cellJLambda_coord Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c₀)) Y.jW_pdd'

/-- The projection of the comparison lift is self-adjoint. -/
theorem jLiftProj_adjoint (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n) :
    (EDagY).adjoint Y.jLiftProj = Y.jLiftProj :=
  compressProj_adjoint _ _ (cJRange_adjoint_cell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀
    (cellJLambda_reads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
      h.1)
    (cellJLambda_coord Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c₀))

/-- **The inclusion of the lift word into the word of the comparison code is natural** from the passage of the lift
word to the passage of the word of the code. -/
theorem jLiftIncl_objNatural (β : Bool) : ObjNatural (Y.gradeLiftPass β) (Y.jLetterPass β) (InclY) :=
  ObjNatural.congr (Structure.tensorLeft_maps_congr (Y.codeLetters_inl_map (.inr true) β).symm
      (Y.codeLetters_inl_map (.inr false) β).symm) rfl
    (cellJIncl_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos β)

/-- **The anchored range of the comparison code on the lift word**: the range `R` of `e_w`, with its isometry `k`. -/
abbrev jRange (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n) :=
  ReadWords.extSplit (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) Y.jLiftProj Y.jLiftProj_actual
    (Y.jLiftProj_idem c₀ n h) (Y.jLiftProj_adjoint c₀ n h)

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (Hd : CellLetterData Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h))

/-- **The inclusion of the lift word into the word of the comparison code.** -/
def jLiftInclW : (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range ⟶
    Detectors.Alpha.aread (AlphY).obj (Y.jSortCodeOf c₀ n h hs Hd).U :=
  InclY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
