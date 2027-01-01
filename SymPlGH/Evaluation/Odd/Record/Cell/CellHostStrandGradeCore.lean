module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneGradeE
public import SymPlGH.Paper.Section15CutsTestCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported passage of the word of the total-zero lifts of a position pair through the test of a side, on the
range of the total-zero lifts (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17, at the strand of the test of a side: the total-zero lift `P_DD` of the shore of the side
(`copyTestLift`) is the lift of that shore in the joint family of the lifts of the codes and the vacuum lifts.

* `testGrade_word`: the passage of `P_DD` through the grade word carried to `d` is its crossing through the squares
  of the probes of `d`;
* `testGrade_realize`, `testGrade_adj`: the realized carried strand of the test through the grade word carried to
  `d`, and its adjoint;
* `testGrade_core`: **after the transported range of the total-zero lifts of `d` beside the range of `P_DD`, the
  transported pair passage at `d` through the word of the test is the transported adjoint of the carried strand of
  the test through the word of the grade code carried to `d`**.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open scoped Kronecker

section Algebra

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞}

/-- The realization of a passage conjugated by an isometry `j` into a word, beside the realization of a second word:
`j` moves into the realizations. -/
theorem conj_realize_tensor {R A' A B' B W W' : 𝒞} (j : R ⟶ A') (a : A' ⟶ A) (bb : B' ⟶ B) (I : A ⊗ B ⟶ W)
    (I' : B ⊗ A ⟶ W') (Wm : R ⊗ B' ⟶ B' ⊗ R) :
    d.adjoint ((a ⊗ₘ bb) ≫ I) ≫ ((d.adjoint j ▷ B') ≫ Wm ≫ (B' ◁ j)) ≫ ((bb ⊗ₘ a) ≫ I') =
      d.adjoint (((j ≫ a) ⊗ₘ bb) ≫ I) ≫ Wm ≫ ((bb ⊗ₘ (j ≫ a)) ≫ I') := by
  simp only [adjoint_comp', SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- A cut equation continued by an equation of its right side, and its rewritten cut. -/
theorem cut_trans {A B : 𝒞} {R : A ⟶ A} {X X₁ X₂ Z : A ⟶ B} (h : R ≫ X = R ≫ X₁) (k : X₁ = X₂) (e : X₂ = Z) :
    R ≫ X = R ≫ Z := by
  rw [h, k, e]

/-- A cut equation with its cut replaced by an equal map. -/
theorem cut_congr {A B : 𝒞} {R R' : A ⟶ A} {X Z : A ⟶ B} (e : R = R') (h : R ≫ X = R ≫ Z) :
    R' ≫ X = R' ≫ Z := by
  rw [← e]
  exact h

end Algebra

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY_2
without_info_trees
open scoped Notation.EDagY
without_info_trees
open scoped Notation.EActY
without_info_trees
open scoped Notation.AlphY
without_info_trees
open scoped Notation.RngY
without_info_trees
open scoped Notation.LObjY
without_info_trees
open scoped Notation.RY
without_info_trees
open scoped Notation.EWY
without_info_trees
open scoped Notation.YB
without_info_trees
open scoped Notation.PcY
without_info_trees
open scoped Notation.passcY
without_info_trees
open scoped Notation.BBY
without_info_trees
open scoped Notation.UC
without_info_trees
open scoped Notation.WC
without_info_trees
open scoped Notation.FmY
without_info_trees
open scoped Notation.c0Y
without_info_trees
open scoped Notation.ExtF
without_info_trees
open scoped Notation.hLY
without_info_trees
open scoped Notation.hWY
without_info_trees
open scoped Notation.TC
without_info_trees
open scoped Notation.uLY
without_info_trees
open scoped Notation.WTF
without_info_trees
open scoped Notation.ActF
without_info_trees
open scoped Notation.SidesF
without_info_trees
open scoped Notation.FRealF
without_info_trees
open scoped Notation.LiftF
without_info_trees
open scoped Notation.VacF
without_info_trees
open scoped Notation.BothF
without_info_trees
open scoped Notation.FB
without_info_trees
without_info_trees
open scoped Notation.ZC
without_info_trees
open scoped Notation.WL
without_info_trees
open scoped Notation.TL
without_info_trees
open scoped Notation.CBaseY
without_info_trees
open scoped Notation.CTY
without_info_trees
open scoped Notation.FExtY
without_info_trees
open scoped Notation.FSidesY
without_info_trees
open scoped Notation.FUnitY
without_info_trees
open scoped Notation.FVacY
without_info_trees
open scoped Notation.FRngY
without_info_trees
open scoped Notation.FAlphY
without_info_trees
open scoped Notation.FObjY
without_info_trees
open scoped Notation.FFixY
without_info_trees
open scoped Notation.FHutY
without_info_trees
open scoped Notation.FLawY
without_info_trees
open scoped Notation.FEDagY
without_info_trees
open scoped Notation.FVF
without_info_trees
open scoped Notation.TX
without_info_trees
open scoped Notation.uX
without_info_trees
open scoped Notation.symmB_2
without_info_trees
open scoped Notation.FixB
without_info_trees
open scoped Notation.HutB
without_info_trees
open scoped Notation.LawB
without_info_trees
open scoped Notation.FEWY
without_info_trees
open scoped Notation.FBWY
without_info_trees
open scoped Notation.WSX
without_info_trees
open scoped Notation.AB
without_info_trees
open scoped Notation.SqRd
without_info_trees
open scoped Notation.PiZ
without_info_trees
open scoped Notation.GWd
without_info_trees
open scoped Notation.K0
without_info_trees
open scoped Notation.XK
without_info_trees
open scoped Notation.IX
without_info_trees
open scoped Notation.KZ_2
without_info_trees
open scoped Notation.JZ
without_info_trees
open scoped Notation.RsZ

without_info_trees
open scoped Notation.ActF

set_option hygiene false in
local notation "KB" => cellLiftSide Y.M Y.O (cellPair₀ Y) b

set_option hygiene false in
local notation "JT" => (Y.copyTestIncl b ≫ (FAlphY).rincl (Y.copyTestWord b))

set_option hygiene false in
local notation "TLA" => TL ((AlphY).rword (Y.twoLetterWord b))

set_option hygiene false in
local notation "GCd" => Y.gradeSortCode Hd

set_option hygiene false in
local notation "CWT" T:max => (Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv T)

set_option hygiene false in
local notation "RsT" => (FEDagY).adjoint ((JT ⊗ₘ (SqRd)) ≫ ((ExtF).appendIso _ _).inv) ≫
  wordCross (ExtF) (Y.copyTestLift b).letterPassage (SqRd) ≫ (((SqRd) ⊗ₘ JT) ≫ ((ExtF).appendIso _ _).inv)

variable (b : Bool)

set_option maxHeartbeats 1600000 in
/-- The passage of the lift `P_DD` of the side through the grade word carried to `d` is its crossing through the
squares of the probes of `d`. -/
theorem testGrade_word (d : PositionPair S.outer Y.O) :
    ((Y.copyTestLetters b).word (GWd)).map = wordCross (FExtY) (Y.copyTestLift b).letterPassage (SqRd) := by
  kernel_exact Detectors.Alpha.Realized.word_map _
    (Detectors.Alpha.liftLettersOf_rule (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
      (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY)
      (Y.copyTestLift b) (Y.copyTestLift_anchorLaw b)) (GWd)

set_option maxHeartbeats 1600000 in
/-- **The realized carried strand of the test through the grade word carried to `d`** is the crossing of `P_DD`
through the squares of the probes of `d`, conjugated by the inclusions of the range of `P_DD` and of the squares. -/
theorem testGrade_realize (d : PositionPair S.outer Y.O) :
    (FAlphY).realize (U := Y.copyTestWord b ⊗ GWd) (V := GWd ⊗ Y.copyTestWord b) (Y.copyTestPass b (GWd)).hom =
      RsT := by
  have h := conj_realize_tensor (d := FEDagY) (Y.copyTestIncl b) ((FAlphY).rincl (Y.copyTestWord b))
    ((FAlphY).rincl (GWd)) ((FExtY).appendIso _ _).inv ((FExtY).appendIso _ _).inv
    ((Y.copyTestLetters b).word (GWd)).map
  have h0 : (FAlphY).realize (U := Y.copyTestWord b ⊗ GWd) (V := GWd ⊗ Y.copyTestWord b)
      (Y.copyTestPass b (GWd)).hom =
      (FEDagY).adjoint ((JT ⊗ₘ (FAlphY).rincl (GWd)) ≫ ((FExtY).appendIso _ _).inv) ≫
        ((Y.copyTestLetters b).word (GWd)).map ≫ (((FAlphY).rincl (GWd) ⊗ₘ JT) ≫ ((FExtY).appendIso _ _).inv) :=
    h
  rw [Y.testGrade_word b d] at h0
  kernel_exact h0

set_option maxHeartbeats 1600000 in
/-- The adjoint of the crossing of `P_DD` through the squares of the probes of `d`, conjugated, is the realized
adjoint of the carried strand of the test through the word of the grade code carried to `d`. -/
theorem testGrade_adj (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (d : PositionPair S.outer Y.O) :
    (FEDagY).adjoint (RsT) = (FAlphY).realize (U := copyWordAt Y d (GCd).U ⊗ Y.copyTestWord b)
      (V := Y.copyTestWord b ⊗ copyWordAt Y d (GCd).U)
      ((FEDagY).adjoint (Y.copyTestPass b (copyWordAt Y d (GCd).U)).hom) :=
  (congrArg (FEDagY).adjoint (Y.testGrade_realize b d).symm).trans (Realized.realize_adjoint (FAlphY) _)

/-- The range projection of the inclusion of `P_DD` into the realization of the carried square of the probe is the
realization of the test. -/
theorem testGrade_range_realize :
    (FEDagY).adjoint JT ≫ JT = (FAlphY).realize (Y.copyTestCut b).hom := by
  show _ = (FEDagY).adjoint ((FAlphY).rincl (Y.copyTestWord b)) ≫
    ((FEDagY).adjoint (Y.copyTestIncl b) ≫ Y.copyTestIncl b) ≫ (FAlphY).rincl (Y.copyTestWord b)
  simp only [(FEDagY).adjoint_comp, Category.assoc]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The range projection of the total-zero lifts of `d` passes the crossing of `P_DD` through the squares of the
probes of `d`** (Lemma 15.16): the projection rule of `P_DD`. -/
theorem testGrade_rule (d : PositionPair S.outer Y.O) :
    ((Y.copyTestLift b).range ◁ ((FEDagY).adjoint (JZ) ≫ (JZ))) ≫
        wordCross (FExtY) (Y.copyTestLift b).letterPassage (SqRd) =
      wordCross (FExtY) (Y.copyTestLift b).letterPassage (SqRd) ≫
        (((FEDagY).adjoint (JZ) ≫ (JZ)) ▷ (Y.copyTestLift b).range) :=
  sqLiftRange_rule (FExtY) ((FUnitY) (.inr d.1)).toReal.incl ((FUnitY) (.inl d.2)).toReal.incl
    ((LiftF) (.inr d.1)).incl ((LiftF) (.inl d.2)).incl ((LiftF) (.inr d.1)).incl_iso ((LiftF) (.inl d.2)).incl_iso
    ((FAlphY).rincl_iso (GWd)) ((FAlphY).rincl_actual (GWd)) ((LiftF) (.inr d.1)).incl_actual
    ((LiftF) (.inl d.2)).incl_actual (fun _ hM t ht => Y.copyTestRule b hM t ht)

set_option maxHeartbeats 8000000 in
/-- The cut at the range `J^* J` of the test (Lemmas 15.16 and 15.17): after the range of the total-zero lifts of `d`
beside `J^* J`, the realized passage of their word through the realization word of the test is the realized adjoint
of the carried strand of the test through the word of the grade code carried to `d`. -/
theorem testGrade_cut_J (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (d : PositionPair S.outer Y.O) :
    (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ((FEDagY).adjoint JT ≫ JT)) ≫
        ((ExtF).appendIso (TC (GCd)) TLA).inv) ≫ (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        (FB).pairRealPass (.inl (.inr d.1)) (.inl (.inl d.2)) TLA ≫ ((ExtF).appendIso TLA (TC (GCd))).inv) =
      (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ((FEDagY).adjoint JT ≫ JT)) ≫
        ((ExtF).appendIso (TC (GCd)) TLA).inv) ≫ ((FAlphY).realize (U := copyWordAt Y d (GCd).U ⊗ Y.copyTestWord b)
          (V := Y.copyTestWord b ⊗ copyWordAt Y d (GCd).U)
          ((FEDagY).adjoint (Y.copyTestPass b (copyWordAt Y d (GCd).U)).hom)) := by
  have h := pairRealPass_cut_of_sub (D := ExtF) (S := SidesF) (side := Sum.elim id id)
    (fun k => ((FRealF) k).toReal) (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract)
    (FixB) (HutB) (LawB) (symmB) (.inl (.inr d.1)) (.inl (.inl d.2)) (.inl (KB)) (SqRd) ((FAlphY).rincl_iso (GWd))
    (JZ) (Y.grade_sq_factor_L d)
    (by kernel_exact Y.testGrade_rule b d)
  kernel_exact cut_trans h (by kernel_refl) (Y.testGrade_adj b Hd d)

set_option maxHeartbeats 8000000 in
/-- `testGrade_cut_J` with the range `J^* J` written as the realization of the test. -/
theorem testGrade_cut (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (d : PositionPair S.outer Y.O) :
    (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ((FAlphY).realize (Y.copyTestCut b).hom)) ≫
        ((ExtF).appendIso (TC (GCd)) TLA).inv) ≫ (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        (FB).pairRealPass (.inl (.inr d.1)) (.inl (.inl d.2)) TLA ≫ ((ExtF).appendIso TLA (TC (GCd))).inv) =
      (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ((FAlphY).realize (Y.copyTestCut b).hom)) ≫
        ((ExtF).appendIso (TC (GCd)) TLA).inv) ≫ ((FAlphY).realize (U := copyWordAt Y d (GCd).U ⊗ Y.copyTestWord b)
          (V := Y.copyTestWord b ⊗ copyWordAt Y d (GCd).U)
          ((FEDagY).adjoint (Y.copyTestPass b (copyWordAt Y d (GCd).U)).hom)) := by
  kernel_exact cut_congr (congrArg (fun t => ((ExtF).appendIso (TC (GCd)) TLA).hom ≫
    ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ t) ≫ ((ExtF).appendIso (TC (GCd)) TLA).inv)
    (Y.testGrade_range_realize b)) (Y.testGrade_cut_J b Hd d)

set_option maxHeartbeats 8000000 in
/-- **The transported passage of the word of the total-zero lifts of `d` through the realization word of the test,
after the transported range of the total-zero lifts of `d` beside the range of the test, is the transported adjoint
of the carried strand of the test through the word of the grade code carried to `d`, followed by the same range**
(Lemmas 15.16 and 15.17), read on the coordinates of the cell. -/
theorem testGrade_core (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (d : PositionPair S.outer Y.O) :
    (copyTransportE Y (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        (FB).pairRealPass (.inl (.inr d.1)) (.inl (.inl d.2)) TLA ≫ ((ExtF).appendIso TLA (TC (GCd))).inv)).submatrix
        (CWT (TLA ++ TC (GCd))) (CWT (TC (GCd) ++ TLA)) *
      (copyTransportE Y (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ((FAlphY).realize (Y.copyTestCut b).hom)) ≫
        ((ExtF).appendIso (TC (GCd)) TLA).inv)).submatrix (CWT (TC (GCd) ++ TLA)) (CWT (TC (GCd) ++ TLA)) =
    (copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
        (Y.copyTestPass b (copyWordAt Y d (GCd).U)))).submatrix (CWT (TLA ++ TC (GCd))) (CWT (TC (GCd) ++ TLA)) *
      (copyTransportE Y (((ExtF).appendIso (TC (GCd)) TLA).hom ≫
        ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ((FAlphY).realize (Y.copyTestCut b).hom)) ≫
        ((ExtF).appendIso (TC (GCd)) TLA).inv)).submatrix (CWT (TC (GCd) ++ TLA)) (CWT (TC (GCd) ++ TLA)) := by
  kernel_exact Y.copyTransportE_cut _ _ _ (Y.testGrade_cut b Hd d) (CWT (TLA ++ TC (GCd))) (CWT (TC (GCd) ++ TLA))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
