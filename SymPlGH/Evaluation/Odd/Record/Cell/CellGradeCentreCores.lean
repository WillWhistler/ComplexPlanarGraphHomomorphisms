module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftFamBoth
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCoreCentreCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCoreCentreGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCoreGradeCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCoreGradeGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftAll
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJPairLiftJ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJLawsEvery
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJ
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossings of the lift words of the grade code and the code of the centre

See Section 15. The ranges and the
passages of the lift words of the grade code and of the code of the centre, through the words of both codes, agree
with those of the total-zero and the vacuum lifts of the joint family at the slots of the cell, so the double
crossings of the four pairs hold (`gradeCentre_cores`), at every cell at the data from the old naturality
(`cells_gradeCentre_cores`), and the codes at the sorts have the two-pair symmetry at every cell
(`cells_twoPairSymm₂_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))

open scoped Notation.EDagY

/-- The passages of the code of the centre through the letters are those of the word of its two vacuum lifts. -/
theorem centreLift_natural (β : Bool) :
    ObjNatural (((Y.cellCodeFamily).pairLetters (.inl true) (.inl false)) (.inl β))
      ((Y.centreSortCode Hz).Pw.pass β) (𝟙 (Y.liftPairWord (.inl true) (.inl false))) :=
  ObjNatural.congr rfl (Y.centrePass_eq_liftPair β).symm (ObjNatural.id _)

open scoped Notation.LObjY Notation.RY Notation.UC Notation.WC

/-- The range `Kᴴ K` of a realization `K` of the word of two lifts in the word of a code. -/
def liftRangeOf {c : Y.CellSortCode} {a b : Bool ⊕ Bool} (K : Y.liftPairWord a b ⟶ UC c) : (WC c) ⟶ (WC c) :=
  ObjectProperty.homMk (InducedCategory.homMk ((EDagY).adjoint K ≫ K))

/-- The passages `(Kᴴ ▷ T) P (T ◁ K)` of the word of two lifts read through a realization `K` in the word of a code. -/
def liftPassOf {c : Y.CellSortCode} {a b : Bool ⊕ Bool} (K : Y.liftPairWord a b ⟶ UC c) (x : WireTree) :
    (WC c) ⊗ (RY).evalTree x ⟶ (RY).evalTree x ⊗ (WC c) :=
  ObjectProperty.homMk (InducedCategory.homMk (((EDagY).adjoint K ▷ Y.treeObj x) ≫
    Y.liftCab (Y.liftPairPass a b) x ≫ (Y.treeObj x ◁ K)))

/-- The range of the lift word of lift data is the range of its realization. -/
theorem CellLiftData.Q_eq_rangeOf {c : Y.CellSortCode} (L : Y.CellLiftData c) : L.Q = Y.liftRangeOf L.K := rfl

/-- The passages of the lift word of lift data are those read through its realization. -/
theorem CellLiftData.U_eq_passOf {c : Y.CellSortCode} (L : Y.CellLiftData c) (x : WireTree) :
    L.U x = Y.liftPassOf L.K x := rfl

/-- Lift data with the same lifts and realizations as the second lift data of a double crossing give the same double
crossing. -/
theorem pairLiftCore_congr_right {ct cs : Y.CellSortCode} {Lt : Y.CellLiftData ct} {Ls Ls' : Y.CellLiftData cs}
    (h : Y.PairLiftCore Lt Ls) {a b : Bool ⊕ Bool} (K₀ : Y.liftPairWord a b ⟶ UC cs) (ha : Ls.a = a)
    (hb : Ls.b = b) (hK : HEq Ls.K K₀) (ha' : Ls'.a = a) (hb' : Ls'.b = b) (hK' : HEq Ls'.K K₀) :
    Y.PairLiftCore Lt Ls' := by
  have key : ∀ {a b a' b' : Bool ⊕ Bool} (K : Y.liftPairWord a b ⟶ UC cs) (K' : Y.liftPairWord a' b' ⟶ UC cs),
      a = a' → b = b' → HEq K K' → Y.liftRangeOf K = Y.liftRangeOf K' ∧ ∀ x, Y.liftPassOf K x = Y.liftPassOf K' x := by
    intro a b a' b' K K' h₁ h₂ h₃
    subst h₁ h₂
    cases h₃
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hQ, hU⟩ := key Ls.K Ls'.K (ha.trans ha'.symm) (hb.trans hb'.symm) (hK.trans hK'.symm)
  have eQ : Ls.Q = Ls'.Q :=
    (CellLiftData.Q_eq_rangeOf Y Ls).trans (hQ.trans (CellLiftData.Q_eq_rangeOf Y Ls').symm)
  have eU : ∀ x, Ls.U x = Ls'.U x := fun x =>
    (CellLiftData.U_eq_passOf Y Ls x).trans ((hU x).trans (CellLiftData.U_eq_passOf Y Ls' x).symm)
  intro g Qg lg h₁ h₂
  exact h g Qg lg (by rw [eQ]; exact h₁) (by rw [eU]; exact h₂)

/-- Lift data with the same lifts and realizations as the first lift data of a double crossing give the same double
crossing. -/
theorem pairLiftCore_congr_left {ct cs : Y.CellSortCode} {Lt Lt' : Y.CellLiftData ct} {Ls : Y.CellLiftData cs}
    (h : Y.PairLiftCore Lt Ls) {a b : Bool ⊕ Bool} (K₀ : Y.liftPairWord a b ⟶ UC ct) (ha : Lt.a = a)
    (hb : Lt.b = b) (hK : HEq Lt.K K₀) (ha' : Lt'.a = a) (hb' : Lt'.b = b) (hK' : HEq Lt'.K K₀) :
    Y.PairLiftCore Lt' Ls := by
  have key : ∀ {a b a' b' : Bool ⊕ Bool} (K : Y.liftPairWord a b ⟶ UC ct) (K' : Y.liftPairWord a' b' ⟶ UC ct),
      a = a' → b = b' → HEq K K' → Y.liftRangeOf K = Y.liftRangeOf K' ∧ ∀ x, Y.liftPassOf K x = Y.liftPassOf K' x := by
    intro a b a' b' K K' h₁ h₂ h₃
    subst h₁ h₂
    cases h₃
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hQ, hU⟩ := key Lt.K Lt'.K (ha.trans ha'.symm) (hb.trans hb'.symm) (hK.trans hK'.symm)
  intro g Qg lg h₁ h₂
  have e := h g Qg lg h₁ h₂
  rw [CellLiftData.Q_eq_rangeOf Y Lt, CellLiftData.U_eq_passOf Y Lt, hQ, hU, ← CellLiftData.Q_eq_rangeOf Y Lt',
    ← CellLiftData.U_eq_passOf Y Lt'] at e
  exact e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 300000 in
/-- **The double crossings of the lift words of the four pairs of the grade code and the code of the centre**
(for Lemma 15.17). -/
theorem gradeCentre_cores :
    Y.PairLiftCore (Y.gradeLiftData Hd) (Y.gradeLiftData Hd) ∧
      Y.PairLiftCore (Y.gradeLiftData Hd) (Y.centreLiftData Hz) ∧
      Y.PairLiftCore (Y.centreLiftData Hz) (Y.gradeLiftData Hd) ∧
      Y.PairLiftCore (Y.centreLiftData Hz) (Y.centreLiftData Hz) := by
  have qG := Y.gradeLiftQ_both Hd
  have qZ := Y.centreLiftQ_both Hz (Y.centreLift_natural Hz)
  have uGG := Y.gradeLiftU_both Hd (Y.gradeSortCode Hd)
  have uGG' := Y.gradeLiftU_both' Hd (Y.gradeSortCode Hd)
  have uGZ := Y.gradeLiftU_both Hd (Y.centreSortCode Hz)
  have uGZ' := Y.gradeLiftU_both' Hd (Y.centreSortCode Hz)
  have uZG := Y.centreLiftU_both Hz (Y.centreLift_natural Hz) (Y.gradeSortCode Hd)
  have uZG' := Y.centreLiftU_both' Hz (Y.centreLift_natural Hz) (Y.gradeSortCode Hd)
  have uZZ := Y.centreLiftU_both Hz (Y.centreLift_natural Hz) (Y.centreSortCode Hz)
  have uZZ' := Y.centreLiftU_both' Hz (Y.centreLift_natural Hz) (Y.centreSortCode Hz)
  have gg := Y.pairLiftCore_gradeGrade Hd (Y.gradeLiftData Hd) (Y.gradeLiftData Hd) qG uGG qG uGG'
  have gz₀ := Y.pairLiftCore_gradeCentre Hd Hz (Y.gradeLiftData Hd) _ qG uGZ qZ uZG'
  have zg₀ := Y.pairLiftCore_centreGrade Hz Hd _ (Y.gradeLiftData Hd) qZ uZG qG uGZ'
  have zz₀ := Y.pairLiftCore_centreCentre Hz _ _ qZ uZZ qZ uZZ'
  have gz := Y.pairLiftCore_congr_right gz₀ (a := .inl true) (b := .inl false)
    (𝟙 _ ≫ (Y.sortIota (Y.centreSortCode Hz)).hom) rfl rfl (heq_of_eq rfl) (Ls' := Y.centreLiftData Hz) rfl rfl
    (heq_of_eq rfl)
  have zg := Y.pairLiftCore_congr_left zg₀ (a := .inl true) (b := .inl false)
    (𝟙 _ ≫ (Y.sortIota (Y.centreSortCode Hz)).hom) rfl rfl (heq_of_eq rfl) (Lt' := Y.centreLiftData Hz) rfl rfl
    (heq_of_eq rfl)
  have zz₁ := Y.pairLiftCore_congr_right zz₀ (a := .inl true) (b := .inl false)
    (𝟙 _ ≫ (Y.sortIota (Y.centreSortCode Hz)).hom) rfl rfl (heq_of_eq rfl) (Ls' := Y.centreLiftData Hz) rfl rfl
    (heq_of_eq rfl)
  have zz := Y.pairLiftCore_congr_left zz₁ (a := .inl true) (b := .inl false)
    (𝟙 _ ≫ (Y.sortIota (Y.centreSortCode Hz)).hom) rfl rfl (heq_of_eq rfl) (Lt' := Y.centreLiftData Hz) rfl rfl
    (heq_of_eq rfl)
  exact ⟨gg, gz, zg, zz⟩

end RNatCell

/-- **The double crossings of the lift words of the four pairs of the grade code and the code of the centre at every
cell**, at the data from the old naturality. -/
theorem cells_gradeCentre_cores :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.PairLiftCore (cell.gradeLiftData cell.gradeLetterDataOld) (cell.gradeLiftData cell.gradeLetterDataOld) ∧
          cell.PairLiftCore (cell.gradeLiftData cell.gradeLetterDataOld)
            (cell.centreLiftData cell.centreLetterDataOld) ∧
          cell.PairLiftCore (cell.centreLiftData cell.centreLetterDataOld)
            (cell.gradeLiftData cell.gradeLetterDataOld) ∧
          cell.PairLiftCore (cell.centreLiftData cell.centreLetterDataOld)
            (cell.centreLiftData cell.centreLetterDataOld) :=
  fun _ _ _ _ _ _ _ _ cell => cell.gradeCentre_cores cell.gradeLetterDataOld cell.centreLetterDataOld

end SymPlGH.Evaluation.Odd.Record
