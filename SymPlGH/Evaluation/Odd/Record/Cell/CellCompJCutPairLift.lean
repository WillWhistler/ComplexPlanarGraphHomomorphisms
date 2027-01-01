module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftAll
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJPairLiftJ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The two-pair symmetry of the codes of a cell with the comparison codes on the cut range (Lemma 15.17)

See Section 15.

The inverse middle crossing carries the unit of the squares of the probes to the unit `ι ⊗ ι` of the code on the cut
range (`gradeWordState_squaresCross_cut`), so the lifts carry its slot-conjugate classes
(`conjLift_jSquaresCross_cut`). The lift word of the code on the cut range is that of the grade code followed by the
inverse middle crossing (`jCutLiftData_K`), so the double crossings with the code on the cut range are those with
the grade code carried along it (`pairLiftCore_jCut_left`, `pairLiftCore_jCut_right`), and the four double crossings
of the grade code and the code of the centre give the two-pair symmetry of every pair of realized codes
(`jCutComp_twoPairSymm₂`, at every cell `cells_twoPairSymm₂_cut`).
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


namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.RY Notation.WC Notation.CrossY Notation.CrossUnitY Notation.CoY

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm)

/-- The inverse middle crossing carries the unit of the squares of the probes to `ι ⊗ ι` on the cut range. -/
theorem jCutUnit₀_mid : (Y.jCutUnit₀ Dm n h).hom ≫ Y.jMidW = Y.gradeWordState.hom := by
  rw [Y.jCutUnit₀_hom Dm n h]
  exact (twist_states (CrossY) (ExtCY).Q.unit (ExtCY).P.unit (ExtCY).P.unit (ExtCY).Q.unit (ExtCY).Q.unit
    (ExtCY).P.unit (CrossUnitY)).trans rfl

/-- The inverse middle crossing carries the unit of the squares of the probes to the unscaled unit on the cut range,
as maps of words. -/
theorem gradeWordState_squaresCross_cut : Y.gradeWordState ≫ Y.jSquaresCrossAdj = Y.jCutUnit₀ Dm n h :=
  InducedCategory.hom_ext (state_adjoint_of_iso _ _ Y.jMidW Y.jMidW_iso (Y.jCutUnit₀_mid Dm n h))

include Dm n h in
set_option maxHeartbeats 440000 in
/-- **B2 at the inverse middle crossing** (Section 15), from the unit of the code on the cut range. -/
theorem conjLift_jSquaresCross_cut : ConjLiftForm (Y := Y) (Y.realizeWire Y.jSquaresCrossAdj) :=
  (Y.jCutUnit₀_gram Dm n h).elim fun _ hz =>
    conjLift_of_conjAnchor Y (realizeWire_act' Y.jMidAdj_actual) (Y.realizeWire Y.gradeWordState)
      (Y.realizeWire (Y.jCutUnit₀ Dm n h))
      ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire (Y.gradeWordState_squaresCross_cut Dm n h)))
      (conjAnc_of_retract Y.cutState_gradeWordState.conj_nat (Y.cutState_jCutUnit₀ Dm n h).conj_nat
        (realizeWire_act' ((EActY).adjoint_mem (Y.jCutUnit₀_actual Dm n h))) hz.1
        (realizeWire_back (InducedCategory.hom_ext hz.2)))

/-- **The realization of the inverse middle crossing**, from the word of the grade code to that of the comparison
code. -/
abbrev jCutW : (WC (Y.gradeSortCode Hd)) ⟶ (WC (Y.jCutSortCodeOld Dm n h hs hE)) := Y.realizeWire Y.jSquaresCrossAdj

/-- Its adjoint. -/
abbrev jCutWa : (WC (Y.jCutSortCodeOld Dm n h hs hE)) ⟶ (WC (Y.gradeSortCode Hd)) :=
  ObjectProperty.homMk ((AWY).adjoint (Y.jCutW Hd Dm n h hs hE).hom)

/-- The comparison on the cut range is actual. -/
theorem jCutW_act : (RY).act (Y.jCutW Hd Dm n h hs hE) := realizeWire_act' Y.jMidAdj_actual

/-- The adjoint comparison on the cut range is actual. -/
theorem jCutWa_act : (RY).act (Y.jCutWa Hd Dm n h hs hE) := (EActY).adjoint_mem (Y.jCutW_act Hd Dm n h hs hE)

/-- The inclusion of the lift data on the cut range is the cut inclusion followed by the inclusion
    of the old cut sort code. -/
theorem jCutLiftData_K_eq :
    (Y.jCutLiftData Dm n h hs hE).K = Y.jCutIncl Dm n h hs hE ≫ (Y.sortIota (Y.jCutSortCodeOld Dm n h hs hE)).hom := rfl

set_option maxHeartbeats 4400000 in
/-- The comparison on the cut range is the adjoint inclusion of the grade sort code, then
    `jMidAdj`, then the inclusion of the old cut sort code. -/
theorem jCutW_hom_eq : (Y.jCutW Hd Dm n h hs hE).hom.hom = (EDagY).adjoint (Y.sortIota (Y.gradeSortCode Hd)).hom ≫
    Y.jMidAdj ≫ (Y.sortIota (Y.jCutSortCodeOld Dm n h hs hE)).hom := by
  change eqToHom _ ≫ ((EDagY).adjoint ((AlphY).rincl Y.gradeWord) ≫ Y.jMidAdj ≫ (AlphY).rincl Y.jWord) ≫
    eqToHom _ = (EDagY).adjoint ((AlphY).rincl Y.gradeWord ≫ eqToHom _) ≫ Y.jMidAdj ≫
      ((AlphY).rincl Y.jWord ≫ eqToHom _)
  rw [(EDagY).adjoint_comp, adjoint_eqToHom]
  simp only [Category.assoc]

/-- The cut inclusion is the grade inclusion followed by the adjoint middle comparison. -/
theorem jCutIncl_eq_grade : Y.jCutIncl Dm n h hs hE = Y.gradeLiftInclW Hd ≫ Y.jMidAdj := rfl

set_option maxHeartbeats 1100000 in
/-- **The realization of the lift word in the word of the comparison code is that of the grade code followed by the
realization of the inverse middle crossing.** -/
theorem jCutLiftData_K :
    (Y.jCutLiftData Dm n h hs hE).K = (Y.gradeLiftData Hd).K ≫ (Y.jCutW Hd Dm n h hs hE).hom.hom := by
  rw [Y.jCutLiftData_K_eq, Y.gradeLiftData_K_eq Hd, Y.jCutW_hom_eq Hd Dm n h hs hE, Y.jCutIncl_eq_grade Hd Dm n h hs hE]
  exact liftIncl_follow (EDagY) _ _ _ _ (Y.sortIota_iso _)

set_option maxHeartbeats 1100000 in
/-- The realization of the lift word in the grade code is fixed by the realization of the inverse middle crossing
and its adjoint. -/
theorem gradeLift_K_jCutW : (Y.gradeLiftData Hd).K ≫ (Y.jCutW Hd Dm n h hs hE).hom.hom ≫
    (EDagY).adjoint (Y.jCutW Hd Dm n h hs hE).hom.hom = (Y.gradeLiftData Hd).K := by
  rw [Y.gradeLiftData_K_eq Hd, Y.jCutW_hom_eq Hd Dm n h hs hE]
  exact liftIncl_back (EDagY) _ _ _ _ (Y.sortIota_iso _)
    (Y.sortIota_iso _) Y.jMidAdj_coiso'

set_option maxHeartbeats 1100000 in
/-- The projection of the lift data on the cut range is the grade projection conjugated by the comparison. -/
theorem jCutLiftData_Q : (Y.jCutLiftData Dm n h hs hE).Q =
    Y.jCutWa Hd Dm n h hs hE ≫ (Y.gradeLiftData Hd).Q ≫ Y.jCutW Hd Dm n h hs hE := by
  apply Y.homW_ext
  simp only [rcomp_hom, CellLiftData.Q_hom]
  rw [Y.jCutLiftData_K Hd Dm n h hs hE]
  exact liftRange_comp (EDagY) _ _

set_option maxHeartbeats 1100000 in
/-- The lift maps of the lift data on the cut range are the grade lift maps conjugated by the comparison. -/
theorem jCutLiftData_U (x : WireTree) : (Y.jCutLiftData Dm n h hs hE).U x =
    (Y.jCutWa Hd Dm n h hs hE ▷ (RY).evalTree x) ≫ (Y.gradeLiftData Hd).U x ≫
      ((RY).evalTree x ◁ Y.jCutW Hd Dm n h hs hE) := by
  apply Y.homW_ext
  simp only [rcomp_hom, rwhiskerLeft_hom, rwhiskerRight_hom, CellLiftData.U_hom]
  rw [Y.jCutLiftData_K Hd Dm n h hs hE]
  exact liftCompress_comp (EDagY) _ _ _

set_option maxHeartbeats 1100000 in
/-- The grade projection absorbs the range of the comparison on the right. -/
theorem gradeLiftData_Q_jCutW :
    (Y.gradeLiftData Hd).Q ≫ Y.jCutW Hd Dm n h hs hE ≫ Y.jCutWa Hd Dm n h hs hE = (Y.gradeLiftData Hd).Q := by
  apply Y.homW_ext
  simp only [rcomp_hom, CellLiftData.Q_hom]
  rw [Category.assoc]
  exact congrArg _ (Y.gradeLift_K_jCutW Hd Dm n h hs hE)

/-- The grade projection absorbs the range of the comparison on the left. -/
theorem jCutW_gradeLiftData_Q :
    Y.jCutW Hd Dm n h hs hE ≫ Y.jCutWa Hd Dm n h hs hE ≫ (Y.gradeLiftData Hd).Q = (Y.gradeLiftData Hd).Q := by
  apply Y.homW_ext
  simp only [rcomp_hom, CellLiftData.Q_hom]
  exact liftRange_back_adjoint (EDagY) _ _ (Y.gradeLift_K_jCutW Hd Dm n h hs hE)

/-- A slot conjugate `ψ` of the comparison on the cut range under a slot permutation `g`, with
    actual realization, has a realization natural for the word passages of the code lifts. -/
theorem jCutW_nat (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (ψ : (WC (Y.gradeSortCode Hd)) ⟶ (WC (Y.jCutSortCodeOld Dm n h hs hE)))
    (s : Y.SlotConj g (Y.jCutW Hd Dm n h hs hE).hom ψ.hom)
    (f : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual) (y : Bool ⊕ Bool) :
    WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom) :=
  (Y.conjLift_jSquaresCross_cut Dm n h).2.1 g ψ (SlotConj.opened_tr (Y.jCutW_act Hd Dm n h hs hE) s) f y

/-- **The double crossing of the lift words of the comparison code with a code** from that of the grade code
(Section 15). -/
theorem pairLiftCore_jCut_left {cs : Y.CellSortCode} (Ls : Y.CellLiftData cs)
    (H : Y.PairLiftCore (Y.gradeLiftData Hd) Ls) : Y.PairLiftCore (Y.jCutLiftData Dm n h hs hE) Ls :=
  pairLiftCore_transport_left _ _ Ls (Y.jCutW Hd Dm n h hs hE) (Y.jCutWa Hd Dm n h hs hE) (Y.jCutW_act Hd Dm n h hs hE)
    (Y.jCutLiftData_Q Hd Dm n h hs hE) (Y.jCutLiftData_U Hd Dm n h hs hE _) (Y.gradeLiftData_Q_jCutW Hd Dm n h hs hE)
    (Y.jCutW_gradeLiftData_Q Hd Dm n h hs hE) (Y.jCutW_nat Hd Dm n h hs hE) H

/-- **The double crossing of the lift words of a code with the comparison code** from that with the grade code
(Section 15). -/
theorem pairLiftCore_jCut_right {ct : Y.CellSortCode} (Lt : Y.CellLiftData ct)
    (H : Y.PairLiftCore Lt (Y.gradeLiftData Hd)) : Y.PairLiftCore Lt (Y.jCutLiftData Dm n h hs hE) :=
  pairLiftCore_transport_right Lt _ _ (Y.jCutW Hd Dm n h hs hE) (Y.jCutWa Hd Dm n h hs hE) (Y.jCutW_act Hd Dm n h hs hE)
    (Y.jCutWa_act Hd Dm n h hs hE) (Y.jCutLiftData_Q Hd Dm n h hs hE) (Y.jCutLiftData_U Hd Dm n h hs hE _)
    (Y.gradeLiftData_Q_jCutW Hd Dm n h hs hE) (Y.jCutW_gradeLiftData_Q Hd Dm n h hs hE) (Y.jCutW_nat Hd Dm n h hs hE) H

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))

/-- **The lift data of the codes of the cell at the sorts with the comparison codes on the cut range**: the lift data
of the grade code, given lift data of the code of the centre, and those of the comparison codes. -/
def jCutSortsLiftData (J : Y.JCutCompData) (Lz : Y.CellLiftData (Y.centreSortCode Hz)) :
    ∀ t, Y.CellLiftData (Y.cellSorts Hd Hz J.comp t)
  | .grade => Y.gradeLiftData Hd
  | .centre => Lz
  | .comp j => J.liftData j

/-- **The double crossings of the lift words of every pair of codes of the cell at the sorts**, with the comparison
codes on the cut range, from the four double crossings of the grade code and the code of the centre. -/
theorem sortsPairLiftCore_jCut (J : Y.JCutCompData) (Lz : Y.CellLiftData (Y.centreSortCode Hz))
    (hgg : Y.PairLiftCore (Y.gradeLiftData Hd) (Y.gradeLiftData Hd)) (hgz : Y.PairLiftCore (Y.gradeLiftData Hd) Lz)
    (hzg : Y.PairLiftCore Lz (Y.gradeLiftData Hd)) (hzz : Y.PairLiftCore Lz Lz) :
    ∀ s t, Y.PairLiftCore (Y.jCutSortsLiftData Hd Hz J Lz s) (Y.jCutSortsLiftData Hd Hz J Lz t) :=
  Y.pairLiftCore_cellSorts Hd Hz J.comp (Y.jCutSortsLiftData Hd Hz J Lz) hgg hgz hzg hzz
    (fun _ _ H => Y.pairLiftCore_jCut_left Hd J.Dm J.n J.h J.hs J.hE _ H)
    (fun _ _ H => Y.pairLiftCore_jCut_right Hd J.Dm J.n J.h J.hs J.hE _ H)

/-- **The two-pair symmetry of the realized codes of the cell at every pair of sorts, with the comparison codes on
the cut range** (Lemma 15.17), from the four double crossings of the grade code and the code of the
centre. -/
theorem jCutComp_twoPairSymm₂ (J : Y.JCutCompData) (hper : 2 < period) (Lz : Y.CellLiftData (Y.centreSortCode Hz))
    (hgg : Y.PairLiftCore (Y.gradeLiftData Hd) (Y.gradeLiftData Hd)) (hgz : Y.PairLiftCore (Y.gradeLiftData Hd) Lz)
    (hzg : Y.PairLiftCore Lz (Y.gradeLiftData Hd)) (hzz : Y.PairLiftCore Lz Lz) (s t : RNatSort) :
    Y.TwoPairSymm₂ (Y.sortsRealized hper (Y.cellSorts Hd Hz J.comp) s).proj
      (Y.sortsRealized hper (Y.cellSorts Hd Hz J.comp) t).proj
      ((Y.sortsRealized hper (Y.cellSorts Hd Hz J.comp) s).cutCab
        (WireTree.ofList (Y.sortsRealized hper (Y.cellSorts Hd Hz J.comp) t).l))
      ((Y.sortsRealized hper (Y.cellSorts Hd Hz J.comp) t).cutCab
        (WireTree.ofList (Y.sortsRealized hper (Y.cellSorts Hd Hz J.comp) s).l)) :=
  Y.twoPairSymm₂_of_pairLiftCore (Y.jCutSortsLiftData Hd Hz J Lz s) (Y.jCutSortsLiftData Hd Hz J Lz t)
    (Y.sortsPairLiftCore_jCut Hd Hz J Lz hgg hgz hzg hzz t s)

/-- The two-pair symmetry at every pair of sorts for comparison codes equal to those of a choice of the laws on the
cut range. -/
theorem jCutComp_twoPairSymm₂_of_eq (comp : Fin 2 → Y.CellSortCode) (J : Y.JCutCompData) (hper : 2 < period)
    (Lz : Y.CellLiftData (Y.centreSortCode Hz))
    (hgg : Y.PairLiftCore (Y.gradeLiftData Hd) (Y.gradeLiftData Hd)) (hgz : Y.PairLiftCore (Y.gradeLiftData Hd) Lz)
    (hzg : Y.PairLiftCore Lz (Y.gradeLiftData Hd)) (hzz : Y.PairLiftCore Lz Lz) (hc : comp = J.comp)
    (s t : RNatSort) :
    Y.TwoPairSymm₂ (Y.sortsRealized hper (Y.cellSorts Hd Hz comp) s).proj
      (Y.sortsRealized hper (Y.cellSorts Hd Hz comp) t).proj
      ((Y.sortsRealized hper (Y.cellSorts Hd Hz comp) s).cutCab
        (WireTree.ofList (Y.sortsRealized hper (Y.cellSorts Hd Hz comp) t).l))
      ((Y.sortsRealized hper (Y.cellSorts Hd Hz comp) t).cutCab
        (WireTree.ofList (Y.sortsRealized hper (Y.cellSorts Hd Hz comp) s).l)) := by
  subst hc
  exact Y.jCutComp_twoPairSymm₂ Hd Hz J hper Lz hgg hgz hzg hzz s t

end RNatCell

/-- The comparison codes on the cut range at a cell are those of the choice of the laws there. -/
theorem jCutCompEvery_apply
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData)
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) :
    jCutCompEvery hJ C hs finite roots pair S cell = (hJ C hs finite roots pair S cell).comp :=
  rfl

/-- **The two-pair symmetry of the realizations of the codes at the sorts at every cell, with the comparison codes on
the cut range** (Lemma 15.17), from a choice of their laws at every cell and the four double crossings
of the lift words of the grade code and of the code of the centre at every cell. -/
theorem cells_twoPairSymm₂_cut
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData)
    (hcore : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.PairLiftCore (cell.gradeLiftData cell.gradeLetterDataOld) (cell.gradeLiftData cell.gradeLetterDataOld) ∧
          cell.PairLiftCore (cell.gradeLiftData cell.gradeLetterDataOld)
            (cell.centreLiftData cell.centreLetterDataOld) ∧
          cell.PairLiftCore (cell.centreLiftData cell.centreLetterDataOld)
            (cell.gradeLiftData cell.gradeLetterDataOld) ∧
          cell.PairLiftCore (cell.centreLiftData cell.centreLetterDataOld)
            (cell.centreLiftData cell.centreLetterDataOld)) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) s' t,
        let X := cell.sortsRealized (two_lt_two_pow hs)
          (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld
            (jCutCompEvery hJ C hs finite roots pair S cell))
        cell.TwoPairSymm₂ (X s').proj (X t).proj ((X s').cutCab (WireTree.ofList (X t).l))
          ((X t).cutCab (WireTree.ofList (X s').l)) :=
  fun C hs finite roots pair _ _ S cell s' t =>
    have h := hcore C hs finite roots pair S cell
    cell.jCutComp_twoPairSymm₂_of_eq cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery hJ C hs finite roots pair S cell) (hJ C hs finite roots pair S cell) (two_lt_two_pow hs)
      (cell.centreLiftData cell.centreLetterDataOld) h.1 h.2.1 h.2.2.1 h.2.2.2
      (jCutCompEvery_apply hJ C hs finite roots pair S cell) s' t

end SymPlGH.Evaluation.Odd.Record
