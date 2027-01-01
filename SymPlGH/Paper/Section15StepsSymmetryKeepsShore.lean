module

public import SymPlGH.Paper.Section15StepsSymmetryKeepsNumbering
public import SymPlGH.Paper.Section15StepsSymmetryCNumberingShore
public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15GradeZeroStringBank
public import SymPlGH.Paper.Section15StepsWordChartBank
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLetters
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRightLetters

/-!
# Lemma 15.44(iii), (15.keeps) for the numbering wire of the classes

At the matrices `M` of the shores, the list wire of the numberings of the classes is read on the cable of the outer
code words (`listChart`). The outer codes pass the fine wires `D_L` and `D_R` by members of the local palette, so the
passage of the list wire through a string of fine classes and their duals is realisable
(`shoreFramePassage_realisable`). It is unitary, carries the vector `𝟙` of the string across, and the vector `𝟙` of
the list wire is transparent for it; by the mirror form of the range lemma (15.keeps) holds for the part of grade zero
(`shoreFrame_keeps_gradeZeroProj`). Hence the right action of the numberings of the classes, carried across a
string, commutes with `1 ⊗ P_X` on all of `𝒩 ⊗ X` (`shoreNumR_gradeZeroProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.TwoSorted.MarkedRectangularOperator Word SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)

local notation "LP" => FramedCyclicPresentation.localPalette D period

include xfer in
/-- **The passage of an outer code through a letter is a member** at the outer code word beside the fine wire of
the side of the letter. -/
theorem shoreLetter_pass_mem (l : FineLetter) (s : Bool) :
    (shoreLetterCarrier M d l).pass s ∈ (LP).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (fun _ : Fin 1 => d.F.shore l.1))
      (Fin.append (fun _ : Fin 1 => d.F.shore l.1) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) 0) (Fin.append 0 (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (d.F.chart l.1))
      (orderedProductChart (d.F.chart l.1) (outerCodeChart S.charts s)) := by
  have := M.nonemptyT
  obtain ⟨b, du⟩ := l
  cases b
  · have h := FineBase.pass_mem xfer (leftFine M xfer) s
    change M.DL.pass s ∈ (LP).currentCodeMapBank (Fin.append _ (shores (leftHostAL M).word))
      (Fin.append (shores (leftHostAL M).word) _) (Fin.append _ (currents (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) _) _ _ at h
    rw [leftHostAL_currents] at h
    have h2 : M.DL.pass s ∈ (LP).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) (shoreFineWires M d).wordL.side)
        (Fin.append (shoreFineWires M d).wordL.side (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) (shoreFineWires M d).wordL.current)
        (Fin.append (shoreFineWires M d).wordL.current (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart S.charts s) (shoreFineWires M d).wordL.chart)
        (orderedProductChart (shoreFineWires M d).wordL.chart (outerCodeChart S.charts s)) := by
      rw [fineWordL_eq M d]
      exact h
    exact h2
  · have h := FineBase.pass_mem xfer (rightFine M xfer) s
    change M.DR.pass s ∈ (LP).currentCodeMapBank (Fin.append _ (shores (rightHostAR M).word))
      (Fin.append (shores (rightHostAR M).word) _) (Fin.append _ (currents (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) _) _ _ at h
    rw [rightHostAR_currents] at h
    have h2 : M.DR.pass s ∈ (LP).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) (shoreFineWires M d).wordR.side)
        (Fin.append (shoreFineWires M d).wordR.side (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) (shoreFineWires M d).wordR.current)
        (Fin.append (shoreFineWires M d).wordR.current (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart S.charts s) (shoreFineWires M d).wordR.chart)
        (orderedProductChart (shoreFineWires M d).wordR.chart (outerCodeChart S.charts s)) := by
      rw [fineWordR_eq M d]
      exact h
    exact h2

include xfer in
/-- **The passage of an outer code through a string is a member** at the outer code word beside the string. -/
theorem shoreStrCar_pass_mem (s : Bool) : ∀ L : List FineLetter,
    (strCar (shoreLetterCarrier M d) L).pass s ∈ (LP).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (stringWord d L))
      (Fin.append (stringWord d L) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) 0) (Fin.append 0 (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (stringChart d L))
      (orderedProductChart (stringChart d L) (outerCodeChart S.charts s))
  | [] => bank_unitPass (stringWord d []) 0 (outerCode_wire xfer S.charts s)
  | l :: L => by
    have h := (LP).currentCodeMapBank_successiveCarrierPassage (outerCodeChart_iso S.charts s) (d.F.isometry l.1)
      (stringChart_isometry d L) (shoreLetter_pass_mem M xfer d l s) (shoreStrCar_pass_mem s L)
      (fineToLocal_zero xfer (d.F.wire l.1)) (fineToLocal_zero xfer (stringWire_one_mem d L))
    rw [append_zero_zero] at h
    rw [strCar_cons, CodeFamily.Carrier.tensor_pass]
    exact h

/-- **A string of fine classes read on the boundary of the local palette.** -/
def stringWordChart (L : List FineLetter) : WordChart (LP) (stringWire d L) :=
  ⟨stringLen L, stringWord d L, 0, stringChart d L, stringChart_isometry d L⟩

variable {N : ℕ} (sort : Fin (N + 1) → Bool)

include xfer conj keep in
/-- **The passage of the list wire through a string is realisable**, in the inverse direction: from the string beside
the list wire to the list wire beside the string. -/
theorem shoreFramePassage_realisable (L : List FineLetter) :
    ((shoreFamily M).framePassage (strCar (shoreLetterCarrier M d) L) sort)ᴴ ∈ (LP).currentCodeMapBank
      (Fin.append (stringWord d L) ((shoreKindCharts M).listChart sort).side)
      (Fin.append ((shoreKindCharts M).listChart sort).side (stringWord d L))
      (Fin.append 0 ((shoreKindCharts M).listChart sort).current)
      (Fin.append ((shoreKindCharts M).listChart sort).current 0)
      (orderedProductChart (stringChart d L) ((shoreKindCharts M).listChart sort).chart)
      (orderedProductChart ((shoreKindCharts M).listChart sort).chart (stringChart d L)) := by
  have h := (kindList_framePassage_realisable M xfer sort (strCar (shoreLetterCarrier M d) L) (stringWordChart M d L)
    (fineToLocal_zero xfer (stringWire_one_mem d L)) (fun s => shoreStrCar_pass_mem M xfer d s L)).adjoint C conj keep
  unfold WordChart.Realisable at h
  rw [WordChart.tensor_chart, WordChart.tensor_chart] at h
  exact h

include xfer conj keep in
/-- **(15.keeps) for the passage of the list wire through a string**: `(P_X ⊗ 1) Φ_L = Φ_L (1 ⊗ P_X)`. -/
theorem shoreFrame_keeps_gradeZeroProj (L : List FineLetter) :
    (gradeZeroProj d L ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ)) *
        (shoreFamily M).framePassage (strCar (shoreLetterCarrier M d) L) sort =
      (shoreFamily M).framePassage (strCar (shoreLetterCarrier M d) L) sort *
        ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ gradeZeroProj d L) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData (LP) := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have : Nonempty ((shoreFamily M).Tup sort) := ⟨fun i => M.pt (sort i)⟩
  have hrow : ∀ (L' : List FineLetter) (t : Bool), CarrierRowUnit ((strCar (shoreLetterCarrier M d) L').pass t) := by
    intro L'
    induction L' with
    | nil =>
      intro t u w a
      change ∑ x, passageBlock ((CodeFamily.Carrier.unitC (shoreFamily M)).pass t) w u x a = _
      rw [CodeFamily.Carrier.unitC_block]
      cases a
      by_cases h : w = u
      · subst h
        simp only [Fintype.univ_unit, Finset.sum_singleton, ↓reduceIte, Matrix.one_apply_eq]
      · simp only [Fintype.univ_unit, Finset.sum_singleton, ite_eq_right h, ite_eq_right (Ne.symm h),
          Matrix.zero_apply]
    | cons l L' ih =>
      intro t
      rw [strCar_cons]
      refine CodeFamily.Carrier.carrierRowUnit_tensor _ _ (fun t' => ?_) ih t
      obtain ⟨b, du⟩ := l
      cases b
      · exact M.DL_rowUnit t'
      · exact M.DR_rowUnit t'
  exact framePassage_keeps_of_mem sort (LP) Ad _ _ ((shoreKindCharts M).listChart sort).chart
    ((shoreKindCharts M).listChart sort).iso (kindList_one_realisable M xfer sort) L
    (C.finite_markedRays_of_rawType finite _) _ (hrow L) (shoreFramePassage_realisable M xfer conj keep d sort L)
    (gradeZeroProj_herm d L) (gradeZeroProj_idem d L) (stringRealisable_gradeZeroProj xfer L) (gradeZeroProj_ones d L)

include xfer conj keep in
/-- **(15.keeps) for the numbering wire of the classes** (Lemma 15.44(iii)): the right action of the numberings of
the classes, carried across a string, commutes with `1 ⊗ P_X` on all of `𝒩 ⊗ X`. -/
theorem shoreNumR_gradeZeroProj {n : ℕ} (srt : Fin (n + 2) → Bool) {k : ℕ} (R : (shoreFamily M).SlotResolution srt k) (L : List FineLetter) (m : Fin k) :
    shoreNumR R L m * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ gradeZeroProj d L) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ gradeZeroProj d L) * shoreNumR R L m :=
  frameNumR_comm_of_keeps R (shoreLetterCarrier M d) L (gradeZeroProj_herm d L)
    (shoreFrame_keeps_gradeZeroProj M xfer conj keep d srt L) m

include xfer conj keep in
/-- **(15.keeps) for the passage of one outer code through a string**: `P_X` commutes with every block of the
passage of an outer code through the string. -/
theorem shoreStrCar_blocks_gradeZeroProj (s : Bool) (L : List FineLetter) (a c : (shoreFamily M).X s) :
    gradeZeroProj d L * passageBlock ((strCar (shoreLetterCarrier M d) L).pass s) a c =
      passageBlock ((strCar (shoreLetterCarrier M d) L).pass s) a c * gradeZeroProj d L := by
  have h := (keeps_iff_blocks_comm _ _).mp
    (shoreFrame_keeps_gradeZeroProj M xfer conj keep d (fun _ : Fin 1 => s) L) (fun _ => a) (fun _ => c)
  simpa only [CodeFamily.framePassage, Opened.passageBlock_cablePass, Opened.cableBlocks_succ, Opened.cableBlocks,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one] using h

end SymPlGH.Paper.Section15Steps
