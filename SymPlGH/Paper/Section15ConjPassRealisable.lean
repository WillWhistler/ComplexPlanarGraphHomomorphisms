module

public import SymPlGH.Paper.Section15LiftedMapsRealisable
public import SymPlGH.Paper.Section15ConjPass

/-!
# The conjugate passages are realisable

The entrywise conjugate `ū` of the passage of Lemma 15.26 is realisable: realisable maps are closed under
conjugation, with the conjugate charts, and the charts of the fine wires are real. Hence the generator `passConj`
of `FineMapC` (Lemma 15.66) is realisable on the strings of fine classes.

* `finePassConj_realisable`, **`strPassConj_realisable`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record MarkedRectangularOperator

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
/-- **The conjugate of the passage of Lemma 15.26 is realisable.** -/
theorem finePassConj_realisable (i j : Bool) :
    ((fineWordAt M d i).tensor (fineWordAt M d j)).Realisable ((fineWordAt M d j).tensor (fineWordAt M d i))
      ((finePass d i j).map (starRingEnd ℂ)) := by
  have h : finePass d i j ∈ M.X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i)
      (fun _ : Fin 1 => d.F.shore j)) (Fin.append (fun _ : Fin 1 => d.F.shore j) (fun _ : Fin 1 => d.F.shore i))
      0 0 (orderedProductChart (d.F.chart i) (d.F.chart j)) (orderedProductChart (d.F.chart j) (d.F.chart i)) :=
    ⟨(d.F.exchange i j).placement, (d.F.exchange i j).scale, (d.F.exchange i j).scaleLive, (d.F.exchange i j).read⟩
  have hc := M.X.palette.currentCodeMapBank_conjugate M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right h
  simp only [neg_zero] at hc
  rw [FineCodeData.map_conj_orderedProductChart, FineCodeData.map_conj_orderedProductChart,
    FineCodeData.chart_map_conj, FineCodeData.chart_map_conj] at hc
  have h' := fineToLocal_zero xfer hc
  show (finePass d i j).map (starRingEnd ℂ) ∈ (LP).currentCodeMapBank _ _ (Fin.append 0 0) (Fin.append 0 0) _ _
  simp only [SymPlGH.finAppend_zero_zero]
  exact h'

include xfer conj keep in
/-- **The conjugate passage `ū` is realisable** on the strings of fine classes. -/
theorem strPassConj_realisable (i j : Bool) :
    (stringWC M (d := d) [(i, false), (j, false)]).Realisable (stringWC M (d := d) [(j, false), (i, false)])
      ((strPass d i j).map (starRingEnd ℂ)) := by
  rw [stringWC_cons, stringWC_cons, stringWC_cons, stringWC_cons, stringWC_nil]
  have hi := fineWordAt_wire M xfer (d := d) i
  have hj := fineWordAt_wire M xfer (d := d) j
  have u1 := hi.tensor hj.unitRight_symm
  have u2 := hj.tensor (hi.unitRight C conj keep)
  refine ((u1.comp (finePassConj_realisable M xfer d i j)).comp u2).of_eq ?_
  ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x₁, x₂, ⟨⟩⟩
  simp [coordRelabel_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    strPass, stringWireCons]
  rfl

end SymPlGH.Paper.Section15Steps
