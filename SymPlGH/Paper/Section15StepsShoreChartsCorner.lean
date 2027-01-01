module

public import SymPlGH.Paper.Section15StepsShoreChartsMembers
public import SymPlGH.Evaluation.Odd.Record.PaletteRanges

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11: the corner wire on one letter, at the charts of the shores

The pieces of the passage of the fine classes of rows through a string of one letter returning to the place
(Lemma 15.38, the corner wire `Y ⊆ V` and its dual `Ȳ ⊆ Vᵛ`) as realisable maps at the charts of the shores:

* `cornerWord`, `cornerSource`: the corner wire on the letter `b` and its inclusion into the leg;
* `cornerSource_realisable`, `listCornerPass_realisable`: the inclusion, and the passage of the fine classes
  of rows through the list wire and the corner wire (`c` on `V`, its mate on `Vᵛ`);
* `listLeft_place_realisable`: the left multiplication by the place projection;
* `toSingleString`, `toSingleString_realisable`: a leg is the string of that one leg.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))


/-! ### The corner wire on one letter -/

/-- The source of the corner wire on the letter `b`: `U_m` on `V`, `Ū_m` on `Vᵛ`. -/
def cornerSource (b : Bool) : Matrix (Fin q) pair.rightSupport ℂ :=
  cond b S.charts.right.maskedSource (S.charts.right.maskedSource.map star)

/-- **The corner wire `Y ⊆ V`** (`true`) and its dual `Ȳ ⊆ Vᵛ` (`false`), read by the pin of the leg and the masked
source (its conjugate on `Vᵛ`). -/
def cornerWord (b : Bool) : WordChart (FramedCyclicPresentation.localPalette D period) pair.rightSupport :=
  ⟨1, fun _ => false, fun _ => (shoreKindCharts M).legCurrent b,
    (shoreKindCharts M).legChart b * cornerSource (S := S) b,
    by cases b
       · exact yBar_iso M
       · exact y_iso M⟩

include xfer roots conj keep in
/-- **The inclusion of the corner wire into its leg is realisable.** -/
theorem cornerSource_realisable (positive : 0 < q) (b : Bool) :
    (cornerWord M b).Realisable ((shoreKindCharts M).legWord b) (cornerSource (S := S) b) := by
  have hP : cornerSource (S := S) b * (cornerSource (S := S) b)ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank ((shoreKindCharts M).legWord b).side
        ((shoreKindCharts M).legWord b).side ((shoreKindCharts M).legWord b).current
        ((shoreKindCharts M).legWord b).current ((shoreKindCharts M).legWord b).chart
        ((shoreKindCharts M).legWord b).chart := by
    cases b
    · have e : cornerSource (S := S) false * (cornerSource (S := S) false)ᴴ = (Corner.cornerZ S.charts)ᵀ := by
        ext i j
        simp only [cornerSource, cond_false, Corner.cornerZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.map_apply, Matrix.transpose_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]
      exact cornerZT_mem M xfer roots conj keep positive
    · exact cornerZ_mem M xfer roots conj keep positive
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeIn
    ((shoreKindCharts M).legWord b).iso hP
    (legWord_wire (M := M) C positive b)
  rw [Matrix.one_mul] at h
  exact h

include xfer roots conj keep in
/-- **The passage of the fine classes of rows through the list wire and the corner wire is realisable**: the
exchange with the list, then `c` (on `V`) or its mate `c̄` (on `Vᵛ`). -/
theorem listCornerPass_realisable (positive : 0 < q)
    (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left) (N : ℕ) (b : Bool) :
    ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor
        (cornerWord M b))).Realisable
      ((((shoreKindCharts M).listChart (listR (N + 1))).tensor (cornerWord M b)).tensor (shoreFineWires M d).wordL)
      (listPass (shoreFamily M) (listR (N + 1))
        (cond b (Corner.cornerPass M) (SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPass M)))) := by
  have hc : cond b (Corner.cornerPass M) (SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPass M)) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (leftHostAL M).word) (cornerWord M b).side)
        (Fin.append (cornerWord M b).side (shores (leftHostAL M).word))
        (Fin.append (currents (leftHostAL M).word) (cornerWord M b).current)
        (Fin.append (cornerWord M b).current (currents (leftHostAL M).word))
        (orderedProductChart (dChart M) (cornerWord M b).chart)
        (orderedProductChart (cornerWord M b).chart (dChart M)) := by
    cases b
    · exact mateCornerPass_mem M xfer conj keep
    · exact cornerPass_mem M xfer conj keep
  have hw : (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (cornerWord M b).side
        (cornerWord M b).side (cornerWord M b).current (cornerWord M b).current (cornerWord M b).chart
        (cornerWord M b).chart := by
    cases b
    · exact yBar_wire M xfer roots conj keep positive
    · exact y_wire M xfer roots conj keep positive
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
    (d_iso M) (list_iso M N) (cornerWord M b).iso (list_exchange_mem M xfer conj keep N) hc (list_wire M xfer N) hw
  rw [leftHostAL_currents] at h
  rw [← cableListChart_eq M (listR (N + 1)), fineWordL_eq M d]
  exact h

include xfer roots in
/-- **The left multiplication by the place projection is realisable** on the list wire. -/
theorem listLeft_place_realisable (N : ℕ) (r : Fin (N + 1)) :
    ((shoreKindCharts M).listChart (listR (N + 1))).Realisable ((shoreKindCharts M).listChart (listR (N + 1)))
      (listLeft (shoreFamily M) (listR (N + 1))
        (placeOne (shoreFamily M) (listR (N + 1)) r S.charts.right.referenceClass)) := by
  rw [← cableListChart_eq M (listR (N + 1))]
  exact list_leftMul_mem M xfer roots N _ (list_point_mem M xfer roots N r)

/-- The identification `Y = Y ⊗ ℂ` of a leg with the string of that one leg. -/
def toSingleString (b : Bool) : Matrix (strType q [b]) (Fin q) ℂ :=
  Matrix.of fun p y => if p.1 = y then 1 else 0

/-- **A leg is the string of that one leg.** -/
theorem toSingleString_realisable (positive : 0 < q) (b : Bool) :
    ((shoreKindCharts M).legWord b).Realisable ((shoreKindCharts M).legString [b]) (toSingleString (q := q) b) := by
  have h := legWord_wire (M := M) C positive b
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
    (u' := ((shoreKindCharts M).legWord b).side) (v' := ((shoreKindCharts M).legString [b]).side)
    (p' := ((shoreKindCharts M).legWord b).current) (q' := ((shoreKindCharts M).legString [b]).current)
    rfl (by funext i; fin_cases i; rfl) rfl (by funext i; fin_cases i; rfl)
    (Equiv.refl _) (Equiv.prodPUnit _) (A' := ((shoreKindCharts M).legWord b).chart)
    (B' := ((shoreKindCharts M).legString [b]).chart) (by ext; rfl)
    (by
      ext w ⟨x, u⟩
      change (shoreKindCharts M).legChart b (w ∘ Fin.cast _) x =
        (shoreKindCharts M).legChart b (fun i => w (Fin.castAdd 0 i)) x * 1
      rw [mul_one]; rfl)
  have e : (toSingleString (q := q) b) =
      (1 : Matrix (Fin q) (Fin q) ℂ).submatrix (Equiv.prodPUnit (Fin q)) (Equiv.refl _) := by
    ext ⟨x, u⟩ y
    rfl
  unfold WordChart.Realisable
  rw [e]
  exact h2

end SymPlGH.Paper.Section15Steps
