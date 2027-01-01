module

public import SymPlGH.Paper.Section15StepsLifts
public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices
public import SymPlGH.Evaluation.Odd.Fine.CodeData
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType
public import SymPlGH.Problem.Placed.PlacedCyclicClassCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wires of Part D at the matrices of the shores

At the matrices `M` of the shores of a support pair, the wires of Part D are read on the boundary
of the local palette `FramedCyclicPresentation.localPalette D period`, where the two passages of the
coarse label wires through a leg carry the same current (the charge of its grade, reduced modulo the
period):

* the coarse label wires of rows (`false`, on a left leg of degree zero) and of columns (`true`, on a
  right leg of degree zero), the ranges of the isometries `J` of the class numberings, read through
  the pin charts of the two sides;
* the leg `V = L_1` (`true`) and its dual `L_{-1}` (`false`), on a left terminal at the charge of the
  grades `1` and `period - 1`, with the passages of the coarse label wires through them (`M.L1`,
  `M.Lv`).

`shoreKindCharts M`: this datum. `WordChart.tensor_chart`: the chart of two wires side by side is the
ordered product chart of the palette.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Matrix Kronecker ComplexOrder

/-- The chart of two wires side by side is the ordered product chart of the palette. -/
theorem WordChart.tensor_chart {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (A : WordChart R X) (B : WordChart R Y) :
    (A.tensor B).chart = orderedProductChart A.chart B.chart := by
  ext w p
  rfl

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- The chart of the coarse label wire of rows, on a left leg of degree zero. -/
def shoreChartL (M : pair.ShoreMatrices C finite charts) :
    Matrix (Fin 1 → Fin q ⊕ Fin q) ((outerCodeFamily _ _ M.hL M.hR).X false) ℂ :=
  physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion

/-- The chart of the coarse label wire of columns, on a right leg of degree zero. -/
def shoreChartR (M : pair.ShoreMatrices C finite charts) :
    Matrix (Fin 1 → Fin q ⊕ Fin q) ((outerCodeFamily _ _ M.hL M.hR).X true) ℂ :=
  physicalPinChart (controlEmbedding q q) * charts.right.classInclusion

theorem chart_mul_iso {A B E : Type} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq E]
    (J : Matrix A B ℂ) (U : Matrix B E ℂ) (hJ : Jᴴ * J = 1) (hU : Uᴴ * U = 1) : (J * U)ᴴ * (J * U) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hU]

theorem shoreChartL_iso (M : pair.ShoreMatrices C finite charts) : (shoreChartL M)ᴴ * shoreChartL M = 1 :=
  chart_mul_iso _ _ (physicalPinChart_isometry _) charts.left.classInclusion_isometry

theorem shoreChartR_iso (M : pair.ShoreMatrices C finite charts) : (shoreChartR M)ᴴ * shoreChartR M = 1 :=
  chart_mul_iso _ _ (physicalPinChart_isometry _) charts.right.classInclusion_isometry

/-- **The passage through `L_{-1}` is the mate of the passage through `L_1`**, read off the cup of
the leg (06 Q182(a)). -/
theorem shore_legMate (M : pair.ShoreMatrices C finite charts) (s : Bool) :
    M.Lv.pass s = SymPlGH.Paper.StepsDualYB.mate (M.L1.pass s) := by
  refine mate_of_cup (M.L1.magic s) fun a b => ?_
  have h := M.cup_hom s a b
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage] at h
  rw [show passageBlock ((CodeFamily.Carrier.unitC (outerCodeFamily _ _ M.hL M.hR)).pass s) a b =
    if a = b then 1 else 0 from coordinateCodeExchange_block a b] at h
  have hU : ∀ p : Fin q × Fin q,
      (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ : Matrix (Fin q × Fin q) Unit ℂ)
        p () = if p.1 = p.2 then 1 else 0 := by
    rintro ⟨u, w⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · by_cases huw : u = w
      · subst huw; simp [coordinateCopy, CodeFamily.Carrier.onesRow]
      · simp [coordinateCopy, CodeFamily.Carrier.onesRow, Prod.ext_iff, huw, Ne.symm huw]
    · intro c _ hc
      simp [coordinateCopy, Prod.ext_iff, Ne.symm hc]
    · simp
  ext x y
  have e := congrFun (congrFun h (x, y)) ()
  have lhs : ((∑ h, passageBlock (M.L1.pass s) h b ⊗ₖ passageBlock (M.Lv.pass s) a h) *
      (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ) :
        Matrix (Fin q × Fin q) Unit ℂ) (x, y) () =
      ∑ h, ∑ z, passageBlock (M.L1.pass s) h b x z * passageBlock (M.Lv.pass s) a h y z := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hU, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [lhs] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [e]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, if_pos rfl]; simp [hU, Matrix.one_apply]
  · rw [if_neg hab, if_neg hab]; simp

/-- **The wires of Part D at the matrices of the shores**: the coarse label wires of rows and of
columns on the legs of degree zero of the two sides, and the leg `V = L_1` and its dual, with the
passages of the coarse label wires through them. -/
def shoreKindCharts (M : pair.ShoreMatrices C finite charts) :
    KindCharts (FramedCyclicPresentation.localPalette D period) (outerCodeFamily _ _ M.hL M.hR) q where
  kindSide b := b
  kindCurrent _ := 0
  kindChart b := Bool.rec (motive := fun b => Matrix (Fin 1 → Fin q ⊕ Fin q)
    ((outerCodeFamily _ _ M.hL M.hR).X b) ℂ) (shoreChartL M) (shoreChartR M) b
  kindIso b := by
    cases b
    · exact shoreChartL_iso M
    · exact shoreChartR_iso M
  legSide _ := false
  legCurrent b := Bool.rec
    (PlacedMaskedHadamardForm.leftCyclicCharge (FramedCyclicPresentation.localPalette D period) (period - 1))
    (PlacedMaskedHadamardForm.leftCyclicCharge (FramedCyclicPresentation.localPalette D period) 1) b
  legChart _ := physicalPinChart (leftColourEmbedding q q)
  legIso _ := physicalPinChart_isometry _
  legCarrier b := Bool.rec M.Lv M.L1 b
  legMate s := shore_legMate M s

/-- **The fine wires at the matrices of the shores**: the fine classes of rows (`false`) and of
columns (`true`) of a fine code datum, each on one terminal of its side with its chart, and the
passage of the fine classes of rows through those of columns (Lemma 15.26). -/
def shoreFineWires (M : pair.ShoreMatrices C finite charts)
    (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) :
    FineWires (FramedCyclicPresentation.localPalette D period) where
  SL := pair.rightSupport
  SR := pair.leftSupport
  wordL := WordChart.mk 1 (fun _ => d.F.shore false) 0 (d.F.chart false) (d.F.isometry false)
  wordR := WordChart.mk 1 (fun _ => d.F.shore true) 0 (d.F.chart true) (d.F.isometry true)
  cross := (d.F.exchange false true).exchange

/-- **Finite type at every boundary** of the local palette: the input of (P). -/
theorem shore_finite (M : pair.ShoreMatrices C finite charts) {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.rays (FramedCyclicPresentation.localPalette D period) word).Finite :=
  C.finite_markedRays_of_rawType finite word

/-- **(P) for the realisable maps between strings with lists adjoined at the shores**: a positive
semidefinite realisable map of `𝒩 ⊗ T` to itself is `0` or a positive multiple of an orthogonal
projection. -/
theorem shore_realisable_projection (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (T : List Bool)
    {f : Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup sort) × strType q T)
      (((outerCodeFamily _ _ M.hL M.hR).Tup sort) × strType q T) ℂ}
    (hf : (shoreKindCharts M).Realisable sort T T f) (psd : f.PosSemidef) :
    f = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ P, IsOrthProjection P ∧ f = (c : ℂ) • P :=
  WordChart.realisable_projection _ (shore_finite M _) hf psd

end SymPlGH.Paper.Section15Steps
