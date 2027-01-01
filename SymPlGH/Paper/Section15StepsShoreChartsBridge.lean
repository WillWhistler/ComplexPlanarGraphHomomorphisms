module

public import SymPlGH.Paper.Section15StepsLegCupFacts
public import SymPlGH.Paper.Section15StepsWordChartBank
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMembers
public import SymPlGH.Evaluation.Odd.Record.LegsX.PairWire
public import SymPlGH.Evaluation.Odd.Typed.Cyclic

/-!
# Section 15.11: members of the bank of the local palette at the charts of the shores

* `kindList_wire`: the identity of the list wire, at the charts of the coarse label wires on legs of degree
  zero, is a member of the bank of the local palette (each number by the identity of its outer code).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

theorem append_cast_zero {α : Type} {N : ℕ} (x₀ : Fin 1 → α) (x : Fin N → α) (h : N + 1 = 1 + N) :
    Fin.append x₀ x (Fin.cast h 0) = x₀ 0 := by
  rw [show Fin.cast h 0 = Fin.castAdd N 0 from Fin.ext rfl, Fin.append_left]

theorem append_cast_succ {α : Type} {N : ℕ} (x₀ : Fin 1 → α) (x : Fin N → α) (h : N + 1 = 1 + N) (j : Fin N) :
    Fin.append x₀ x (Fin.cast h j.succ) = x j := by
  rw [show Fin.cast h j.succ = Fin.natAdd 1 j from Fin.ext (by simp [Nat.add_comm]), Fin.append_right]

theorem outerCodeChart_eq_kindChart (b : Bool) :
    outerCodeChart charts b = (shoreKindCharts M).kindChart b := by
  cases b <;> rfl

/-- The chart of the list wire on `N + 1` numbers: the chart of the first number beside that of the others. -/
theorem kindList_chart_succ {N : ℕ} (sort : Fin (N + 1) → Bool) :
    (orderedProductChart ((shoreKindCharts M).kindChart (sort 0))
        ((shoreKindCharts M).listChart (fun i : Fin N => sort i.succ)).chart).submatrix
      (fun pins => pins ∘ Fin.cast (Nat.add_comm N 1).symm) (Fin.consEquiv (fun i => (shoreFamily M).X (sort i))).symm =
    ((shoreKindCharts M).listChart sort).chart := by
  ext w z
  simp only [Matrix.submatrix_apply, orderedProductChart, Matrix.kroneckerMap_apply, KindCharts.listChart,
    Matrix.of_apply, Fin.prod_univ_succ, Fin.appendEquiv_symm_apply, Fin.consEquiv_symm_apply, Function.comp_apply,
    id]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
  · congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    show w (Fin.cast _ (Fin.castAdd N 0)) = w 0
    first | rfl | (congr 1; exact Fin.ext (by simp))
  · congr 1
    funext x
    show w (Fin.cast _ (Fin.natAdd 1 i)) = w i.succ
    congr 1
    exact Fin.ext (by simp [Nat.add_comm])

/-- **The identity of the list wire is a member** at the charts of the coarse label wires. -/
theorem kindList_wire (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q) :
    ∀ {N : ℕ} (sort : Fin N → Bool),
    (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        ((shoreKindCharts M).listChart sort).side ((shoreKindCharts M).listChart sort).side
        ((shoreKindCharts M).listChart sort).current ((shoreKindCharts M).listChart sort).current
        ((shoreKindCharts M).listChart sort).chart ((shoreKindCharts M).listChart sort).chart
  | 0, sort => by
    have uniq : ∀ z z' : CodeFamily.Tup (shoreFamily M) sort, z = z' := fun z z' => funext fun i => i.elim0
    let e : CodeFamily.Tup (shoreFamily M) sort ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => fun i => i.elim0, left_inv := fun z => uniq _ _,
        right_inv := fun _ => rfl }
    have h := one_mem_bank_pinChart (thetaData C positive) (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))) e
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
      (u' := ((shoreKindCharts M).listChart sort).side) (v' := ((shoreKindCharts M).listChart sort).side)
      (p' := ((shoreKindCharts M).listChart sort).current) (q' := ((shoreKindCharts M).listChart sort).current)
      (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0)
      (Equiv.refl _) (Equiv.refl _) (A' := ((shoreKindCharts M).listChart sort).chart)
      (B' := ((shoreKindCharts M).listChart sort).chart)
      (by ext w z; rfl) (by ext w z; rfl)
    simpa using h2
  | N + 1, sort => by
    have h0 := outerCode_wire xfer charts (sort 0)
    rw [outerCodeChart_eq_kindChart (M := M)] at h0
    have ih := kindList_wire xfer positive (fun i : Fin N => sort i.succ)
    have hp := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel h0 ih
    rw [Matrix.one_kronecker_one] at hp
    have hcast : N + 1 = 1 + N := Nat.add_comm N 1
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts hp hcast hcast
      (u' := ((shoreKindCharts M).listChart sort).side) (v' := ((shoreKindCharts M).listChart sort).side)
      (p' := ((shoreKindCharts M).listChart sort).current) (q' := ((shoreKindCharts M).listChart sort).current)
      (by funext i; refine Fin.cases ?_ (fun j => ?_) i
          · exact append_cast_zero _ _ hcast
          · exact append_cast_succ _ _ hcast j)
      (by funext i; refine Fin.cases ?_ (fun j => ?_) i
          · exact append_cast_zero _ _ hcast
          · exact append_cast_succ _ _ hcast j)
      (by funext i; refine Fin.cases ?_ (fun j => ?_) i
          · exact append_cast_zero _ _ hcast
          · exact append_cast_succ _ _ hcast j)
      (by funext i; refine Fin.cases ?_ (fun j => ?_) i
          · exact append_cast_zero _ _ hcast
          · exact append_cast_succ _ _ hcast j)
      (Fin.consEquiv (fun i => (shoreFamily M).X (sort i))).symm
      (Fin.consEquiv (fun i => (shoreFamily M).X (sort i))).symm
      (A' := ((shoreKindCharts M).listChart sort).chart) (B' := ((shoreKindCharts M).listChart sort).chart)
      (kindList_chart_succ sort) (kindList_chart_succ sort)
    convert h2 using 1
    ext a b
    rw [Matrix.submatrix_apply]
    by_cases h : a = b
    · subst h; simp
    · have h' := (Equiv.injective (Fin.consEquiv fun i => (shoreFamily M).X (sort i)).symm).ne h
      simp [Matrix.one_apply, h, h']

/-! ### The caps of a leg -/

/-- The cap `∑ₓ ēₓ ⊗ eₓ ↦ 1` of two letters, as a matrix. -/
def pinCap : Matrix Unit (Fin q × Fin q) ℂ := Matrix.of fun _ yy => if yy.1 = yy.2 then 1 else 0

/-- **The cap of two left letters of opposite currents is a member** at their pin charts: the adjoint of
the bent strand. -/
theorem pinCap_mem (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (u v : (FramedCyclicPresentation.localPalette D period).PortCurrent) (huv : v = -u) :
    (pinCap : Matrix Unit (Fin q × Fin q) ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.tensor (.letter (false, u)) (.letter (false, v)) :
        Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (.tensor (.letter (false, u)) (.letter (false, v)) :
        Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (wordPinChart (.tensor (.letter (false, u)) (.letter (false, v))))
      (wordPinChart (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) := by
  subst huv
  have h := cupMat_mem_pin (thetaData Cy positive) false u
  have h' := local_adjoint Cy conj keep h
  convert h' using 1
  ext a yy
  simp [pinCap, Matrix.conjTranspose_apply, apply_ite star]

theorem legCurrent_not (b : Bool) [NeZero period] :
    (shoreKindCharts M).legCurrent (!b) = -(shoreKindCharts M).legCurrent b := by
  have h := baseCurrent_left_pred_neg (D := D) (period := period)
  cases b
  · show baseCurrent D period false 1 = -baseCurrent D period false (period - 1)
    rw [h, neg_neg]
  · exact h

/-! ### The identities of the wires at the shores -/

/-- **The identity of a leg is a member** at its pin chart. -/
theorem legWord_wire (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (b : Bool) :
    ((shoreKindCharts M).legWord b).Realisable ((shoreKindCharts M).legWord b) 1 := by
  have h := one_mem_bank_pinChart (thetaData Cy positive)
    (.letter (false, (shoreKindCharts M).legCurrent b) :
      Word (Letter (FramedCyclicPresentation.localPalette D period))) (Equiv.refl _)
  exact h

/-- **The identity of a string of legs is a member.** -/
theorem legString_wire (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    ∀ T : List Bool, ((shoreKindCharts M).legString T).Realisable ((shoreKindCharts M).legString T) 1
  | [] => by
    have h := one_mem_bank_pinChart (thetaData Cy positive)
      (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))) (Equiv.refl _)
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
      (u' := ((shoreKindCharts M).legString []).side) (v' := ((shoreKindCharts M).legString []).side)
      (p' := ((shoreKindCharts M).legString []).current) (q' := ((shoreKindCharts M).legString []).current)
      (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0)
      (Equiv.refl _) (Equiv.refl _) (A' := ((shoreKindCharts M).legString []).chart)
      (B' := ((shoreKindCharts M).legString []).chart) (by ext w z; rfl) (by ext w z; rfl)
    unfold WordChart.Realisable
    convert h2 using 1
    ext a b
    have hab : a = b := Subsingleton.elim (α := Unit) a b
    subst hab
    simp [Matrix.one_apply]
  | b :: T => by
    have h := (legWord_wire (M := M) Cy positive b).tensor (legString_wire Cy positive T)
    rw [Matrix.one_kronecker_one] at h
    exact h

/-- **The identity of the fine wire of rows is a member** at its chart (transferred from the fine palette). -/
theorem fineWireL_wire (xfer : FineToLocal D period M.X hl hr) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) :
    (shoreFineWires M d).wordL.Realisable (shoreFineWires M d).wordL 1 :=
  fineToLocal_zero xfer (d.F.wire false)

/-- **The identity of the fine wire of columns is a member** at its chart. -/
theorem fineWireR_wire (xfer : FineToLocal D period M.X hl hr) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) :
    (shoreFineWires M d).wordR.Realisable (shoreFineWires M d).wordR 1 :=
  fineToLocal_zero xfer (d.F.wire true)

/-- **The identity of the list wire is a member**, as a realisable map. -/
theorem listChart_wire (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q) {N : ℕ} (sort : Fin N → Bool) :
    ((shoreKindCharts M).listChart sort).Realisable ((shoreKindCharts M).listChart sort) 1 :=
  kindList_wire xfer positive sort

/-! ### The caps of a leg are realisable -/

/-- The cap of the string `[b, !b]` of legs, onto the empty string. -/
def legStringCap : Matrix (strType q []) (strType q [true, false]) ℂ :=
  Matrix.of fun _ t => if t.1 = t.2.1 then 1 else 0

/-- **The cap of a leg and its dual is realisable**, on the strings of legs. -/
theorem legStringCap_realisable (Cy : FramedCyclicPresentation D period) (positive : 0 < q) [NeZero period]
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) :
    ((shoreKindCharts M).legString [b, !b]).Realisable ((shoreKindCharts M).legString [])
      (legStringCap (q := q)) := by
  have h := pinCap_mem (D := D) (period := period) Cy positive conj keep ((shoreKindCharts M).legCurrent b)
    ((shoreKindCharts M).legCurrent (!b)) (legCurrent_not b)
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
    (u' := ((shoreKindCharts M).legString [b, !b]).side) (v' := ((shoreKindCharts M).legString []).side)
    (p' := ((shoreKindCharts M).legString [b, !b]).current) (q' := ((shoreKindCharts M).legString []).current)
    (by funext i; fin_cases i <;> rfl) (funext fun i => i.elim0) (by funext i; fin_cases i <;> rfl)
    (funext fun i => i.elim0)
    ((Equiv.prodCongr (Equiv.refl (Fin q)) (Equiv.prodPUnit (Fin q))))
    (Equiv.refl _) (A' := ((shoreKindCharts M).legString [b, !b]).chart)
    (B' := ((shoreKindCharts M).legString []).chart)
    (by
      ext w ⟨x, y, u⟩
      simp only [Matrix.submatrix_apply, wordPinChart, orderedProductChart, Matrix.kroneckerMap_apply,
        KindCharts.legString, WordChart.tensor, KindCharts.legWord, emptyWord, Matrix.of_apply,
        Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, Equiv.prodPUnit_apply, mul_one]
      rfl)
    (by ext w z; rfl)
  have e : (legStringCap (q := q) : Matrix (strType q []) (strType q [true, false]) ℂ) =
      (pinCap : Matrix Unit (Fin q × Fin q) ℂ).submatrix (Equiv.refl (strType q []))
        ((Equiv.prodCongr (Equiv.refl (Fin q)) (Equiv.prodPUnit (Fin q)))) := by
    ext u ⟨x, y, v⟩
    rfl
  unfold WordChart.Realisable
  rw [e]
  exact h2

theorem cap_eq_kron {N : ℕ} (sort : Fin N → Bool) (b : Bool) :
    ((insertVec (shoreFamily M) sort (legCupVec (q := q) [b, !b] rfl))ᴴ.submatrix Prod.fst id :
      Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q []) (CodeFamily.Tup (shoreFamily M) sort × strType q [b, !b]) ℂ) =
    (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ
      (legStringCap (q := q)) := by
  ext ⟨g, u⟩ ⟨g', x, y, v⟩
  change star (insertVec (shoreFamily M) sort (legCupVec (q := q) [b, !b] rfl) (g', (x, (y, v))) g) =
    (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) g g' *
      (if x = y then 1 else 0)
  simp only [insertVec, legCupVec, Matrix.of_apply, Matrix.one_apply]
  by_cases hg : g' = g
  · subst hg; by_cases hxy : x = y <;> simp [hxy]
  · simp [hg, Ne.symm hg]

/-- **The caps of a leg are realisable** (`capRealisable_statement`). -/
theorem capRealisable {N : ℕ} (sort : Fin N → Bool) : capRealisable_statement M sort := by
  intro hl hr xfer positive hper conj keep
  haveI : NeZero period := ⟨Nat.pos_iff_ne_zero.mp hper⟩
  have hb := fun b : Bool => (listChart_wire (M := M) xfer positive sort).tensor
    (legStringCap_realisable (M := M) C positive conj keep b)
  refine ⟨?_, ?_⟩
  · have e := cap_eq_kron (M := M) sort false
    unfold cap
    exact e ▸ hb false
  · have e := cap_eq_kron (M := M) sort true
    unfold cap'
    exact e ▸ hb true

end SymPlGH.Paper.Section15Steps
