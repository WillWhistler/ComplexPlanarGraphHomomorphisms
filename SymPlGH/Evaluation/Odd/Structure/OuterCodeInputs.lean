module

public import SymPlGH.Evaluation.Odd.Structure.ClassMeanBank
public import SymPlGH.Evaluation.Odd.Typed.ChargeCoupons
public import SymPlGH.Even.Direct.Even.EvenRouteFrameProduct
public import SymPlGH.Problem.Masked.MaskedNeutralSelfPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code inputs of the outer codes at their class charts

Section 13 (a code `D` has an orthonormal basis with product `μ(e_i ⊗ e_j) = [i=j] e_i` and unit `η = Σ e_i`,
all of its structure maps actual), Corollary 15.10 (the class projection of the right outer code is actual).

The right outer code `O_R` is placed on one right port at current zero, with the chart `J = K C` of its
classes (`K = rightPinChart q`, `C` the class inclusion). Its identity at `J` is a bank member
(Corollary 15.10, `classMean_mem_bank`). From it:

* `copyProduct_eq`: the COPY product of a finite set is the adjoint of the coordinate copy.
* `currentCodeMapBank_of_smul_read`: a bank member scaled by the image of a nonzero field element is a
  bank member.
* `currentCodeMapBank_rightAllOnes`: the all-ones state of one right port at current zero (the bare
  point gadget) is a bank member at the colour chart.
* `currentCodeMapBank_classRestrict`: the class restriction `Cᴴ` from the colour chart to the class chart
  is the same actual map as the class identity.
* `currentCodeMapBank_rightClassUnit`, `currentCodeMapBank_leftClassUnit`: the unit `Σ_d e_d` of each outer
  code at its class chart is a bank member, given a field element reading the class mass `|S| · s_S` of
  the class columns (the left one through the exchange of shores).
* `currentCodeMapBank_rightClassSelfPassage`: the self-passage of the right outer code (the self-crossing
  of `outerCodeFamily` at the right sort) is a bank member at the ordered product of its class charts.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open scoped Classical Matrix

/-- The COPY product of a finite set is the adjoint of the coordinate copy. -/
theorem copyProduct_eq (X : Type) [Fintype X] [DecidableEq X] :
    SymPlGH.Record.Direct.copyProduct X = (coordinateCopy (C := X))ᴴ := by
  ext z ⟨x, y⟩
  simp only [SymPlGH.Record.Direct.copyProduct, coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq]
  by_cases h : x = z ∧ y = z
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P) {I J : Type} [Fintype I] [Fintype J]

/-- A bank member scaled by the image of a nonzero field element is a bank member. -/
theorem currentCodeMapBank_of_smul_read {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {p' : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {M : Matrix J I ℂ} {t : P.field.K} (live : t ≠ 0)
    (h : P.field.complexEmbedding t • M ∈ R.currentCodeMapBank u v p p' A B) :
    M ∈ R.currentCodeMapBank u v p p' A B := by
  obtain ⟨G, s, hs, table⟩ := h
  refine ⟨G, s * t, mul_ne_zero hs live, ?_⟩
  rw [table, map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

variable {q : ℕ} {Q : Presentation q q} (R' : ResiduePalette Q)

/-- **The all-ones state of one right port at current zero is a bank member** at the colour chart: the
bare point gadget (`PlacedUnaryField.ofWord` with no marks) read as a state. -/
theorem currentCodeMapBank_rightAllOnes :
    (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) ∈ R'.currentCodeMapBank
      (shores (.empty : Word (Letter R'))) (shores (.letter ((true, 0) : Letter R')))
      (currents (.empty : Word (Letter R'))) (currents (.letter ((true, 0) : Letter R')))
      (SymPlGH.Record.Direct.emptyChart q) (rightPinChart q) := by
  let A := PlacedUnaryField.ofWord R' true []
  have neutral : R'.CurrentNeutral true (A.gadget.portCurrent 0 - 0) := by
    have h := A.compensated
    rw [ResidueBoundaryGadget.unaryCurrent_right] at h
    simp only [EffectiveProduct.markGrade, List.map_nil, List.sum_nil, Nat.cast_zero] at h
    change (A.gadget.portCurrent 0 - 0).2 = 0
    rw [sub_zero]
    exact neg_eq_zero.mp h
  let G := stateOp A.gadget (0 : R'.PortCurrent) neutral
  have h1 : G.table = (stateCore A.gadget 0 neutral).table :=
    MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have key : ∀ (y : Fin 1 → Fin q ⊕ Fin q) (x : Fin 0 → Fin q ⊕ Fin q), G.table y x = A.gadget.tensor y :=
    fun y x => by rw [h1]; exact table_stateCore A.gadget 0 neutral y x
  refine ⟨G, 1, one_ne_zero, ?_⟩
  rw [map_one, one_smul]
  funext (y : Fin 1 → Fin q ⊕ Fin q) (x : Fin 0 → Fin q ⊕ Fin q)
  change Q.field.complexEmbedding (G.table y x) =
    ((rightPinChart q * Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) *
      (SymPlGH.Record.Direct.emptyChart q)ᴴ) y x
  rw [key y x, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_one, SymPlGH.Record.Direct.emptyChart, Matrix.conjTranspose_apply, star_one]
  rcases hy : y 0 with c | c
  · have wrong : ¬ ∀ j, shoreSide (y j) = shores (.letter ((true, 0) : Letter R')) j := by
      intro h
      have := h 0
      rw [hy] at this
      simp [shores, flat, shoreSide] at this
    have z := G.table_eq_zero_of_wrong_output x y wrong
    rw [key] at z
    rw [z, map_zero]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    simp only [rightPinChart, physicalPinChart, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro e
    have := congrFun e 0
    rw [hy] at this
    exact Sum.inl_ne_inr this
  · have yeq : y = fun _ => shoreColour true c := by
      funext j
      rw [Subsingleton.elim j 0, hy]
      rfl
    have r := A.read ⟨shoreColour true c, shoreSide_shoreColour true c⟩
    rw [yeq]
    change Q.field.complexEmbedding (A.gadget.tensor (fun _ => (⟨shoreColour true c,
      shoreSide_shoreColour true c⟩ : UnmarkedUnary.Colour q q true).val)) = _
    rw [r]
    simp only [A, PlacedUnaryField.ofWord, shoreWordValue, List.map_nil, List.prod_nil, mul_one, map_one]
    rw [Finset.sum_eq_single c]
    · simp [rightPinChart, physicalPinChart, singleHostNumbering, shoreColour]
    · intro d _ hd
      simp only [rightPinChart, physicalPinChart, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      intro e
      exact hd (Sum.inr_injective (congrFun e 0)).symm
    · simp

/-- **The class restriction is actual**: the class identity at the class chart `K C`, read from the
colour chart `K`, is the restriction `Cᴴ`. -/
theorem currentCodeMapBank_classRestrict {D : Type} [Fintype D] [DecidableEq D] {C : Matrix (Fin q) D ℂ}
    (wire : (1 : Matrix D D ℂ) ∈ R'.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
      (rightPinChart q * C) (rightPinChart q * C)) :
    Cᴴ ∈ R'.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
      (rightPinChart q) (rightPinChart q * C) := by
  obtain ⟨G, s, hs, table⟩ := wire
  refine ⟨G, s, hs, ?_⟩
  rw [table, Matrix.mul_one, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The unit of the right outer code at its class chart is a bank member** (Section 13, the unit
`η = Σ e_i` is actual): the all-ones state of the right port restricted to the classes, rescaled by a
field element reading the class mass `|S| · s_S` (`s_S = |S|^{-1/2}`, the normalisation of the class
columns). -/
theorem currentCodeMapBank_rightClassUnit {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
    (CR : MaskedHadamardClassNumbering H S) (root : Q.field.K)
    (readRoot : Q.field.complexEmbedding root = hadamardClassScale S * S.card)
    (wire : (1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ) ∈
      R'.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
      (rightPinChart q * CR.classInclusion) (rightPinChart q * CR.classInclusion)) :
    SymPlGH.Record.Direct.unitColumn (Fin (Fintype.card (Fin q) / S.card)) ∈ R'.currentCodeMapBank
      (shores (.empty : Word (Letter R'))) (fun _ : Fin 1 => true)
      (currents (.empty : Word (Letter R'))) 0
      (SymPlGH.Record.Direct.emptyChart q) (rightPinChart q * CR.classInclusion) := by
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨_, CR.anchor.property⟩
  have hsc : hadamardClassScale S ≠ 0 := by
    unfold hadamardClassScale
    have : (0 : ℝ) < Real.sqrt (Fintype.card S : ℝ) := Real.sqrt_pos.mpr (by
      rw [Fintype.card_coe]; exact_mod_cast hS)
    exact_mod_cast (inv_pos.mpr this).ne'
  have rootLive : root ≠ 0 := by
    intro h
    rw [h, map_zero] at readRoot
    exact mul_ne_zero hsc (by exact_mod_cast hS.ne') readRoot.symm
  have count : ∀ d, (∑ i : Fin q, (if (CR.column i).1 = d then (1 : ℂ) else 0)) = S.card := by
    intro d
    rw [← Fintype.sum_equiv CR.column.symm (fun p => if p.1 = d then (1 : ℂ) else 0) _
      (fun p => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single d]
    · simp
    · intro d' _ h; simp [h]
    · simp
  have value : CR.classInclusionᴴ * Matrix.of (fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) =
      Q.field.complexEmbedding root • SymPlGH.Record.Direct.unitColumn (Fin (Fintype.card (Fin q) / S.card)) := by
    ext d u
    rw [readRoot, Matrix.mul_apply, Matrix.smul_apply]
    simp only [SymPlGH.Record.Direct.unitColumn, Matrix.of_apply, mul_one, Matrix.conjTranspose_apply,
      MaskedHadamardClassNumbering.classInclusion_apply, smul_eq_mul, apply_ite star, star_zero,
      hadamardClassScale_adjoint]
    rw [← count d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have ones := currentCodeMapBank_rightAllOnes R'
  have restrict := currentCodeMapBank_classRestrict R' wire
  have ones' := R'.currentCodeMapBank_recastCuts (u' := shores (.empty : Word (Letter R')))
    (v' := fun _ : Fin 1 => true) (p' := currents (.empty : Word (Letter R'))) (q' := 0)
    (A' := SymPlGH.Record.Direct.emptyChart q) (B' := rightPinChart q) ones rfl rfl rfl
    (by funext j; rfl) rfl (by funext j; rfl) (Equiv.refl Unit) (Equiv.refl (Fin q)) rfl rfl
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at ones'
  have series := R'.currentCodeMapBank_series
    (by convert physicalPinChart_isometry (singleHostNumbering
      (⟨Sum.inr, Sum.inr_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))) ones' restrict
  rw [value] at series
  exact currentCodeMapBank_of_smul_read R' rootLive series

/-- **The unit of the left outer code at its class chart is a bank member**: the right statement at the
transposed palette, read back through the exchange of shores (`currentCodeMapBank_of_transpose`). -/
theorem currentCodeMapBank_leftClassUnit {H : Matrix (Fin q) (Fin q) ℂ} {T : Finset (Fin q)}
    (CL : MaskedHadamardClassNumbering Hᵀ T) (root : Q.field.K)
    (readRoot : Q.field.complexEmbedding root = hadamardClassScale T * T.card)
    (wire : (1 : Matrix (Fin (Fintype.card (Fin q) / T.card)) (Fin (Fintype.card (Fin q) / T.card)) ℂ) ∈
      R'.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
      ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id)
      ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id)) :
    SymPlGH.Record.Direct.unitColumn (Fin (Fintype.card (Fin q) / T.card)) ∈ R'.currentCodeMapBank
      (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => false) (Fin.elim0 : Fin 0 → R'.PortCurrent) 0
      ((SymPlGH.Record.Direct.emptyChart q).submatrix (fun x => Sum.swap ∘ x) id)
      ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id) := by
  have back : ∀ {n : ℕ} (z : Fin n → Fin q ⊕ Fin q), Sum.swap ∘ (Sum.swap ∘ z) = z := fun z => by
    funext j; simp
  have wireT := ResiduePalette.currentCodeMapBank_swapShores wire
  have wireT' := R'.transpose.currentCodeMapBank_recastCuts (u' := fun _ : Fin 1 => true)
    (v' := fun _ : Fin 1 => true) (p' := 0) (q' := 0)
    (A' := rightPinChart q * CL.classInclusion) (B' := rightPinChart q * CL.classInclusion) wireT rfl rfl
    (by funext j; rfl) (by funext j; rfl) (by funext j; rfl) (by funext j; rfl)
    (Equiv.refl _) (Equiv.refl _)
    (by ext z d; simp [Matrix.submatrix_apply, back]) (by ext z d; simp [Matrix.submatrix_apply, back])
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at wireT'
  have unitT := currentCodeMapBank_rightClassUnit R'.transpose CL root readRoot wireT'
  have back' := ResiduePalette.currentCodeMapBank_of_transpose unitT
  have fin := R'.currentCodeMapBank_recastCuts (u' := (Fin.elim0 : Fin 0 → Bool)) (v' := fun _ : Fin 1 => false)
    (p' := (Fin.elim0 : Fin 0 → R'.PortCurrent)) (q' := 0)
    (A' := (SymPlGH.Record.Direct.emptyChart q).submatrix (fun x => Sum.swap ∘ x) id)
    (B' := (rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id)
    back' rfl rfl (by funext j; exact j.elim0) (by funext j; rfl)
    (by funext j; exact j.elim0) (by funext j; rfl) (Equiv.refl _) (Equiv.refl _) rfl rfl
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at fin
  exact fin

/-- **The self-passage of the right outer code at its class chart is a bank member** (Theorem 15.11, the
outer code passes itself; Section 13 at `s = t`): the placed neutral passage of the code through
the right letter (`PlacedNeutralClassRectangle.mem_currentBank`) restricted on the passed letter to the
classes by the class mean (`currentCodeMapBank_restrictCarrier`). This is the self-crossing of
`outerCodeFamily` at the right sort (`SupportFinePalette.outerSelfLaws`). -/
theorem currentCodeMapBank_rightClassSelfPassage {S : Finset (Fin q)}
    (C : MaskedHadamardClassNumbering (Matrix.of fun a b : Fin q => Q.field.complexEmbedding (Q.block a b)) S)
    (G : PlacedNeutralClassRectangle (P := Q) (S := S) C R')
    (wire : (1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ) ∈
      R'.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
      (rightPinChart q * C.classInclusion) (rightPinChart q * C.classInclusion)) :
    restrictBetweenCurrentCharts C.classInclusion C.classInclusion C.neutralPassage ∈ R'.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
      (Fin.append (0 : Fin 1 → R'.PortCurrent) 0) (Fin.append (0 : Fin 1 → R'.PortCurrent) 0)
      (orderedProductChart (rightPinChart q * C.classInclusion) (rightPinChart q * C.classInclusion))
      (orderedProductChart (rightPinChart q * C.classInclusion) (rightPinChart q * C.classInclusion)) := by
  have kIso : (rightPinChart q)ᴴ * rightPinChart q = 1 := by
    convert physicalPinChart_isometry (singleHostNumbering (⟨Sum.inr, Sum.inr_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))
  have wIso : (rightPinChart q * C.classInclusion)ᴴ * (rightPinChart q * C.classInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rightPinChart q)ᴴ, kIso,
      Matrix.one_mul, C.classInclusion_isometry]
  have projection : C.classInclusion * C.classInclusionᴴ ∈ R'.currentCodeMapBank
      (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0 (rightPinChart q) (rightPinChart q) := by
    obtain ⟨G', s, hs, table⟩ := wire
    refine ⟨G', s, hs, ?_⟩
    rw [table, Matrix.mul_one, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact R'.currentCodeMapBank_restrictCarrier wIso kIso C.classInclusion C.neutralPassage wire projection
    (G.mem_currentBank)

end SymPlGH.TwoSorted
