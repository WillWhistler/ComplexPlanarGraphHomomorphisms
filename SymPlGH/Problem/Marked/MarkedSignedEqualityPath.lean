module

public import SymPlGH.Problem.SignedStarGraph
public import SymPlGH.Problem.Marked.MarkedCopyClosureValue
public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.TwoSorted.TwoSortedHadamardExactField

/-!
# Placed signed equality on the left shore

An ordered two-path has one incidence at its outgoing end and
all remaining incidences at its incoming end. Its private centre
has degree equal to the common period. The unused third star
leaf is isolated and contributes its full colour count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}

def signedLeftPathCopies (period : ℕ) : Fin 3 → ℕ := ![period-1,1,0]

private theorem star_left_degree (copies : Fin 3 → ℕ) (i : Fin 3) :
    (signedStarPlane copies).val.leftDegree i = copies i := by
  let code : GraphCode := ⟨3,1,[(0,0),(1,0),(2,0)]⟩
  change (code.replicateEdgeOccurrences copies).leftDegree i = copies i
  rw [GraphCode.leftDegree_replicateEdgeOccurrences]
  have singleton : Finset.univ.filter (fun e : Fin 3 => (code.edges.get e).1 = (i : ℕ)) = {i} := by
    ext j
    fin_cases j <;> fin_cases i <;> decide
  change ∑ e ∈ Finset.univ.filter (fun e : Fin 3 => (code.edges.get e).1 = (i : ℕ)), copies e = _
  rw [singleton,Finset.sum_singleton]

variable (R : ResiduePalette P) (period : ℕ) (positive : 0 < period) (rightDiv : R.rightOrder ∣ period)

include positive rightDiv in
theorem star_centre_multiple : R.rightOrder ∣ ∑ i, signedLeftPathCopies period i := by
  simpa [signedLeftPathCopies,Fin.sum_univ_three,Nat.sub_add_cancel (Nat.one_le_of_lt positive)] using rightDiv

def signedLeftPathStar := signedStarResidueGadget R (signedLeftPathCopies period)
  (star_centre_multiple R period positive rightDiv)

theorem signedLeftPathStar_last_balanced : (signedLeftPathStar R period positive rightDiv).LastMarkedPortBalanced := by
  constructor
  · intro i atLast
    have idx : i = (2 : Fin 3) := (Sum.inl.inj atLast).symm
    subst i
    change 0 ≡ (signedStarPlane (signedLeftPathCopies period)).val.leftDegree (2 : Fin 3) [MOD R.leftOrder]
    rw [star_left_degree]
    rfl
  · intro i atLast
    change Sum.inl (2 : Fin 3) = Sum.inr i at atLast
    cases atLast

theorem signed_left_path_contour : (fun _ : Fin 3 => false) ∘ (Fin.castAdd 1 : Fin 2 → Fin 3) =
    operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) := by
  funext i
  fin_cases i <;> rfl

def signedLeftPathGraph : ResidueBoundaryGadget R
    (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)) :=
  signed_left_path_contour ▸ (signedLeftPathStar R period positive rightDiv).forgetLastMarkedPort
    (signedLeftPathStar_last_balanced R period positive rightDiv)

theorem signedLeftPathGraph_current (i : Fin 2) :
    (signedLeftPathGraph R period positive rightDiv).portCurrent i =
      ((signedLeftPathCopies period (Fin.castAdd 1 i) : ZMod R.leftOrder),
       (signedLeftPathCopies period (Fin.castAdd 1 i) : ZMod R.rightOrder)) := by
  unfold signedLeftPathGraph
  rw [ResidueBoundaryGadget.castMarkedWord_current]
  change R.currentAt ((signedStarPlane (signedLeftPathCopies period)).val.leftDegree (Fin.castAdd 1 i)) [] [] = _
  rw [star_left_degree]
  simp only [ResiduePalette.currentAt,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero]

variable (leftDiv : R.leftOrder ∣ period)

include leftDiv in
/-- A placed degree-one equality wire. Its exact scalar is read
separately from the two exposed charge labels. -/
def signedLeftPath : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
    (fun _ => 1) (fun _ => 1) where
  gadget := signedLeftPathGraph R period positive rightDiv
  entry j := by
    rw [signedLeftPathGraph_current]
    fin_cases j
    change ((period-1 : ℕ) : ZMod R.leftOrder) + 1 = 0
    rw [← Nat.cast_one (R := ZMod R.leftOrder),← Nat.cast_add,Nat.sub_add_cancel (Nat.one_le_of_lt positive)]
    exact (ZMod.natCast_eq_zero_iff period R.leftOrder).mpr leftDiv
  exit j := by
    rw [signedLeftPathGraph_current]
    have index : Fin.castAdd 1 (Fin.natAdd 1 j) = (1 : Fin 3) := by fin_cases j; rfl
    rw [index]
    simp [ResiduePalette.CurrentNeutral,signedLeftPathCopies]

/-- Turning the same physical path reverses its two boundary
currents and preserves its marks and edge counts. -/
def negativeSignedLeftPath : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
    (fun _ => -1) (fun _ => -1) where
  gadget := (signedLeftPath R period positive rightDiv leftDiv).gadget.turnOperatorCut
  entry j := by
    rw [ResidueBoundaryGadget.turnOperatorCut_entryCurrent,← sub_eq_add_neg]
    exact (signedLeftPath R period positive rightDiv leftDiv).exit j
  exit j := by
    rw [ResidueBoundaryGadget.turnOperatorCut_exitCurrent,sub_neg_eq_add]
    exact (signedLeftPath R period positive rightDiv leftDiv).entry j

private theorem signedLeftPathGraph_tensor_left (x y : Fin l) :
    (signedLeftPathGraph R period positive rightDiv).tensor ![Sum.inl x,Sum.inl y] =
      (l : P.field.K) * parallelPathConnector P.block period y x := by
  unfold signedLeftPathGraph
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.forgetLastMarkedPort_tensor]
  rw [Fintype.sum_sum_type]
  have left (z : Fin l) : (signedLeftPathStar R period positive rightDiv).tensor
      (Fin.append ![Sum.inl x,Sum.inl y] (fun _ : Fin 1 => Sum.inl z)) =
        parallelPathConnector P.block period y x := by
    have pins : Fin.append (![Sum.inl x,Sum.inl y] : Fin 2 → Fin l ⊕ Fin r) (fun _ : Fin 1 => Sum.inl z) =
        fun i => Sum.inl ((![x,y,z] : Fin 3 → Fin l) i) := by
      funext i
      fin_cases i <;> rfl
    rw [pins]
    unfold signedLeftPathStar
    rw [signedStarResidueGadget_tensor]
    unfold parallelPathConnector
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.prod_univ_three]
    change P.block x k ^ (period-1) * P.block y k ^ 1 * P.block z k ^ 0 =
      P.block y k * P.block x k ^ (period-1)
    simp only [pow_one,pow_zero,mul_one]
    exact mul_comm _ _
  have right (z : Fin r) : (signedLeftPathStar R period positive rightDiv).tensor
      (Fin.append ![Sum.inl x,Sum.inl y] (fun _ : Fin 1 => Sum.inr z)) = 0 := by
    rw [ResidueBoundaryGadget.tensor,ite_eq_right]
    intro fits
    have bad := fits (2 : Fin 3)
    change true = false at bad
    cases bad
  simp [left,right,nsmul_eq_mul]

/-- On the full physical left shore the path is a scaled identity
when the exact path sum is the specified equality connector. -/
theorem signedLeftPath_table (scale : P.field.K)
    (equality : ∀ x y, parallelPathConnector P.block period x y = scaledEqualityConnector scale x y)
    (x y : Fin l ⊕ Fin r) :
    (signedLeftPath R period positive rightDiv leftDiv).table (fun _ => y) (fun _ => x) =
      if y = x ∧ shoreSide x = false then (l : P.field.K) * scale else 0 := by
  change (signedLeftPathGraph R period positive rightDiv).tensor (operatorContour (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) = _
  have pins : operatorContour (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [pins]
  rcases x with x | x <;> rcases y with y | y
  · rw [signedLeftPathGraph_tensor_left,equality]
    by_cases same : y = x <;> simp [same,scaledEqualityConnector,shoreSide]
  · have mismatch : ¬ ∀ i, shoreSide ((![Sum.inl x,Sum.inr y] : Fin 2 → Fin l ⊕ Fin r) i) =
        operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) i := by
      intro fits
      have bad := fits (1 : Fin 2)
      change true = false at bad
      cases bad
    rw [ResidueBoundaryGadget.tensor,ite_eq_right mismatch]
    simp
  · have mismatch : ¬ ∀ i, shoreSide ((![Sum.inr x,Sum.inl y] : Fin 2 → Fin l ⊕ Fin r) i) =
        operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) i := by
      intro fits
      have bad := fits (0 : Fin 2)
      change true = false at bad
      cases bad
    rw [ResidueBoundaryGadget.tensor,ite_eq_right mismatch]
    simp
  · have mismatch : ¬ ∀ i, shoreSide ((![Sum.inr x,Sum.inr y] : Fin 2 → Fin l ⊕ Fin r) i) =
        operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) i := by
      intro fits
      have bad := fits (0 : Fin 2)
      change true = false at bad
      cases bad
    rw [ResidueBoundaryGadget.tensor,ite_eq_right mismatch]
    simp [shoreSide]

/-- The negative orientation has the same equality scale at the
reversed ordered cut. -/
theorem negativeSignedLeftPath_table (scale : P.field.K)
    (equality : ∀ x y, parallelPathConnector P.block period x y = scaledEqualityConnector scale x y)
    (x y : Fin l ⊕ Fin r) :
    (negativeSignedLeftPath R period positive rightDiv leftDiv).table (fun _ => y) (fun _ => x) =
      if y = x ∧ shoreSide x = false then (l : P.field.K) * scale else 0 := by
  change (signedLeftPath R period positive rightDiv leftDiv).gadget.turnOperatorCut.tensor
    (operatorContour (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) = _
  rw [ResidueBoundaryGadget.turnOperatorCut_tensor]
  change (signedLeftPath R period positive rightDiv leftDiv).table (fun _ => x) (fun _ => y) = _
  rw [signedLeftPath_table _ _ _ _ _ scale equality]
  by_cases same : x = y
  · subst y
    rfl
  · simp only [same,Ne.symm same,false_and,ite_false]

/-- The torsion Hadamard block gives both ordered unit-current
orientations with their exact field scalar. -/
theorem exists_signedLeftPaths_of_hadamard {d : ℕ} {Q : Presentation d d} (S : ResiduePalette Q)
    (order : ℕ) (nonzero : 0 < order) (right : S.rightOrder ∣ order) (left : S.leftOrder ∣ order)
    (torsion : ∀ x y, Q.block x y ^ order = 1)
    (hadamard : Matrix.IsHadamard (fun x y => Q.field.complexEmbedding (Q.block x y))) :
    ∃ (forward : MarkedRectangularOperator S (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
        (fun _ => 1) (fun _ => 1))
      (back : MarkedRectangularOperator S (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
        (fun _ => -1) (fun _ => -1)),
      (∀ x y : Fin d ⊕ Fin d, forward.table (fun _ => y) (fun _ => x) =
        if y = x ∧ shoreSide x = false then (d : Q.field.K)^2 else 0) ∧
      ∀ x y : Fin d ⊕ Fin d, back.table (fun _ => y) (fun _ => x) =
        if y = x ∧ shoreSide x = false then (d : Q.field.K)^2 else 0 := by
  have equality (x y : Fin d) : parallelPathConnector Q.block order x y =
      scaledEqualityConnector (d : Q.field.K) x y := by
    apply parallelPathConnector_eq_scaledEquality Q.block order nonzero torsion
    intro i j
    simpa only [Fintype.card_fin] using
      exact_inverse_row_orthogonality_of_hadamard Q.block Q.field.complexEmbedding hadamard i j
  refine ⟨signedLeftPath S order nonzero right left,negativeSignedLeftPath S order nonzero right left,?_,?_⟩
  · intro x y
    simpa only [pow_two] using signedLeftPath_table S order nonzero right left d equality x y
  · intro x y
    simpa only [pow_two] using negativeSignedLeftPath_table S order nonzero right left d equality x y

end SymPlGH.TwoSorted
