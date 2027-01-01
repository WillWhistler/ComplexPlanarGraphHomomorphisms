module

public import SymPlGH.Problem.InvariantGramCosetStructuredReduction
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportBGWitness

/-!
# Numbered principal support blocks of symmetric graph matrices

A principal support component has a fixed numbered alphabet. Its
graph value is the full-matrix assignment sum restricted to that
component, including isolates, loops, and repeated edge occurrences.
On a connected graph this is the rooted block value for the
Boolean component indicator.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement

/-- A fixed numbering of one principal support component. -/
noncomputable def symmetricPrincipalBlockNumbering
    {d : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d) :
    Fin (Nat.card (symmetricSupportComponent M root)) ≃
      symmetricSupportComponent M root := by
  classical
  exact (finCongr (Nat.card_eq_fintype_card :
    Nat.card (symmetricSupportComponent M root) =
      Fintype.card (symmetricSupportComponent M root))).trans
        (Fintype.equivFin _).symm

/-- The matrix on the fixed numbering of a principal component. -/
noncomputable def symmetricPrincipalBlockMatrix
    {d : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d) :
    Matrix (Fin (Nat.card (symmetricSupportComponent M root)))
      (Fin (Nat.card (symmetricSupportComponent M root))) K :=
  fun i j => M (symmetricPrincipalBlockNumbering M root i).val
    (symmetricPrincipalBlockNumbering M root j).val

/-- The selected component is distinguished from its complement by
a Boolean label. -/
noncomputable def symmetricPrincipalBlockIndicator
    {d : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d) (i : Fin d) : Bool :=
  decide (i ∈ symmetricSupportComponent M root)

/-- Nonzero symmetric matrix entries cannot cross the selected
principal support component. -/
theorem symmetricPrincipalBlockIndicator_edge
    {d : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K)
    (hsymm : ∀ i j, M i j = M j i)
    (root i j : Fin d) (hij : M i j ≠ 0) :
    symmetricPrincipalBlockIndicator M root i =
      symmetricPrincipalBlockIndicator M root j := by
  by_cases hi : i ∈ symmetricSupportComponent M root
  · have hj : j ∈ symmetricSupportComponent M root :=
      hi.tail hij
    simp [symmetricPrincipalBlockIndicator, hi, hj]
  · have hj : j ∉ symmetricSupportComponent M root := by
      intro hj
      apply hi
      apply hj.tail
      change M j i ≠ 0
      rw [← hsymm i j]
      exact hij
    simp [symmetricPrincipalBlockIndicator, hi, hj]

/-- Assignments into the numbered component are exactly assignments
into the full alphabet that stay within that component. -/
def symmetricPrincipalBlockAssignmentEquiv
    {d n h : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d)
    (numbering : Fin h ≃ symmetricSupportComponent M root) :
    (Fin n → Fin h) ≃
      {a : Fin n → Fin d //
        ∀ v, a v ∈ symmetricSupportComponent M root} where
  toFun a := ⟨fun v => (numbering (a v)).val,
    by intro v; exact (numbering (a v)).property⟩
  invFun a v := numbering.symm ⟨a.val v, a.property v⟩
  left_inv a := by
    funext v
    simp
  right_inv a := by
    apply Subtype.ext
    funext v
    simp

/-- Edge products agree under principal-component numbering. -/
theorem symmetricPrincipalBlockMatrix_edgeWeight
    {d n h : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d)
    (numbering : Fin h ≃ symmetricSupportComponent M root)
    (edges : List (Fin n × Fin n)) (a : Fin n → Fin h) :
    edgeWeight (fun i j => M (numbering i).val (numbering j).val)
      edges a =
    edgeWeight M edges
      (symmetricPrincipalBlockAssignmentEquiv M root numbering a).val := by
  simp [edgeWeight, symmetricPrincipalBlockAssignmentEquiv]

/-- The component-restricted assignment sum is the graph value of
its numbered principal matrix. -/
theorem symmetricPrincipalBlockSum_eq_value
    {d n h : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d)
    (numbering : Fin h ≃ symmetricSupportComponent M root)
    (edges : List (Fin n × Fin n)) :
    (∑ a : Fin n → Fin d,
      if ∀ v, a v ∈ symmetricSupportComponent M root then
        edgeWeight M edges a else 0) =
      value (fun i j => M (numbering i).val (numbering j).val)
        (ofEdges n edges) := by
  classical
  rw [value_ofEdges_eq_list]
  change (∑ a : Fin n → Fin d,
      if ∀ v, a v ∈ symmetricSupportComponent M root then
        edgeWeight M edges a else 0) =
    ∑ a : Fin n → Fin h,
      edgeWeight (fun i j => M (numbering i).val (numbering j).val)
        edges a
  rw [Finset.sum_ite (s := Finset.univ)
    (fun a => edgeWeight M edges a) (fun _ => (0 : K))]
  simp only [Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  apply Fintype.sum_equiv
    (symmetricPrincipalBlockAssignmentEquiv (n := n)
      M root numbering).symm
  intro a
  simpa using (symmetricPrincipalBlockMatrix_edgeWeight
    M root numbering edges
      ((symmetricPrincipalBlockAssignmentEquiv M root numbering).symm a)).symm

/-- The official connected rooted block value is exactly evaluation
of the numbered principal matrix on the same public graph code. -/
theorem connectedSymmetricPrincipalBlockValue_eq_numberedValue
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) (root : Fin d)
    (input : ConnectedPositiveCode) :
    connectedBlockValue M (symmetricPrincipalBlockIndicator M root)
      true input =
      value (symmetricPrincipalBlockMatrix M root)
        input.val.val := by
  classical
  unfold connectedBlockValue
  have hsum := symmetricPrincipalBlockSum_eq_value M root
    (symmetricPrincipalBlockNumbering M root)
    (positiveEdges input.val)
  rw [ofEdges_positiveEdges] at hsum
  calc
    (∑ a : Fin ((input.val.val.val.variableCount - 1) + 1) → Fin d,
      if ∀ v,
          symmetricPrincipalBlockIndicator M root (a v) = true then
        edgeWeight M (positiveEdges input.val) a else 0) =
      ∑ a : Fin ((input.val.val.val.variableCount - 1) + 1) → Fin d,
        if ∀ v, a v ∈ symmetricSupportComponent M root then
          edgeWeight M (positiveEdges input.val) a else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            simp only [symmetricPrincipalBlockIndicator,
              decide_eq_true_eq]
    _ = value (symmetricPrincipalBlockMatrix M root)
        input.val.val := hsum

end SymPlGH.Problem.GraphMatrix
