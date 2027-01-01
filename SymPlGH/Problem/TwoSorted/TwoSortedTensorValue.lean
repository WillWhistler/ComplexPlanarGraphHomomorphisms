module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Tensor products of two-sorted graph values

A product colour set separates every assignment into two assignments
on the same multigraph. Each factor reads the same edge occurrences;
the signed variant allows a block or its conjugate at each occurrence.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators

noncomputable section

/-- An exact two-sorted sum with vertex weights as well as a table at
each edge occurrence. Repeated unary labels are absorbed into the
vertex weights by `fieldedValue_eq_weightedEdgeTableValue`. -/
def weightedEdgeTableValue {L R K : Type*}
    [Fintype L] [Fintype R] [CommSemiring K]
    (g : GraphCode) (h : g.Valid)
    (A : Fin g.edges.length → L → R → K)
    (leftWeight : Fin g.leftVertices → L → K)
    (rightWeight : Fin g.rightVertices → R → K) : K :=
  ∑ left : Fin g.leftVertices → L,
    ∑ right : Fin g.rightVertices → R,
      (∏ e : Fin g.edges.length,
        A e (left ⟨(g.edges.get e).1, (h e).1⟩)
          (right ⟨(g.edges.get e).2, (h e).2⟩)) *
      (∏ v : Fin g.leftVertices, leftWeight v (left v)) *
      (∏ v : Fin g.rightVertices, rightWeight v (right v))

/-- A two-sorted multigraph value with an independently supplied table
at each edge occurrence. The latter accommodates both a block and its
conjugate on signed edges. -/
def edgeTableValue {L R K : Type*}
    [Fintype L] [Fintype R] [CommSemiring K]
    (g : GraphCode) (h : g.Valid)
    (A : Fin g.edges.length → L → R → K) : K :=
  weightedEdgeTableValue g h A (fun _ _ => 1) (fun _ _ => 1)

/-- The uniform-edge specialization is exactly the public unmarked
two-sorted value, using its chosen validity witness. -/
theorem bareValue_eq_edgeTableValue
    {l r : ℕ} (P : Presentation l r) (input : PlaneInput) :
    bareValue P input =
      edgeTableValue input.val (Classical.choose input.property)
        (fun _ => P.block) := by
  simp [bareValue, edgeTableValue, weightedEdgeTableValue]

private theorem sum_prod_prod_separable
    {A B C D K : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [CommSemiring K]
    (F : A → C → K) (G : B → D → K) :
    (∑ ab : A × B, ∑ cd : C × D,
      F ab.1 cd.1 * G ab.2 cd.2) =
      (∑ a : A, ∑ c : C, F a c) *
      (∑ b : B, ∑ d : D, G b d) := by
  classical
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ a : A, ∑ c : C, ∑ b : B, ∑ d : D,
          F a c * G b d := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]

/-- The weighted sum factors when every edge and vertex weight splits
over the core and residual colour coordinates. -/
theorem weightedEdgeTableValue_tensor
    {L₁ L₂ R₁ R₂ K : Type*}
    [Fintype L₁] [Fintype L₂] [Fintype R₁] [Fintype R₂]
    [CommSemiring K]
    (g : GraphCode) (h : g.Valid)
    (A : Fin g.edges.length → L₁ → R₁ → K)
    (B : Fin g.edges.length → L₂ → R₂ → K)
    (leftA : Fin g.leftVertices → L₁ → K)
    (leftB : Fin g.leftVertices → L₂ → K)
    (rightA : Fin g.rightVertices → R₁ → K)
    (rightB : Fin g.rightVertices → R₂ → K) :
    weightedEdgeTableValue g h
      (fun e (x : L₁ × L₂) (y : R₁ × R₂) =>
        A e x.1 y.1 * B e x.2 y.2)
      (fun v (x : L₁ × L₂) => leftA v x.1 * leftB v x.2)
      (fun v (y : R₁ × R₂) => rightA v y.1 * rightB v y.2) =
      weightedEdgeTableValue g h A leftA rightA *
        weightedEdgeTableValue g h B leftB rightB := by
  classical
  let eL := Equiv.arrowProdEquivProdArrow
    (Fin g.leftVertices) (fun _ => L₁) (fun _ => L₂)
  let eR := Equiv.arrowProdEquivProdArrow
    (Fin g.rightVertices) (fun _ => R₁) (fun _ => R₂)
  unfold weightedEdgeTableValue
  calc
    _ = ∑ left : (Fin g.leftVertices → L₁) ×
            (Fin g.leftVertices → L₂),
          ∑ right : (Fin g.rightVertices → R₁) ×
              (Fin g.rightVertices → R₂),
            ((∏ e : Fin g.edges.length,
                A e (left.1 ⟨(g.edges.get e).1, (h e).1⟩)
                  (right.1 ⟨(g.edges.get e).2, (h e).2⟩)) *
              (∏ v : Fin g.leftVertices, leftA v (left.1 v)) *
              (∏ v : Fin g.rightVertices, rightA v (right.1 v))) *
            ((∏ e : Fin g.edges.length,
                B e (left.2 ⟨(g.edges.get e).1, (h e).1⟩)
                  (right.2 ⟨(g.edges.get e).2, (h e).2⟩)) *
              (∏ v : Fin g.leftVertices, leftB v (left.2 v)) *
              (∏ v : Fin g.rightVertices, rightB v (right.2 v))) := by
        apply Fintype.sum_equiv eL
        intro left
        apply Fintype.sum_equiv eR
        intro right
        simp only [Finset.prod_mul_distrib]
        ac_rfl
    _ = _ := by
      exact sum_prod_prod_separable
        (fun (left : Fin g.leftVertices → L₁)
          (right : Fin g.rightVertices → R₁) =>
          (∏ e : Fin g.edges.length,
            A e (left ⟨(g.edges.get e).1, (h e).1⟩)
              (right ⟨(g.edges.get e).2, (h e).2⟩)) *
          (∏ v : Fin g.leftVertices, leftA v (left v)) *
          (∏ v : Fin g.rightVertices, rightA v (right v)))
        (fun (left : Fin g.leftVertices → L₂)
          (right : Fin g.rightVertices → R₂) =>
          (∏ e : Fin g.edges.length,
            B e (left ⟨(g.edges.get e).1, (h e).1⟩)
              (right ⟨(g.edges.get e).2, (h e).2⟩)) *
          (∏ v : Fin g.leftVertices, leftB v (left v)) *
          (∏ v : Fin g.rightVertices, rightB v (right v)))

/-- The complex bipartite value with a literal orientation flag at
each edge occurrence; `true` means the conjugate table is read. -/
def signedEdgeValue {L R : Type*} [Fintype L] [Fintype R]
    (g : GraphCode) (h : g.Valid)
    (conjugate : Fin g.edges.length → Bool)
    (A : L → R → ℂ) : ℂ :=
  edgeTableValue g h
    (fun e x y => if conjugate e then star (A x y) else A x y)

/-- This weighted form is definitionally the official fielded sum once
the repeated label products are made into vertex weights. -/
theorem fieldedValue_eq_weightedEdgeTableValue
    {l r : ℕ} (P : Presentation l r) (input : FieldedInput P) :
    fieldedValue P input =
      weightedEdgeTableValue input.graph.val
        (Classical.choose input.graph.property)
        (fun _ => P.block)
        (fun v x =>
          ((input.leftMarks v).map
            (fun label => P.leftFields.get label x)).prod)
        (fun v y =>
          ((input.rightMarks v).map
            (fun label => P.rightFields.get label y)).prod) := by
  rfl

end
end SymPlGH.TwoSorted
