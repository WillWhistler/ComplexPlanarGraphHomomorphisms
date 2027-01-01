module

public import SymPlGH.Problem.Fielded.FieldedComponentRestrictions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Factor the fielded value over all original components

Each shore's assignments and every original edge occurrence split
across the printed partition. Restricting the assignments leaves
the old field weights and all repeats at their own vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

private def partitionSlots {J U : Type*} {V : J → Type*} (place : ∀ i, V i ↪ U)
    (partition : ∀ u, ∃! i, u ∈ Set.range (place i)) : (Σ i, V i) ≃ U :=
  Equiv.ofBijective (fun p : Sigma V => place p.1 p.2) (by
    constructor
    · intro a b same
      obtain ⟨i,_,only⟩ := partition (place a.1 a.2)
      have first : a.1 = i := only a.1 ⟨a.2,rfl⟩
      have second : b.1 = i := only b.1 ⟨b.2,same.symm⟩
      obtain ⟨j,a⟩ := a
      obtain ⟨k,b⟩ := b
      have atSame : j = k := first.trans second.symm
      subst k
      exact congrArg (Sigma.mk j) ((place j).injective same)
    · intro u
      obtain ⟨i,⟨v,rfl⟩,_⟩ := partition u
      exact ⟨⟨i,v⟩,rfl⟩)

private def partitionAssignments {J U : Type*} {V : J → Type*} (sites : (Σ i, V i) ≃ U) (X : Type*) :
    (U → X) ≃ ((i : J) → V i → X) :=
  (Equiv.arrowCongr sites.symm (Equiv.refl X)).trans (Equiv.piCurry (fun _ _ => X))

private theorem product_partition {J U K : Type*} [Fintype J] [Fintype U] [CommMonoid K]
    {V : J → Type*} [∀ i, Fintype (V i)] (place : ∀ i, V i ↪ U)
    (partition : ∀ u, ∃! i, u ∈ Set.range (place i)) (f : U → K) :
    (∏ u, f u) = ∏ i, ∏ v, f (place i v) := by
  rw [← (partitionSlots place partition).prod_comp f, Fintype.prod_sigma]
  rfl

namespace GraphCode.ClosedSelection

variable {g : GraphCode} {valid : g.Valid} (S : g.ClosedSelection valid)

private def chooseLeft : Fin S.code.leftVertices ↪ Fin g.leftVertices :=
  S.leftNumbering.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

private def chooseRight : Fin S.code.rightVertices ↪ Fin g.rightVertices :=
  S.rightNumbering.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

private theorem left_range (v : Fin g.leftVertices) :
    v ∈ Set.range S.chooseLeft ↔ Sum.inl v ∈ S.vertices := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (S.leftNumbering a).property
  · intro selected
    exact ⟨S.leftNumbering.symm ⟨v,selected⟩,congrArg Subtype.val (S.leftNumbering.apply_symm_apply _)⟩

private theorem right_range (v : Fin g.rightVertices) :
    v ∈ Set.range S.chooseRight ↔ Sum.inr v ∈ S.vertices := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (S.rightNumbering a).property
  · intro selected
    exact ⟨S.rightNumbering.symm ⟨v,selected⟩,congrArg Subtype.val (S.rightNumbering.apply_symm_apply _)⟩

private theorem edge_range (e : Fin g.edges.length) :
    e ∈ Set.range S.edgeLift ↔ (g.toGraph valid).src e ∈ S.vertices := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (S.edgeEquiv a).property
  · intro selected
    exact ⟨S.edgeEquiv.symm ⟨e,selected⟩,congrArg Subtype.val (S.edgeEquiv.apply_symm_apply _)⟩

/-- The weighted value is the product over a partition by closed
selections. This includes arbitrary vertex factors such as pins. -/
theorem weightedEdgeTableValue_partition {J L R K : Type*}
    [Fintype J] [Fintype L] [Fintype R] [CommSemiring K]
    (parts : J → g.ClosedSelection valid)
    (cover : ∀ v : Fin g.leftVertices ⊕ Fin g.rightVertices, ∃! i, v ∈ (parts i).vertices)
    (A : Fin g.edges.length → L → R → K)
    (U : Fin g.leftVertices → L → K) (V : Fin g.rightVertices → R → K) :
    weightedEdgeTableValue g valid A U V =
      ∏ i, weightedEdgeTableValue (parts i).code (parts i).code_valid
        (A ∘ (parts i).edgeLift) (fun v => U ((parts i).leftNumbering v).val)
        (fun v => V ((parts i).rightNumbering v).val) := by
  let left (i : J) := (parts i).chooseLeft
  let right (i : J) := (parts i).chooseRight
  let edges (i : J) := (parts i).edgeLift
  have onlyLeft (v : Fin g.leftVertices) : ∃! i, v ∈ Set.range (left i) := by
    simpa only [left,left_range] using cover (.inl v)
  have onlyRight (v : Fin g.rightVertices) : ∃! i, v ∈ Set.range (right i) := by
    simpa only [right,right_range] using cover (.inr v)
  have onlyEdge (e : Fin g.edges.length) : ∃! i, e ∈ Set.range (edges i) := by
    simpa only [edges,edge_range] using cover ((g.toGraph valid).src e)
  let X (i : J) := Fin (parts i).code.leftVertices → L
  let Y (i : J) := Fin (parts i).code.rightVertices → R
  let xs := partitionAssignments (partitionSlots left onlyLeft) L
  let ys := partitionAssignments (partitionSlots right onlyRight) R
  let term (i : J) (x : X i) (y : Y i) :=
    let S := parts i
    (∏ e : Fin S.code.edges.length,
      A (S.edgeLift e) (x ⟨(S.code.edges.get e).1,(S.code_valid e).1⟩)
        (y ⟨(S.code.edges.get e).2,(S.code_valid e).2⟩)) *
      (∏ v, U (left i v) (x v)) * (∏ v, V (right i v) (y v))
  calc
    _ = ∑ pred : (i : J) → X i, ∑ post : (i : J) → Y i, ∏ i, term i (pred i) (post i) := by
      unfold weightedEdgeTableValue
      apply Fintype.sum_equiv xs
      intro x
      apply Fintype.sum_equiv ys
      intro y
      let eVal (e : Fin g.edges.length) :=
        A e (x ⟨(g.edges.get e).1,(valid e).1⟩) (y ⟨(g.edges.get e).2,(valid e).2⟩)
      have reindex (i : J) (e : Fin (parts i).code.edges.length) :
          eVal (edges i e) = A (edges i e)
          (xs x i ⟨((parts i).code.edges.get e).1,((parts i).code_valid e).1⟩)
          (ys y i ⟨((parts i).code.edges.get e).2,((parts i).code_valid e).2⟩) := by
        change eVal (edges i e) = A (edges i e)
          (x (((parts i).leftNumbering ⟨_,_⟩).val))
          (y (((parts i).rightNumbering ⟨_,_⟩).val))
        rw [(parts i).source_numbering,(parts i).target_numbering]
      change (∏ e, eVal e) * (∏ v, U v (x v)) * (∏ v, V v (y v)) = _
      rw [product_partition edges onlyEdge,product_partition left onlyLeft,product_partition right onlyRight]
      have pointwise : (∏ i, ∏ e, eVal (edges i e)) =
          ∏ i : J, ∏ e : Fin (parts i).code.edges.length,
            A (edges i e)
              (xs x i ⟨((parts i).code.edges.get e).1,((parts i).code_valid e).1⟩)
              (ys y i ⟨((parts i).code.edges.get e).2,((parts i).code_valid e).2⟩) :=
        Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun e _ => reindex i e))
      simp only [term,Finset.prod_mul_distrib]
      rw [pointwise]
      rfl
    _ = _ := by
      have exchange : (∏ i, ∑ x : X i, ∑ y : Y i, term i x y) =
          ∑ pred : (i : J) → X i, ∑ post : (i : J) → Y i, ∏ i, term i (pred i) (post i) := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro x _
        exact Fintype.prod_sum (fun i (y : Y i) => term i (x i) y)
      exact exchange.symm

end GraphCode.ClosedSelection

end SymPlGH.TwoSorted

namespace SymPlGH.Record

open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r}

/-- The actual source value factors over the original printed
component indices, including every isolated site. -/
theorem fieldedValue_eq_evenComponentsProduct (R : ResiduePalette P) (input : FieldedEvenInput R) :
    fieldedValue P input.val =
      ∏ i : Fin input.val.graph.completionComponentParts.length,
        fieldedValue P (fieldedEvenComponent R input i).val := by
  let graph := input.val.graph
  let S := graph.completionComponentSelection
  have partition := GraphCode.ClosedSelection.weightedEdgeTableValue_partition
    S graph.existsUnique_completionComponentSelection (fun _ => P.block)
    (fun v x => ((input.val.leftMarks v).map (fun label => P.leftFields.get label x)).prod)
    (fun v y => ((input.val.rightMarks v).map (fun label => P.rightFields.get label y)).prod)
  exact partition

end SymPlGH.Record
