module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedResidueCharge
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.Tensor
public import PlanarHom.PlaneDrawingFiniteDisjointUnion
public import PlanarHom.PlaneDrawingEdgeless

/-!
# Disjoint union of completed bipartite inputs

Vertex numbers within each shore occupy consecutive blocks. Edge
occurrences and unary marks retain their order within each component.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped BigOperators

noncomputable section

def GraphCode.offsetEdge (g : GraphCode) (endpoints : ℕ × ℕ) : ℕ × ℕ :=
  (g.leftVertices + endpoints.1, g.rightVertices + endpoints.2)

/-- Concatenate two edge lists, shifting the second shore numbers. -/
def GraphCode.disjointUnion (g h : GraphCode) : GraphCode where
  leftVertices := g.leftVertices + h.leftVertices
  rightVertices := g.rightVertices + h.rightVertices
  edges := g.edges ++ h.edges.map g.offsetEdge

/-- A disjoint union has the sum of the edge counts. -/
@[simp] theorem GraphCode.disjointUnion_edgeCount (g h : GraphCode) :
    (g.disjointUnion h).edges.length = g.edges.length + h.edges.length := by
  simp [GraphCode.disjointUnion]

/-- An edge in the union is an occurrence in one of the two input lists. -/
def GraphCode.disjointUnionEdgeEquiv (g h : GraphCode) :
    (Fin g.edges.length ⊕ Fin h.edges.length) ≃ Fin (g.disjointUnion h).edges.length :=
  finSumFinEquiv.trans (finCongr (g.disjointUnion_edgeCount h).symm)

@[simp] theorem GraphCode.get_disjointUnion_edge_inl (g h : GraphCode)
    (e : Fin g.edges.length) :
    (g.disjointUnion h).edges.get (g.disjointUnionEdgeEquiv h (.inl e)) =
      g.edges.get e := by
  change (g.edges ++ h.edges.map g.offsetEdge)[e.val]'_ = g.edges[e.val]
  exact List.getElem_append_left e.isLt

@[simp] theorem GraphCode.get_disjointUnion_edge_inr (g h : GraphCode)
    (e : Fin h.edges.length) :
    (g.disjointUnion h).edges.get (g.disjointUnionEdgeEquiv h (.inr e)) =
      g.offsetEdge (h.edges.get e) := by
  change (g.edges ++ h.edges.map g.offsetEdge)[g.edges.length + e.val]'_ = g.offsetEdge h.edges[e.val]
  calc
    _ = (h.edges.map g.offsetEdge)[g.edges.length + e.val - g.edges.length]'_ :=
      List.getElem_append_right (Nat.le_add_right _ _)
    _ = _ := by simp

/-- The disjoint union of valid codes is valid. -/
theorem GraphCode.disjointUnion_valid {g h : GraphCode} (hg : g.Valid) (hh : h.Valid) :
    (g.disjointUnion h).Valid := by
  intro e
  obtain ⟨i | i, rfl⟩ := (g.disjointUnionEdgeEquiv h).surjective e
  · rw [g.get_disjointUnion_edge_inl]
    exact And.intro (Nat.lt_of_lt_of_le (hg i).1 (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_le (hg i).2 (Nat.le_add_right _ _))
  · rw [g.get_disjointUnion_edge_inr]
    exact ⟨Nat.add_lt_add_left (hh i).1 _, Nat.add_lt_add_left (hh i).2 _⟩

def unionVertexEquiv (g h : GraphCode) :
    ((Fin g.leftVertices ⊕ Fin g.rightVertices) ⊕ (Fin h.leftVertices ⊕ Fin h.rightVertices)) ≃
      (Fin (g.disjointUnion h).leftVertices ⊕ Fin (g.disjointUnion h).rightVertices) where
  toFun
    | .inl (.inl v) => .inl (Fin.castAdd _ v)
    | .inl (.inr v) => .inr (Fin.castAdd _ v)
    | .inr (.inl v) => .inl (Fin.natAdd _ v)
    | .inr (.inr v) => .inr (Fin.natAdd _ v)
  invFun
    | .inl v => (finSumFinEquiv.symm v).map Sum.inl Sum.inl
    | .inr v => (finSumFinEquiv.symm v).map Sum.inr Sum.inr
  left_inv := by
    rintro ((v | v) | (v | v)) <;> simp
  right_inv := by
    rintro (v | v)
    · obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v <;> simp
    · obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v <;> simp

private abbrev sideType (A B : Type) : Bool → Type
  | false => A
  | true => B

private def sidesEquiv (A B : Type) :
    (Σ b, sideType A B b) ≃ (A ⊕ B) where
  toFun
    | ⟨false, x⟩ => .inl x
    | ⟨true, y⟩ => .inr y
  invFun
    | .inl x => ⟨false, x⟩
    | .inr y => ⟨true, y⟩
  left_inv := by rintro ⟨(_ | _), x⟩ <;> rfl
  right_inv := by rintro (x | y) <;> rfl

theorem sum_planar {V W E F : Type} [Finite V] [Finite W] [Finite E] [Finite F]
    {G : PlanarHom.MultiGraph V E} {H : PlanarHom.MultiGraph W F}
    (hG : G.Planar) (hH : H.Planar) :
    (G.disjointUnion H).Planar := by
  let family (b : Bool) : PlanarHom.MultiGraph (sideType V W b) (sideType E F b) :=
    match b with
    | false => G
    | true => H
  have familyPlane (b : Bool) : (family b).Planar := by
    cases b
    · exact hG
    · exact hH
  let iso : PlanarHom.MultiGraph.IncidenceEquiv (PlanarHom.MultiGraph.finiteDisjointUnion family)
      (G.disjointUnion H) :=
    { vertex := sidesEquiv V W
      edge := sidesEquiv E F
      src_eq := by rintro ⟨(_ | _), _⟩ <;> rfl
      dst_eq := by rintro ⟨(_ | _), _⟩ <;> rfl }
  apply iso.planar_iff.mp
  exact PlanarHom.MultiGraph.finiteDisjointUnion_planar
    (fun b => by cases b <;> infer_instance)
    (fun b => by cases b <;> infer_instance) family familyPlane

def TwoSortedCompletedChargeSubgroup.disjointUnionIncidenceEquiv (g h : GraphCode) (hg : g.Valid) (hh : h.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      ((toPlanarHomGraph (g.toGraph hg)).disjointUnion (toPlanarHomGraph (h.toGraph hh)))
      (toPlanarHomGraph ((g.disjointUnion h).toGraph (GraphCode.disjointUnion_valid hg hh))) where
  vertex := unionVertexEquiv g h
  edge := g.disjointUnionEdgeEquiv h
  src_eq := by
    rintro (e | e)
    · exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst (g.get_disjointUnion_edge_inl h e)))
    · exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst (g.get_disjointUnion_edge_inr h e)))
  dst_eq := by
    rintro (e | e)
    · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd (g.get_disjointUnion_edge_inl h e)))
    · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd (g.get_disjointUnion_edge_inr h e)))
open TwoSortedCompletedChargeSubgroup

/-- Number vertices by consecutive blocks within each shore. -/
def GraphCode.disjointUnionVertexEquiv (g h : GraphCode) :
    ((Fin g.leftVertices ⊕ Fin g.rightVertices) ⊕ (Fin h.leftVertices ⊕ Fin h.rightVertices)) ≃
      (Fin (g.disjointUnion h).leftVertices ⊕ Fin (g.disjointUnion h).rightVertices) :=
  unionVertexEquiv g h

/-- Transport both original numbered graphs to the printed union. -/
def GraphCode.disjointUnionIncidenceEquiv (g h : GraphCode) (hg : g.Valid) (hh : h.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      ((toPlanarHomGraph (g.toGraph hg)).disjointUnion (toPlanarHomGraph (h.toGraph hh)))
      (toPlanarHomGraph ((g.disjointUnion h).toGraph (GraphCode.disjointUnion_valid hg hh))) :=
  _root_.SymPlGH.TwoSorted.TwoSortedCompletedChargeSubgroup.disjointUnionIncidenceEquiv g h hg hh

/-- Disjoint union preserves the literal numbered plane promise. -/
def PlaneInput.disjointUnion (first second : PlaneInput) : PlaneInput :=
  ⟨first.val.disjointUnion second.val, by
    obtain ⟨hg, hG⟩ := first.property
    obtain ⟨hh, hH⟩ := second.property
    use GraphCode.disjointUnion_valid hg hh
    exact fromPlanarHomGraph_isPlane
      ((disjointUnionIncidenceEquiv first.val second.val hg hh).planar_iff.mp
        (sum_planar (toPlanarHomGraph_planar hG) (toPlanarHomGraph_planar hH)))⟩

private theorem sum_disjointUnion_edges (g h : GraphCode) (f : ℕ × ℕ → ℕ) :
    (∑ e : Fin (g.disjointUnion h).edges.length, f ((g.disjointUnion h).edges.get e)) =
      (∑ e : Fin g.edges.length, f (g.edges.get e)) +
        (∑ e : Fin h.edges.length, f (g.offsetEdge (h.edges.get e))) := by
  rw [← (g.disjointUnionEdgeEquiv h).sum_comp]
  simp only [Fintype.sum_sum_type, g.get_disjointUnion_edge_inl, g.get_disjointUnion_edge_inr]

/-- In a disjoint union, left vertices of the first code keep their degree. -/
@[simp] theorem GraphCode.disjointUnion_leftDegree_inl
    (g h : GraphCode) (v : Fin g.leftVertices) :
    (g.disjointUnion h).leftDegree (Fin.castAdd h.leftVertices v) = g.leftDegree v := by
  classical
  simp only [GraphCode.leftDegree, Finset.card_filter, Fin.val_castAdd]
  rw [sum_disjointUnion_edges g h (fun p => if p.1 = v.val then 1 else 0)]
  have off (e : Fin h.edges.length) : g.leftVertices + h.edges[e.val].1 ≠ v.val := by omega
  simp [GraphCode.offsetEdge, off]

/-- In a disjoint union, left vertices of the second code keep their degree. -/
@[simp] theorem GraphCode.disjointUnion_leftDegree_inr
    (g h : GraphCode) (hg : g.Valid) (v : Fin h.leftVertices) :
    (g.disjointUnion h).leftDegree (Fin.natAdd g.leftVertices v) = h.leftDegree v := by
  classical
  simp only [GraphCode.leftDegree, Finset.card_filter, Fin.val_natAdd]
  rw [sum_disjointUnion_edges g h (fun p => if p.1 = g.leftVertices + v.val then 1 else 0)]
  have off (e : Fin g.edges.length) : g.edges[e.val].1 ≠ g.leftVertices + v.val := by
    have bound : g.edges[e.val].1 < g.leftVertices := (hg e).1
    omega
  simp [GraphCode.offsetEdge, off]

/-- In a disjoint union, right vertices of the first code keep their degree. -/
@[simp] theorem GraphCode.disjointUnion_rightDegree_inl
    (g h : GraphCode) (v : Fin g.rightVertices) :
    (g.disjointUnion h).rightDegree (Fin.castAdd h.rightVertices v) = g.rightDegree v := by
  classical
  simp only [GraphCode.rightDegree, Finset.card_filter, Fin.val_castAdd]
  rw [sum_disjointUnion_edges g h (fun p => if p.2 = v.val then 1 else 0)]
  have off (e : Fin h.edges.length) : g.rightVertices + h.edges[e.val].2 ≠ v.val := by omega
  simp [GraphCode.offsetEdge, off]

/-- In a disjoint union, right vertices of the second code keep their degree. -/
@[simp] theorem GraphCode.disjointUnion_rightDegree_inr
    (g h : GraphCode) (hg : g.Valid) (v : Fin h.rightVertices) :
    (g.disjointUnion h).rightDegree (Fin.natAdd g.rightVertices v) = h.rightDegree v := by
  classical
  simp only [GraphCode.rightDegree, Finset.card_filter, Fin.val_natAdd]
  rw [sum_disjointUnion_edges g h (fun p => if p.2 = g.rightVertices + v.val then 1 else 0)]
  have off (e : Fin g.edges.length) : g.edges[e.val].2 ≠ g.rightVertices + v.val := by
    have bound : g.edges[e.val].2 < g.rightVertices := (hg e).2
    omega
  simp [GraphCode.offsetEdge, off]

/-- Retain every original mark on its numbered vertex. -/
def FieldedInput.disjointUnion {c d : ℕ} {P : Presentation c d}
    (first second : FieldedInput P) : FieldedInput P where
  graph := first.graph.disjointUnion second.graph
  leftMarks := Fin.addCases first.leftMarks second.leftMarks
  rightMarks := Fin.addCases first.rightMarks second.rightMarks

private def FieldedInput.assignmentWeight {c d : ℕ} {P : Presentation c d}
    (input : FieldedInput P)
    (left : Fin input.graph.val.leftVertices → Fin c)
    (right : Fin input.graph.val.rightVertices → Fin d) : P.field.K :=
  let g := input.graph.val
  let valid := Classical.choose input.graph.property
  (∏ e : Fin g.edges.length,
    P.block (left ⟨(g.edges.get e).1, (valid e).1⟩)
      (right ⟨(g.edges.get e).2, (valid e).2⟩)) *
    (∏ v : Fin g.leftVertices,
      ((input.leftMarks v).map
        (fun label => P.leftFields.get label (left v))).prod) *
    (∏ v : Fin g.rightVertices,
      ((input.rightMarks v).map
        (fun label => P.rightFields.get label (right v))).prod)

private theorem FieldedInput.assignmentWeight_disjointUnion
    {c d : ℕ} {P : Presentation c d} (first second : FieldedInput P)
    (left : Fin (first.graph.val.leftVertices + second.graph.val.leftVertices) → Fin c)
    (right : Fin (first.graph.val.rightVertices + second.graph.val.rightVertices) → Fin d) :
    (first.disjointUnion second).assignmentWeight left right =
      first.assignmentWeight (fun v => left (Fin.castAdd _ v)) (fun v => right (Fin.castAdd _ v)) *
      second.assignmentWeight (fun v => left (Fin.natAdd _ v)) (fun v => right (Fin.natAdd _ v)) := by
  classical
  let g := first.graph.val
  let h := second.graph.val
  let union := (first.disjointUnion second).graph
  let hg := Classical.choose first.graph.property
  let hh := Classical.choose second.graph.property
  let hu := Classical.choose union.property
  let edgeProduct (e : Fin (g.disjointUnion h).edges.length) : P.field.K :=
    P.block (left ⟨((g.disjointUnion h).edges.get e).1, (hu e).1⟩)
      (right ⟨((g.disjointUnion h).edges.get e).2, (hu e).2⟩)
  let firstEdge (e : Fin g.edges.length) : P.field.K :=
    P.block (left (Fin.castAdd _ ⟨(g.edges.get e).1, (hg e).1⟩))
      (right (Fin.castAdd _ ⟨(g.edges.get e).2, (hg e).2⟩))
  let secondEdge (e : Fin h.edges.length) : P.field.K :=
    P.block (left (Fin.natAdd _ ⟨(h.edges.get e).1, (hh e).1⟩))
      (right (Fin.natAdd _ ⟨(h.edges.get e).2, (hh e).2⟩))
  have hEdges : (∏ e, edgeProduct e) = (∏ e, firstEdge e) * (∏ e, secondEdge e) := by
    rw [← (g.disjointUnionEdgeEquiv h).prod_comp edgeProduct, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro e _
      apply congrArg₂ P.block
      · exact congrArg left (Fin.ext (congrArg Prod.fst (g.get_disjointUnion_edge_inl h e)))
      · exact congrArg right (Fin.ext (congrArg Prod.snd (g.get_disjointUnion_edge_inl h e)))
    · apply Finset.prod_congr rfl
      intro e _
      apply congrArg₂ P.block
      · exact congrArg left (Fin.ext (congrArg Prod.fst (g.get_disjointUnion_edge_inr h e)))
      · exact congrArg right (Fin.ext (congrArg Prod.snd (g.get_disjointUnion_edge_inr h e)))
  unfold FieldedInput.assignmentWeight
  change ((∏ e, edgeProduct e) *
    (∏ v : Fin (g.leftVertices + h.leftVertices),
      ((Fin.addCases (motive := fun _ => List (Fin P.leftFields.length))
        first.leftMarks second.leftMarks v).map
        (fun label => P.leftFields.get label (left v))).prod) *
    (∏ v : Fin (g.rightVertices + h.rightVertices),
      ((Fin.addCases (motive := fun _ => List (Fin P.rightFields.length))
        first.rightMarks second.rightMarks v).map
        (fun label => P.rightFields.get label (right v))).prod)) = _
  rw [hEdges, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [g, h, Fin.addCases_left, Fin.addCases_right]
  change _ =
    ((∏ e, firstEdge e) *
      (∏ v : Fin g.leftVertices,
        ((first.leftMarks v).map
          (fun label => P.leftFields.get label (left (Fin.castAdd _ v)))).prod) *
      (∏ v : Fin g.rightVertices,
        ((first.rightMarks v).map
          (fun label => P.rightFields.get label (right (Fin.castAdd _ v)))).prod)) *
    ((∏ e, secondEdge e) *
      (∏ v : Fin h.leftVertices,
        ((second.leftMarks v).map
          (fun label => P.leftFields.get label (left (Fin.natAdd _ v)))).prod) *
      (∏ v : Fin h.rightVertices,
        ((second.rightMarks v).map
          (fun label => P.rightFields.get label (right (Fin.natAdd _ v)))).prod))
  ac_rfl

private def splitAssignment (m n : ℕ) (A : Type) :
    (Fin (m + n) → A) ≃ (Fin m → A) × (Fin n → A) :=
  (Equiv.arrowCongr (finSumFinEquiv (m := m) (n := n)).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Both assignment sums and all three occurrence products split across
the numbered union, including components consisting of isolated sites. -/
theorem fieldedValue_disjointUnion {c d : ℕ} (P : Presentation c d)
    (first second : FieldedInput P) :
    fieldedValue P (first.disjointUnion second) = fieldedValue P first * fieldedValue P second := by
  let splitLeft := splitAssignment first.graph.val.leftVertices second.graph.val.leftVertices (Fin c)
  let splitRight := splitAssignment first.graph.val.rightVertices second.graph.val.rightVertices (Fin d)
  change (∑ left, ∑ right, (first.disjointUnion second).assignmentWeight left right) =
    (∑ left, ∑ right, first.assignmentWeight left right) *
    (∑ left, ∑ right, second.assignmentWeight left right)
  calc
    _ = ∑ left : (Fin first.graph.val.leftVertices → Fin c) × (Fin second.graph.val.leftVertices → Fin c),
        ∑ right : (Fin first.graph.val.rightVertices → Fin d) × (Fin second.graph.val.rightVertices → Fin d),
          first.assignmentWeight left.1 right.1 * second.assignmentWeight left.2 right.2 := by
      apply Fintype.sum_equiv splitLeft
      intro left
      apply Fintype.sum_equiv splitRight
      intro right
      exact first.assignmentWeight_disjointUnion second left right
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro left _
      rw [Finset.sum_mul, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro right _
      simp only [Finset.mul_sum]

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- The disjoint union keeps the residue and the incident degree of
every original vertex on both shores. -/
def disjointUnion (first second : D.CompletedInput) : D.CompletedInput :=
  ⟨first.val.disjointUnion second.val, by
    have hg := Classical.choose first.val.graph.property
    constructor
    · intro v
      obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v
      · obtain ⟨mark, hmark, grade⟩ := first.property.1 v
        exact ⟨mark, by simpa [FieldedInput.disjointUnion] using hmark, by
          simpa [FieldedInput.disjointUnion, PlaneInput.disjointUnion] using grade⟩
      · obtain ⟨mark, hmark, grade⟩ := second.property.1 v
        exact ⟨mark, by simpa [FieldedInput.disjointUnion] using hmark, by
          simpa [FieldedInput.disjointUnion, PlaneInput.disjointUnion, hg] using grade⟩
    · intro v
      obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v
      · obtain ⟨mark, hmark, grade⟩ := first.property.2 v
        exact ⟨mark, by simpa [FieldedInput.disjointUnion] using hmark, by
          simpa [FieldedInput.disjointUnion, PlaneInput.disjointUnion] using grade⟩
      · obtain ⟨mark, hmark, grade⟩ := second.property.2 v
        exact ⟨mark, by simpa [FieldedInput.disjointUnion] using hmark, by
          simpa [FieldedInput.disjointUnion, PlaneInput.disjointUnion, hg] using grade⟩⟩

/-- Left residues of the first input are kept in the union. -/
@[simp] theorem leftResidue_disjointUnion_inl (first second : D.CompletedInput)
    (v : Fin first.val.graph.val.leftVertices) :
    D.leftResidue (D.disjointUnion first second) (Fin.castAdd second.val.graph.val.leftVertices v) =
      D.leftResidue first v := by
  let union := D.disjointUnion first second
  let w := Fin.castAdd second.val.graph.val.leftVertices v
  have marks : union.val.leftMarks w = first.val.leftMarks v := by
    change Fin.addCases (motive := fun _ => List (Fin D.completedPresentation.leftFields.length))
      first.val.leftMarks second.val.leftMarks w = _
    exact Fin.addCases_left v
  rw [union.leftMarks_eq_literalSingleton w, first.leftMarks_eq_literalSingleton v] at marks
  exact congrArg (Fin.cast D.completed_leftFields_length) (List.singleton_inj.mp marks)

/-- Left residues of the second input are kept in the union. -/
@[simp] theorem leftResidue_disjointUnion_inr (first second : D.CompletedInput)
    (v : Fin second.val.graph.val.leftVertices) :
    D.leftResidue (D.disjointUnion first second) (Fin.natAdd first.val.graph.val.leftVertices v) =
      D.leftResidue second v := by
  let union := D.disjointUnion first second
  let w := Fin.natAdd first.val.graph.val.leftVertices v
  have marks : union.val.leftMarks w = second.val.leftMarks v := by
    change Fin.addCases (motive := fun _ => List (Fin D.completedPresentation.leftFields.length))
      first.val.leftMarks second.val.leftMarks w = _
    exact Fin.addCases_right v
  rw [union.leftMarks_eq_literalSingleton w, second.leftMarks_eq_literalSingleton v] at marks
  exact congrArg (Fin.cast D.completed_leftFields_length) (List.singleton_inj.mp marks)

/-- Right residues of the first input are kept in the union. -/
@[simp] theorem rightResidue_disjointUnion_inl (first second : D.CompletedInput)
    (v : Fin first.val.graph.val.rightVertices) :
    D.rightResidue (D.disjointUnion first second) (Fin.castAdd second.val.graph.val.rightVertices v) =
      D.rightResidue first v := by
  let union := D.disjointUnion first second
  let w := Fin.castAdd second.val.graph.val.rightVertices v
  have marks : union.val.rightMarks w = first.val.rightMarks v := by
    change Fin.addCases (motive := fun _ => List (Fin D.completedPresentation.rightFields.length))
      first.val.rightMarks second.val.rightMarks w = _
    exact Fin.addCases_left v
  rw [union.rightMarks_eq_literalSingleton w, first.rightMarks_eq_literalSingleton v] at marks
  exact congrArg (Fin.cast D.completed_rightFields_length) (List.singleton_inj.mp marks)

/-- Right residues of the second input are kept in the union. -/
@[simp] theorem rightResidue_disjointUnion_inr (first second : D.CompletedInput)
    (v : Fin second.val.graph.val.rightVertices) :
    D.rightResidue (D.disjointUnion first second) (Fin.natAdd first.val.graph.val.rightVertices v) =
      D.rightResidue second v := by
  let union := D.disjointUnion first second
  let w := Fin.natAdd first.val.graph.val.rightVertices v
  have marks : union.val.rightMarks w = second.val.rightMarks v := by
    change Fin.addCases (motive := fun _ => List (Fin D.completedPresentation.rightFields.length))
      first.val.rightMarks second.val.rightMarks w = _
    exact Fin.addCases_right v
  rw [union.rightMarks_eq_literalSingleton w, second.rightMarks_eq_literalSingleton v] at marks
  exact congrArg (Fin.cast D.completed_rightFields_length) (List.singleton_inj.mp marks)

/-- The charge of a disjoint union is the sum of the charges. -/
theorem charge_disjointUnion (first second : D.CompletedInput) :
    D.charge (D.disjointUnion first second) = D.charge first + D.charge second := by
  let u := D.disjointUnion first second
  have hleft : (∑ v : Fin u.val.graph.val.leftVertices, ((D.leftResidue u v).val : ZMod D.period)) =
      (∑ v : Fin first.val.graph.val.leftVertices, ((D.leftResidue first v).val : ZMod D.period)) +
      (∑ v : Fin second.val.graph.val.leftVertices, ((D.leftResidue second v).val : ZMod D.period)) := by
    change (∑ v : Fin (first.val.graph.val.leftVertices + second.val.graph.val.leftVertices),
      ((D.leftResidue (D.disjointUnion first second) v).val : ZMod D.period)) = _
    rw [Fin.sum_univ_add]
    simp only [leftResidue_disjointUnion_inl, leftResidue_disjointUnion_inr]
  have hright : (∑ v : Fin u.val.graph.val.rightVertices, ((D.rightResidue u v).val : ZMod D.period)) =
      (∑ v : Fin first.val.graph.val.rightVertices, ((D.rightResidue first v).val : ZMod D.period)) +
      (∑ v : Fin second.val.graph.val.rightVertices, ((D.rightResidue second v).val : ZMod D.period)) := by
    change (∑ v : Fin (first.val.graph.val.rightVertices + second.val.graph.val.rightVertices),
      ((D.rightResidue (D.disjointUnion first second) v).val : ZMod D.period)) = _
    rw [Fin.sum_univ_add]
    simp only [rightResidue_disjointUnion_inl, rightResidue_disjointUnion_inr]
  unfold charge
  rw [hleft, hright]
  abel

/-- The completed residue value of a disjoint union is the product of the values. -/
theorem completedValue_disjointUnion (first second : D.CompletedInput) :
    singleResidueValue D.completedPalette (D.disjointUnion first second) =
      singleResidueValue D.completedPalette first * singleResidueValue D.completedPalette second :=
  fieldedValue_disjointUnion D.completedPresentation first.val second.val

def emptyPlaneInput : PlaneInput := by
  let g : GraphCode := ⟨0, 0, []⟩
  have valid : g.Valid := fun e => Fin.elim0 e
  letI : IsEmpty (Fin g.edges.length) := by dsimp [g]; infer_instance
  exact ⟨g, valid, fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges (toPlanarHomGraph (g.toGraph valid)))⟩

/-- The empty input represents charge zero with value one. -/
def emptyInput : D.CompletedInput := D.degreeInput emptyPlaneInput

/-- The empty input has charge zero. -/
@[simp] theorem charge_emptyInput : D.charge D.emptyInput = 0 := by
  change ((∑ v : Fin 0, ((D.leftResidue D.emptyInput v).val : ZMod D.period)) -
    ∑ v : Fin 0, ((D.rightResidue D.emptyInput v).val : ZMod D.period)) = 0
  rw [Fin.sum_univ_zero, Fin.sum_univ_zero, sub_self]

/-- The empty input has value one. -/
@[simp] theorem completedValue_emptyInput :
    singleResidueValue D.completedPalette D.emptyInput = 1 := by
  change (∑ left : Fin 0 → Fin c, ∑ right : Fin 0 → Fin d,
    D.emptyInput.val.assignmentWeight left right) = 1
  have weight (left : Fin 0 → Fin c) (right : Fin 0 → Fin d) :
      D.emptyInput.val.assignmentWeight left right = 1 := by
    change ((∏ e : Fin 0, _) * (∏ v : Fin 0, _) * (∏ v : Fin 0, _)) = _
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero, Fin.prod_univ_zero, mul_one, mul_one]
  simp [weight]

def repeatDisjointUnion (input : D.CompletedInput) : ℕ → D.CompletedInput
  | 0 => D.emptyInput
  | n + 1 => D.disjointUnion (repeatDisjointUnion input n) input

theorem charge_repeatDisjointUnion (input : D.CompletedInput) (n : ℕ) :
    D.charge (D.repeatDisjointUnion input n) = n • D.charge input := by
  induction n with
  | zero => simp [repeatDisjointUnion]
  | succ n ih => rw [repeatDisjointUnion, charge_disjointUnion, ih, succ_nsmul]

theorem completedValue_repeatDisjointUnion (input : D.CompletedInput) (n : ℕ) :
    singleResidueValue D.completedPalette (D.repeatDisjointUnion input n) =
      singleResidueValue D.completedPalette input ^ n := by
  induction n with
  | zero => simp [repeatDisjointUnion]
  | succ n ih => rw [repeatDisjointUnion, completedValue_disjointUnion, ih, pow_succ]

/-- Charges represented by inputs of nonzero completed value. The
inverse charge is represented by taking the period minus one copies. -/
def nonzeroChargeSubgroup : AddSubgroup (ZMod D.period) where
  carrier := {q | ∃ input : D.CompletedInput,
    D.charge input = q ∧ singleResidueValue D.completedPalette input ≠ 0}
  zero_mem' := ⟨D.emptyInput, D.charge_emptyInput, by simp⟩
  add_mem' := by
    rintro a b ⟨i, hi, hni⟩ ⟨j, hj, hnj⟩
    refine ⟨D.disjointUnion i j, ?_, ?_⟩
    · rw [D.charge_disjointUnion, hi, hj]
    · rw [D.completedValue_disjointUnion]
      exact mul_ne_zero hni hnj
  neg_mem' := by
    rintro a ⟨i, hi, hni⟩
    have periodMul : D.period • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    refine ⟨D.repeatDisjointUnion i (D.period - 1), ?_, ?_⟩
    · rw [D.charge_repeatDisjointUnion, hi]
      apply add_right_cancel (b := a)
      rw [add_sub_one_nsmul D.period_pos.ne', periodMul, neg_add_cancel]
    · rw [D.completedValue_repeatDisjointUnion]
      exact pow_ne_zero _ hni

/-- A charge lies in the nonzero charge subgroup exactly when some input with that charge has
    nonzero value. -/
theorem mem_nonzeroChargeSubgroup {q : ZMod D.period} :
    q ∈ D.nonzeroChargeSubgroup ↔ ∃ input : D.CompletedInput,
      D.charge input = q ∧ singleResidueValue D.completedPalette input ≠ 0 :=
  Iff.rfl

/-- The opposite-charge witness is fixed by the palette and the charge. -/
theorem exists_oppositeChargeWitness {q : ZMod D.period} (hq : q ∈ D.nonzeroChargeSubgroup) :
    ∃ input : D.CompletedInput,
      D.charge input = -q ∧ singleResidueValue D.completedPalette input ≠ 0 :=
  D.mem_nonzeroChargeSubgroup.mp (D.nonzeroChargeSubgroup.neg_mem hq)

end TwinPhaseCompletionData

end
end SymPlGH.TwoSorted
