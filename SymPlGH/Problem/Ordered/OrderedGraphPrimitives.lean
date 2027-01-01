module

public import SymPlGH.Problem.CopyVertexGraph
public import SymPlGH.Problem.Graph.GraphNormAssembly

/-!
# Ordered graph primitives and their norm set

A single edge is drawn with both endpoints exposed. Ordinary COPY
at any arity is the equality star, whose squared norm is the colour
count at positive arity and its square at arity zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph SymPlGH unitInterval
open scoped Classical Matrix

/-- A single occurrence between the two exposed vertices. -/
def boundaryEdgeGraph : MultiGraph (Fin 2 ⊕ Empty) Unit where
  src _ := .inl 0
  dst _ := .inl 1

def edgeBoundaryPoint (a : Fin 2 ⊕ Empty) : Plane :=
  Sum.elim (fun i => ((i.val : ℝ),0)) Empty.elim a

def edgeBoundaryArc : C(I, Plane) where
  toFun t := ((t : ℝ),(t : ℝ)*(1-(t : ℝ)))
  continuous_toFun := by fun_prop

def boundaryEdgeDrawing : PlaneDrawing boundaryEdgeGraph where
  point := edgeBoundaryPoint
  point_injective := by
    rintro (i | v) (j | w) eq
    · have scalar : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst eq
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast scalar))
    · exact w.elim
    · exact v.elim
    · exact v.elim
  curve _ := edgeBoundaryArc
  curve_zero _ := by simp [boundaryEdgeGraph,edgeBoundaryPoint,edgeBoundaryArc]
  curve_one _ := by simp [boundaryEdgeGraph,edgeBoundaryPoint,edgeBoundaryArc]
  interior_injective e f s t _ _ eq :=
    ⟨Subsingleton.elim _ _, Subtype.ext (congrArg Prod.fst eq)⟩
  interior_avoids e t ht v eq := by
    rcases v with j | v
    · have height : (t : ℝ)*(1-(t : ℝ)) = 0 := congrArg Prod.snd eq
      exact (mul_pos ht.1 (sub_pos.mpr ht.2)).ne' height
    · exact v.elim

/-- The ordered boundary drawing of the single boundary edge. -/
def boundaryEdgeOrderedDrawing : OrderedBoundaryDrawing boundaryEdgeGraph where
  drawing := boundaryEdgeDrawing
  boundaryAxis _ := rfl
  boundaryOrder i j h := by
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from h)
  privateVertices := fun v => v.elim
  privateCurves _ _ ht := mul_pos ht.1 (sub_pos.mpr ht.2)

variable {C K : Type} [Fintype C] [Field K]

/-- The value of a single boundary edge is the matrix entry. -/
theorem boundaryGraphValue_boundaryEdge (A : Matrix C C K) (x : Fin 2 → C) :
    boundaryGraphValue boundaryEdgeGraph (fun _ => A) (fun _ => 1) x = A (x 0) (x 1) := by
  simp [boundaryGraphValue,boundaryEdgeGraph]

/-- The single-edge tensor of a table is actual. -/
theorem boundaryEdgeTensor_actual (tables : Set (Matrix C C K)) (A : Matrix C C K)
    (hA : A ∈ tables) : (fun x : Fin 2 → C => A (x 0) (x 1)) ∈ orderedBoundaryGraphValues tables 2 :=
  ⟨Empty,Unit,inferInstance,inferInstance,boundaryEdgeGraph,
    ⟨boundaryEdgeOrderedDrawing⟩,(fun _ => A),fun _ => hA,
    (funext (boundaryGraphValue_boundaryEdge A)).symm⟩

variable [DecidableEq C]

/-- If the identity matrix is an allowed table, the copy vertex on `n` boundary vertices gives an
    ordered boundary graph value. -/
theorem boundaryCopyVertex_actual (tables : Set (Matrix C C K)) (identity : 1 ∈ tables) (n : ℕ) :
    boundaryGraphValue (copyVertexGraph n) (fun _ => (1 : Matrix C C K)) (fun _ => 1) ∈
      orderedBoundaryGraphValues tables n :=
  ⟨Unit,Fin n,inferInstance,inferInstance,copyVertexGraph n,⟨copyVertexOrderedDrawing n⟩,
    (fun _ => 1),fun _ => identity,rfl⟩

/-- Only one norm per interaction and the two possible COPY norms
are needed, together with one for the empty diagram. -/
def graphPrimitiveNorms (conjugate : K →+* K) (tables : Set (Matrix C C K)) : Set K :=
  {1,(Fintype.card C : K),(Fintype.card C : K)^2} ∪
    (fun A : Matrix C C K => tensorSquaredNorm conjugate (fun x : Fin 2 → C => A (x 0) (x 1))) ''
      tables

omit [DecidableEq C] in
/-- A finite set of tables has finitely many graph primitive norms. -/
theorem finite_graphPrimitiveNorms (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (finite : tables.Finite) : (graphPrimitiveNorms conjugate tables).Finite := by
  exact (by simp : ({1,(Fintype.card C : K),(Fintype.card C : K)^2} : Set K).Finite).union
    (finite.image _)

omit [DecidableEq C] in
/-- A single edge carrying an allowed table, read as a two-pin tensor, has a norm assembly over the
    graph primitive norms. -/
theorem boundaryEdgeTensor_normAssembly (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (A : Matrix C C K) (hA : A ∈ tables) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) 2
      (fun x : Fin 2 → C => A (x 0) (x 1)) :=
  .primitive (Or.inr ⟨A,hA,rfl⟩)

/-- The copy vertex tensor on `n` pins has a norm assembly over the graph primitive norms. -/
theorem boundaryCopyVertex_normAssembly (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (n : ℕ) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) n
      (boundaryGraphValue (copyVertexGraph n) (fun _ => (1 : Matrix C C K)) (fun _ => 1)) := by
  apply OrderedGraphNormAssembly.primitive
  left
  cases n with
  | zero =>
    unfold tensorSquaredNorm
    simp only [boundaryGraphValue_copyVertex_zero, map_natCast, Fintype.sum_unique,← pow_two]
    simp
  | succ n =>
    rw [tensorSquaredNorm,copyVertex_squaredNorm]
    simp

end SymPlGH
