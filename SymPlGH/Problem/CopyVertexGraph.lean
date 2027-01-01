module

public import SymPlGH.Problem.BoundaryGramDrawing
public import SymPlGH.Problem.BoundaryGraphValue

/-!
# The structural COPY vertex as an ordered graph

One equality-labelled edge joins each exposed port to a common
private vertex. Its finite squared-norm set includes the
zero-port colour count and all positive arities.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval
open scoped Classical

/-- A central private vertex and one edge occurrence per port. -/
def copyVertexGraph (n : ℕ) : MultiGraph (Fin n ⊕ Unit) (Fin n) where
  src i := .inl i
  dst _ := .inr ()

def copyVertexPoint {n : ℕ} : Fin n ⊕ Unit → Plane
  | .inl i => ((i.val : ℝ),0)
  | .inr _ => (0,1)

def copyVertexCurve {n : ℕ} (i : Fin n) : C(I, Plane) where
  toFun t := ((i.val : ℝ) * (1-(t : ℝ)), (t : ℝ))
  continuous_toFun := by fun_prop

def copyVertexDrawing (n : ℕ) : PlaneDrawing (copyVertexGraph n) where
  point := copyVertexPoint
  point_injective := by
    rintro (i|⟨⟩) (j|⟨⟩) eq
    · have horizontal : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst eq
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast horizontal))
    · exact False.elim (zero_ne_one (congrArg Prod.snd eq))
    · exact False.elim (one_ne_zero (congrArg Prod.snd eq))
    · rfl
  curve := copyVertexCurve
  curve_zero i := by simp [copyVertexCurve,copyVertexGraph,copyVertexPoint]
  curve_one i := by simp [copyVertexCurve,copyVertexGraph,copyVertexPoint]
  interior_injective i j s t hs _ eq := by
    have height : (s : ℝ) = t.val := congrArg Prod.snd eq
    have st : s = t := Subtype.ext height
    subst t
    have width : (i.val : ℝ) * (1-(s : ℝ)) = (j.val : ℝ) * (1-(s : ℝ)) :=
      congrArg Prod.fst eq
    have ports := mul_right_cancel₀ (sub_ne_zero.mpr hs.2.ne') width
    exact ⟨Fin.ext (by exact_mod_cast ports),rfl⟩
  interior_avoids i t ht v eq := by
    have height : (t : ℝ) = (copyVertexPoint v).2 := congrArg Prod.snd eq
    rcases v with j | v
    · exact ht.1.ne' height
    · exact ht.2.ne height

/-- The ports of a COPY vertex occur in their declared order. -/
def copyVertexOrderedDrawing (n : ℕ) : OrderedBoundaryDrawing (copyVertexGraph n) where
  drawing := copyVertexDrawing n
  boundaryAxis := fun _ => rfl
  boundaryOrder := by
    intro i j lt
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from lt)
  privateVertices := fun _ => zero_lt_one
  privateCurves := fun _ _ ht => ht.1

variable {C K : Type} [Fintype C] [CommSemiring K] [DecidableEq C]

/-- Literal value of the unmarked structural graph at every pin. -/
theorem boundaryGraphValue_copyVertex (n : ℕ) (pins : Fin n → C) :
    boundaryGraphValue (copyVertexGraph n) (fun _ => (1 : Matrix C C K)) (fun _ => 1) pins =
      ∑ c : C, ∏ i, if pins i = c then (1 : K) else 0 := by
  let _ : DecidableEq Unit := Classical.decEq _
  unfold boundaryGraphValue
  apply Fintype.sum_equiv (Equiv.funUnique Unit C)
  intro f
  simp only [copyVertexGraph,Sum.elim_inl,Sum.elim_inr, Finset.prod_const_one,one_mul,
    Equiv.funUnique_apply,Matrix.one_apply]
  rfl

/-- The copy vertex of degree zero with identity edge matrices has boundary graph value `|C|`. -/
theorem boundaryGraphValue_copyVertex_zero (pins : Fin 0 → C) :
    boundaryGraphValue (copyVertexGraph 0) (fun _ => (1 : Matrix C C K)) (fun _ => 1) pins =
      (Fintype.card C : K) := by
  rw [boundaryGraphValue_copyVertex]
  simp

/-- A nonempty COPY word selects exactly the constant assignments. -/
theorem boundaryGraphValue_copyVertex_succ (n : ℕ) (pins : Fin (n+1) → C) :
    boundaryGraphValue (copyVertexGraph (n+1)) (fun _ => (1 : Matrix C C K)) (fun _ => 1) pins =
      if ∀ i, pins i = pins 0 then 1 else 0 := by
  rw [boundaryGraphValue_copyVertex,Finset.sum_eq_single (pins 0)]
  · by_cases constant : ∀ i, pins i = pins 0
    · simp [constant]
    · obtain ⟨i,diff⟩ := not_forall.mp constant
      rw [ite_eq_right constant]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right diff)
  · intro c _ ne
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (ite_eq_right (Ne.symm ne))
  · simp

/-- At positive arity, the squared norm of COPY is its colour count. -/
theorem copyVertex_squaredNorm (conjugate : K →+* K) (n : ℕ) :
    (∑ pins : Fin (n+1) → C,
      conjugate (boundaryGraphValue (copyVertexGraph (n+1))
        (fun _ => (1 : Matrix C C K)) (fun _ => 1) pins) *
      boundaryGraphValue (copyVertexGraph (n+1))
        (fun _ => (1 : Matrix C C K)) (fun _ => 1) pins) = (Fintype.card C : K) := by
  let constant (p : Fin (n+1) → C) := ∀ i, p i = p 0
  have value (p : Fin (n+1) → C) :
      conjugate (boundaryGraphValue (copyVertexGraph (n+1))
        (fun _ => (1 : Matrix C C K)) (fun _ => 1) p) *
        boundaryGraphValue (copyVertexGraph (n+1))
          (fun _ => (1 : Matrix C C K)) (fun _ => 1) p =
      if constant p then 1 else 0 := by
    rw [boundaryGraphValue_copyVertex_succ]
    change conjugate (if constant p then 1 else 0) * (if constant p then 1 else 0) = _
    by_cases same : constant p
    · simp only [ite_eq_left same,map_one,one_mul]
    · simp only [ite_eq_right same,map_zero,zero_mul]
  simp only [value]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have count : (Finset.univ.filter constant).card = Fintype.card {p // constant p} :=
    (Fintype.card_of_subtype _ (by simp)).symm
  let colors : {p // constant p} ≃ C :=
    { toFun := fun p => p.val 0
      invFun := fun x => ⟨fun _ => x,fun _ => rfl⟩
      left_inv := fun p => Subtype.ext (funext p.property).symm
      right_inv := fun _ => rfl }
  rw [count,Fintype.card_congr colors]

end SymPlGH
