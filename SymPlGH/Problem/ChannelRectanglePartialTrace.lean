module

public import SymPlGH.Problem.RectangularChannelFamily
public import PlanarHom.PlanarNeighborhoods

/-!
# Planar partial trace of a rectangular Choi tensor

Two joined ports on the right side become a single private vertex.
The two left ports remain exposed. The fold is injective at every
private point and fixes the two remaining boundary colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval SymPlGH
open scoped Classical Matrix

variable {V E : Type}

def mergeRightPorts : Fin 4 ⊕ V → Bool ⊕ (Unit ⊕ V)
  | .inl i => ![.inl false,.inr (.inl ()),.inr (.inl ()),.inl true] i
  | .inr v => .inr (.inr v)

/-- Close the two right ports at one new private vertex. -/
def traceRightSide (G : MultiGraph (Fin 4 ⊕ V) E) : TwoTerminal (Unit ⊕ V) E where
  src e := mergeRightPorts (G.src e)
  dst e := mergeRightPorts (G.dst e)

private def foldRightSide : C(Plane,Plane) where
  toFun p := ((1-p.1)*p.2,p.1)
  continuous_toFun := by fun_prop

private theorem foldRightSide_inj {p q : Plane}
    (left : p.1 < 1) (eq : foldRightSide p = foldRightSide q) : p = q := by
  have hx : (foldRightSide p).2 = (foldRightSide q).2 := congrArg Prod.snd eq
  have x : p.1 = q.1 := hx
  have y : (1-p.1)*p.2 = (1-q.1)*q.2 := congrArg Prod.fst eq
  rw [← x] at y
  exact Prod.ext x (mul_left_cancel₀ (sub_pos.mpr left).ne' y)

namespace ChannelRectangle

variable {G : MultiGraph (Fin 4 ⊕ V) E} (D : ChannelRectangle G)

private def tracedPoint : Bool ⊕ (Unit ⊕ V) → Plane
  | .inl false => (0,0)
  | .inl true => (1,0)
  | .inr (.inl _) => (0,1)
  | .inr (.inr v) => foldRightSide (D.drawing.point (.inr v))

private theorem tracedPoint_eq (v : Fin 4 ⊕ V) :
    tracedPoint D (mergeRightPorts v) = foldRightSide (D.drawing.point v) := by
  rcases v with i | v
  · rw [D.corners]
    fin_cases i <;> norm_num [tracedPoint,mergeRightPorts,foldRightSide,channelCorner]
  · rfl

private def tracedDrawing : PlaneDrawing (traceRightSide G) where
  point := tracedPoint D
  point_injective := by
    rintro (a | (⟨⟩ | v)) (b | (⟨⟩ | w)) eq
    · by_cases same : a = b
      · exact congrArg Sum.inl same
      · have x := congrArg Prod.fst eq
        cases a <;> cases b <;> norm_num [tracedPoint] at *
    · have y := congrArg Prod.snd eq
      cases a <;> norm_num [tracedPoint] at y
    · have y := congrArg Prod.snd eq
      exact ((D.privateVertices w).1.1.ne' (by cases a <;> exact y.symm)).elim
    · have y := congrArg Prod.snd eq
      cases b <;> norm_num [tracedPoint] at y
    · rfl
    · have y := congrArg Prod.snd eq
      exact ((D.privateVertices w).1.2.ne y.symm).elim
    · have y := congrArg Prod.snd eq
      exact ((D.privateVertices v).1.1.ne' (by cases b <;> exact y)).elim
    · have y := congrArg Prod.snd eq
      exact ((D.privateVertices v).1.2.ne y).elim
    · have h := D.drawing.point_injective (foldRightSide_inj (D.privateVertices v).1.2 eq)
      exact congrArg (fun z => Sum.inr (Sum.inr z)) (Sum.inr.inj h)
  curve e := foldRightSide.comp (D.drawing.curve e)
  curve_zero e := by
    rw [ContinuousMap.comp_apply, D.drawing.curve_zero]
    exact (tracedPoint_eq D (G.src e)).symm
  curve_one e := by
    rw [ContinuousMap.comp_apply, D.drawing.curve_one]
    exact (tracedPoint_eq D (G.dst e)).symm
  interior_injective e f s t hs ht eq :=
    D.drawing.interior_injective e f s t hs ht (foldRightSide_inj (D.privateCurves e s hs).1.2 eq)
  interior_avoids e t ht u eq := by
    rcases u with b | (p | v)
    · have y := congrArg Prod.snd eq
      exact (D.privateCurves e t ht).1.1.ne' (by cases b <;> exact y)
    · have y := congrArg Prod.snd eq
      exact (D.privateCurves e t ht).1.2.ne y
    · exact D.drawing.interior_avoids e t ht (.inr v)
        (foldRightSide_inj (D.privateCurves e t ht).1.2 eq)

/-- The retained ports after a one-sided trace are outer-cofacial. -/
theorem traceRightSide_planar (D : ChannelRectangle G) :
    PlanarEdgeGadget (traceRightSide G) := by
  let T := tracedDrawing D
  have points (v : Bool ⊕ (Unit ⊕ V)) : 0 ≤ (T.point v).2 := by
    rcases v with b | (u | v)
    · cases b <;> exact le_rfl
    · exact zero_le_one
    · exact (D.privateVertices v).1.1.le
  refine ⟨T, T.outerCofacial_of_upperHalfPlane ?_ (.inl false) (.inl true) rfl rfl⟩
  intro p hp
  rcases hp with h | h
  · obtain ⟨v,rfl⟩ := h
    exact points v
  · simp only [Set.mem_iUnion, Set.mem_range] at h
    obtain ⟨e,t,rfl⟩ := h
    rcases eq_or_ne t 0 with rfl | h0
    · rw [T.curve_zero]
      exact points _
    rcases eq_or_ne t 1 with rfl | h1
    · rw [T.curve_one]
      exact points _
    exact (D.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).1.1.le

end ChannelRectangle

variable {C : Type} [Fintype C] [Fintype V] [Fintype E]

omit [Fintype C] [Fintype V] in
private theorem colouring_mergeRight (a b : C) (middle : Unit → C) (colour : V → C)
    (p : Fin 4 ⊕ V) :
    extend a b (Sum.elim middle colour) (mergeRightPorts p) =
      Sum.elim ![a,middle (),middle (),b] colour p := by
  rcases p with i | v
  · fin_cases i <;> rfl
  · rfl

/-- Partial trace on the target colour coordinates of a Choi operator. -/
def channelSourceMarginal (A : Matrix (C × C) (C × C) ℂ) : Matrix C C ℂ :=
  Matrix.of fun i j => ∑ k, A (k,k) (i,j)

/-- Tracing the right side of a four-terminal gadget gives the source marginal of its Choi
    operator. -/
theorem coloredSignature_traceRightSide (G : MultiGraph (Fin 4 ⊕ V) E)
    (W : E → Matrix C C ℂ) :
    coloredSignature (traceRightSide G) W (fun _ => 1) =
      channelSourceMarginal (fourTerminalChoiOperator G W (fun _ => 1)) := by
  ext i j
  simp only [coloredSignature, Finset.prod_const_one, one_mul, sum_colorings_sum,
    channelSourceMarginal, fourTerminalChoiOperator, adjacentChoiOperator, Matrix.of_apply,
    boundaryGraphValue]
  apply Finset.sum_equiv (Equiv.funUnique Unit C) (by simp)
  intro label _
  apply Finset.sum_congr rfl
  intro colour _
  simp only [traceRightSide, colouring_mergeRight, Equiv.funUnique_apply]

private theorem fourTerminalChoiOperator_reflection
    (G : MultiGraph (Fin 4 ⊕ V) E) (W : E → Matrix C C ℂ) :
    fourTerminalChoiOperator (channelAdjointGraph G) W (fun _ => 1) =
      (fourTerminalChoiOperator G W (fun _ => 1))ᵀ := by
  let conjugate := fun e => (W e).map star
  have twice : (fun e => (conjugate e).map star) = W := by
    funext e
    ext i j
    exact star_star (W e i j)
  have eq := fourTerminalChoiOperator_adjoint G conjugate
  rw [twice] at eq
  rw [eq]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, fourTerminalChoiOperator,
    adjacentChoiOperator, Matrix.of_apply, boundaryGraphValue, Finset.prod_const_one, one_mul,
    conjugate, Matrix.map_apply, star_sum, star_prod, star_star]

namespace RectangularChoiGraphValue

variable {A : Matrix (C × C) (C × C) ℂ} {tables : Set (Matrix C C ℂ)}

omit [Fintype V] [Fintype E] in
/-- If a rectangular Choi graph value exists for `A`, then the source marginal of `A` is a planar
    binary graph value. -/
theorem source_marginal (h : RectangularChoiGraphValue tables A) :
    PlanarBinaryGraphValue tables (channelSourceMarginal A) := by
  rcases h with ⟨V',E',_,_,G,⟨D⟩,W,hW,c,rfl⟩
  refine ⟨Unit ⊕ V',E',inferInstance,inferInstance,traceRightSide G,
    D.traceRightSide_planar,W,hW,c,?_⟩
  rw [coloredSignature_traceRightSide]
  ext i j
  simp only [channelSourceMarginal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [Fintype V] [Fintype E] in
/-- The transpose of a rectangular Choi graph value is a rectangular Choi graph value. -/
theorem transpose (h : RectangularChoiGraphValue tables A) :
    RectangularChoiGraphValue tables Aᵀ := by
  rcases h with ⟨V',E',vf,ef,G,⟨D⟩,W,hW,c,rfl⟩
  exact ⟨V',E',vf,ef,channelAdjointGraph G,⟨D.reflect⟩,W,hW,c,
    by rw [fourTerminalChoiOperator_reflection, Matrix.transpose_smul]⟩

end RectangularChoiGraphValue
end SymPlGH
