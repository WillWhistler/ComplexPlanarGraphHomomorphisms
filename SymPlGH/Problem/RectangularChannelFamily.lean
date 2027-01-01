module

public import SymPlGH.Problem.ChannelRectangleAdjoint
public import SymPlGH.Problem.ChannelRectangleReadouts
public import SymPlGH.Core.Finite.FiniteAnchoredChannels

/-!
# The actual rectangular channel family

An arrow consists of an anchored operator with a projectively
exact planar Choi graph. Pasting and adjoint reflection preserve
this realization. Both readout rays belong to the binary frame
of the same label palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix

variable {C : Type} [Fintype C]

/-- A projective Choi value of a graph in an ordered rectangle. -/
def RectangularChoiGraphValue (tables : Set (Matrix C C ℂ))
    (A : Matrix (C × C) (C × C) ℂ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 4 ⊕ V) E),
    Nonempty (ChannelRectangle G) ∧
      ∃ W : E → Matrix C C ℂ, (∀ e, W e ∈ tables) ∧
        ∃ c : ℂˣ, A = (c : ℂ) • fourTerminalChoiOperator G W (fun _ => 1)

namespace RectangularChoiGraphValue

variable {tables : Set (Matrix C C ℂ)} {A B : Matrix (C × C) (C × C) ℂ}

/-- Products of rectangular Choi graph values are rectangular Choi graph values. -/
theorem mul (left : RectangularChoiGraphValue tables A)
    (right : RectangularChoiGraphValue tables B) : RectangularChoiGraphValue tables (B * A) := by
  rcases left with ⟨V,E,_,_,G,⟨L⟩,W,hW,c,rfl⟩
  rcases right with ⟨U,F,_,_,H,⟨R⟩,Z,hZ,d,rfl⟩
  refine ⟨Bool ⊕ (V ⊕ U),E ⊕ F,inferInstance,inferInstance,channelSeriesGraph G H,
    ⟨L.series R⟩,Sum.elim W Z,Sum.rec hW hZ,d*c,?_⟩
  rw [fourTerminalChoiOperator_series, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem scale_occurrence_tables {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 4 ⊕ V) E) (W : E → Matrix C C ℂ) (c : E → ℂ) :
    fourTerminalChoiOperator G (fun e => c e • W e) (fun _ => 1) =
      (∏ e, c e) • fourTerminalChoiOperator G W (fun _ => 1) := by
  ext p q
  simp only [fourTerminalChoiOperator, adjacentChoiOperator, Matrix.of_apply,
    boundaryGraphValue, Finset.prod_const_one, one_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.mul_sum]

/-- A projective conjugate representative of each primitive table
gives an adjoint in the original palette. -/
theorem adjoint (conjugate : ∀ W ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ,
      W.map star = (c : ℂ) • Z)
    (h : RectangularChoiGraphValue tables A) : RectangularChoiGraphValue tables Aᴴ := by
  rcases h with ⟨V,E,_,_,G,⟨D⟩,W,hW,c,rfl⟩
  choose Z hZ d hd using fun e => conjugate (W e) (hW e)
  have scales : (↑(∏ e, d e) : ℂ) = ∏ e, (d e : ℂ) := map_prod (Units.coeHom ℂ) _ _
  have label : (fun e => (W e).map star) = (fun e => (d e : ℂ) • Z e) := funext hd
  refine ⟨V,E,inferInstance,inferInstance,channelAdjointGraph G,⟨D.reflect⟩,Z,hZ,
    star c * ∏ e, d e,?_⟩
  rw [Matrix.conjTranspose_smul, ← fourTerminalChoiOperator_adjoint, label,
    scale_occurrence_tables, smul_smul, Units.val_mul, scales]
  rfl

/-- The row or column readout of a rectangular Choi graph value is a planar binary graph value. -/
theorem readout (h : RectangularChoiGraphValue tables A) (rows : Bool) :
    PlanarBinaryGraphValue tables ((if rows then channelTraceReadout else channelDiagonalReadout) A) := by
  rcases h with ⟨V,E,_,_,G,⟨D⟩,W,hW,c,rfl⟩
  refine ⟨V,E,inferInstance,inferInstance,rectangleReadout G rows,
    D.rectangleReadout_planar rows,W,hW,c,?_⟩
  rw [coloredSignature_rectangleReadout]
  cases rows <;> ext i j <;> rfl

/-- Rectangular arrows at one colour sort form a closed family
with both binary readout frames inherited from actual values. -/
def channelFamily (tables : Set (Matrix C C ℂ))
    (conjugate : ∀ W ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ, W.map star = (c : ℂ) • Z)
    (finiteBinaries : (projectiveRay ℂ '' {B | PlanarBinaryGraphValue tables B}).Finite) :
    ProjectedChannelFamily (fun _ : Unit => C) where
  arrows _ _ P Q := {A | ChannelAnchorLaws P Q A ∧ RectangularChoiGraphValue tables A}
  anchored h := h.1
  comp_mem a b := ⟨a.1.comp b.1, a.2.mul b.2⟩
  adjoint_mem h := ⟨h.1.adjoint, h.2.adjoint conjugate⟩
  diagonalRays _ _ := by
    apply finiteBinaries.subset
    rintro _ ⟨_,⟨A,⟨_,ha⟩,rfl⟩,rfl⟩
    exact ⟨_,ha.readout false,rfl⟩
  traceRays _ _ := by
    apply finiteBinaries.subset
    rintro _ ⟨_,⟨A,⟨_,ha⟩,rfl⟩,rfl⟩
    exact ⟨_,ha.readout true,rfl⟩

end RectangularChoiGraphValue
end SymPlGH
