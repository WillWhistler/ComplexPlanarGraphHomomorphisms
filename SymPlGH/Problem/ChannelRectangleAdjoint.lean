module

public import SymPlGH.Problem.ChannelRectangleValue
public import PlanarHom.PlanarTransport

/-!
# Adjoint of a rectangular channel graph

Left and right are exchanged by reflection of the square. Conjugating
each occurrence table conjugates the whole boundary evaluation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph SymPlGH
open scoped Classical Matrix

variable {V E : Type}

def reverseSides : Fin 4 ≃ Fin 4 :=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)

def reverseSideVertex : Fin 4 ⊕ V ≃ Fin 4 ⊕ V :=
  reverseSides.sumCongr (Equiv.refl V)

/-- Exchange left and right while retaining every edge occurrence. -/
def channelAdjointGraph (G : MultiGraph (Fin 4 ⊕ V) E) : MultiGraph (Fin 4 ⊕ V) E :=
  G.reindex reverseSideVertex (Equiv.refl E)

def horizontalReflection : C(Plane,Plane) where
  toFun p := (1-p.1,p.2)
  continuous_toFun := by fun_prop

theorem reflection_inj : Function.Injective horizontalReflection := by
  intro p q h
  have x : 1 - p.1 = 1 - q.1 := congrArg Prod.fst h
  have y : (horizontalReflection p).2 = (horizontalReflection q).2 := congrArg Prod.snd h
  exact Prod.ext (sub_right_inj.mp x) y

namespace ChannelRectangle

variable {G : MultiGraph (Fin 4 ⊕ V) E}

/-- Horizontal reflection returns the adjoint graph to the same
rectangular convention. -/
def reflect (D : ChannelRectangle G) : ChannelRectangle (channelAdjointGraph G) := by
  let R := D.drawing.transport (G.reindexEquiv reverseSideVertex (Equiv.refl E))
  refine {
    drawing := {
      point := horizontalReflection ∘ R.point
      point_injective := reflection_inj.comp R.point_injective
      curve e := horizontalReflection.comp (R.curve e)
      curve_zero e := congrArg (fun p => horizontalReflection p) (R.curve_zero e)
      curve_one e := congrArg (fun p => horizontalReflection p) (R.curve_one e)
      interior_injective e f s t hs ht eq := R.interior_injective e f s t hs ht (reflection_inj eq)
      interior_avoids e t ht v eq := R.interior_avoids e t ht v (reflection_inj eq) }
    corners := ?_
    privateVertices := ?_
    privateCurves := ?_ }
  · intro i
    have numbering : ∀ j, reverseSides.symm j = ![1,0,3,2] j := by decide
    have corner (j : Fin 4) :
        horizontalReflection (channelCorner (reverseSides.symm j)) = channelCorner j := by
      rw [numbering]
      fin_cases j <;> norm_num [horizontalReflection,channelCorner]
    change horizontalReflection (D.drawing.point (.inl (reverseSides.symm i))) = channelCorner i
    rw [D.corners, corner]
  · intro v
    have h := D.privateVertices v
    exact ⟨⟨sub_pos.mpr h.1.2, sub_lt_self _ h.1.1⟩,h.2⟩
  · intro e t ht
    have h := D.privateCurves e t ht
    exact ⟨⟨sub_pos.mpr h.1.2, sub_lt_self _ h.1.1⟩,h.2⟩

end ChannelRectangle

variable [Fintype V] [Fintype E] {C : Type} [Fintype C]

omit [Fintype V] [Fintype C] in
private theorem colour_reflected (a b b' a' : C) (colour : V → C) (v : Fin 4 ⊕ V) :
    Sum.elim ![a,b,b',a'] colour (reverseSideVertex v) = Sum.elim ![b,a,a',b'] colour v := by
  rcases v with i | v
  · fin_cases i <;> rfl
  · rfl

/-- The conjugate reflection evaluates exactly to the Hilbert–Schmidt adjoint. -/
theorem fourTerminalChoiOperator_adjoint
    (G : MultiGraph (Fin 4 ⊕ V) E) (W : E → Matrix C C ℂ) :
    fourTerminalChoiOperator (channelAdjointGraph G) (fun e => (W e).map star) (fun _ => 1) =
      (fourTerminalChoiOperator G W (fun _ => 1))ᴴ := by
  ext i j
  simp only [fourTerminalChoiOperator, adjacentChoiOperator, Matrix.of_apply, boundaryGraphValue,
    Finset.prod_const_one, one_mul, channelAdjointGraph, MultiGraph.reindex,
    Equiv.refl_symm, Equiv.refl_apply, colour_reflected, Matrix.map_apply,
    Matrix.conjTranspose_apply, star_sum, star_prod]

end SymPlGH
