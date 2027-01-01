module

public import SymPlGH.Problem.StarCubeResidue

/-!
# A radial cube with two corners on its ordered boundary

The radial incidence code is shared with the star cube. The drawing
here exposes two adjacent corners, with all faces and all other
corners strictly above their boundary line.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace frame frameCode framePlane edgeNumber frameCode_get frameCode_valid
  evenCorner)
open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph unitInterval

private def cornerPoint : Face ⊕ Corner → IntegerStraightDrawing.Point
  | .inl i => ![(50, 1), (50, 44), (50, 100), (50, 24), (33, 26), (67, 26)] i
  | .inr j => ![(0, 0), (44, 57), (44, 17), (44, 32), (100, 0), (56, 57), (56, 17), (56, 32)] j

private theorem cornerPoint_injective : Function.Injective cornerPoint := by
  change ∀ x y, cornerPoint x = cornerPoint y → x = y
  decide

private theorem cornerPoint_edges_separated (e f : Arm) (different : e ≠ f) : IntegerStraightDrawing.Separated
    (cornerPoint (frame.src e)) (cornerPoint (frame.dst e))
    (cornerPoint (frame.src f)) (cornerPoint (frame.dst f)) := by
  revert different f
  obtain ⟨c,a⟩ := e
  fin_cases c <;> fin_cases a <;> decide

private theorem cornerPoint_edges_avoid (e : Arm) (v : Face ⊕ Corner) : IntegerStraightDrawing.Avoids
    (cornerPoint (frame.src e)) (cornerPoint (frame.dst e)) (cornerPoint v) := by
  revert v
  obtain ⟨c,a⟩ := e
  fin_cases c <;> fin_cases a <;> decide

private theorem corner_certificate : IntegerStraightDrawing.Certificate frame cornerPoint where
  injective := cornerPoint_injective
  nondegenerate := fun _ eq => Sum.inl_ne_inr (cornerPoint_injective eq)
  separated := cornerPoint_edges_separated
  avoids := cornerPoint_edges_avoid

private def codeIncidence : IncidenceEquiv frame (toPlanarHomGraph (frameCode.toGraph frameCode_valid)) where
  vertex := Equiv.refl _
  edge := edgeNumber
  src_eq a := congrArg Sum.inl (Fin.ext (congrArg Prod.fst (frameCode_get a)))
  dst_eq a := congrArg Sum.inr (Fin.ext (congrArg Prod.snd (frameCode_get a)))

private def cornerDrawing : PlaneDrawing frame := IntegerStraightDrawing.drawing corner_certificate

private def codeDrawing : PlaneDrawing (toPlanarHomGraph (frameCode.toGraph frameCode_valid)) :=
  cornerDrawing.transport codeIncidence

private theorem nonnegative : ∀ v, 0 ≤ (cornerPoint v).2 := by decide
private theorem positive_face : ∀ v : Face, 0 < (cornerPoint (.inl v)).2 := by decide

private theorem edge_positive (e : Arm) (t : I) (inside : Inside t) :
    0 < (cornerDrawing.curve e t).2 := by
  change 0 < (1 - (t : ℝ)) * ((cornerPoint (frame.src e)).2 : ℝ) +
    (t : ℝ) * ((cornerPoint (.inr e.1)).2 : ℝ)
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr inside.2)
    (by exact_mod_cast positive_face (armFace e.1 e.2)))
    (mul_nonneg inside.1.le (by exact_mod_cast nonnegative (.inr e.1)))

/-- The adjacent corners whose coordinate bits differ at axis two. -/
def ports : Fin 2 ↪ Face ⊕ Corner :=
  ⟨fun i => .inr (![0,4] i), by decide⟩

/-- Both ports lie on a common boundary line in the specified order. -/
theorem frame_ordered : framePlane.HasOrderedBoundary ports := by
  refine ⟨codeDrawing,?_,?_,?_,?_⟩
  · intro v
    change 0 ≤ ((cornerPoint v).2 : ℝ)
    exact_mod_cast nonnegative v
  · intro e t ht
    exact edge_positive (edgeNumber.symm e) t ht
  · intro i
    change ((cornerPoint (ports i)).2 : ℝ) = 0
    exact_mod_cast (show (cornerPoint (ports i)).2 = 0 by fin_cases i <;> rfl)
  · intro i j lt
    have pair : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨rfl,rfl⟩ := pair
    change ((cornerPoint (ports 0)).1 : ℝ) < ((cornerPoint (ports 1)).1 : ℝ)
    exact_mod_cast (show (cornerPoint (ports 0)).1 < (cornerPoint (ports 1)).1 by decide)

end SymPlGH.TwoSorted.DerivativeCube
