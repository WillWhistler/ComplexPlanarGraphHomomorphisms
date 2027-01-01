module

public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import PlanarHom.PlaneDrawingMap

/-!
# Keep precisely the listed ports on the boundary line

A continuous vertical shear fixes the listed ports, and raises any
unlisted point on the line into the open half-plane. This preserves
every occurrence and the literal order of the ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedPortDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.HardcoreLogicGadgets
open Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {n : ℕ} {ports : Fin n ↪ V}
variable (D : OrderedPortDrawing G ports)

private def privateLift (x : ℝ) : ℝ := ∏ i : Fin n, (x - (D.drawing.point (ports i)).1) ^ 2

private theorem privateLift_nonneg (x : ℝ) : 0 ≤ privateLift D x :=
  Finset.prod_nonneg (fun _ _ => sq_nonneg _)

private theorem privateLift_port (i : Fin n) : privateLift D (D.drawing.point (ports i)).1 = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem continuous_privateLift : Continuous (privateLift D) := by
  unfold privateLift
  exact continuous_finsetProd _ (fun _ _ => by fun_prop)

private def raiseBoundary : C(Plane,Plane) :=
  ⟨fun p => (p.1,p.2 + privateLift D p.1),
    continuous_fst.prodMk (continuous_snd.add ((continuous_privateLift D).comp continuous_fst))⟩

private theorem raiseBoundary_injective : Function.Injective (raiseBoundary D) := by
  intro p q equal
  have first := congrArg (fun x : Plane => x.1) equal
  have second := congrArg (fun x : Plane => x.2) equal
  change p.1 = q.1 at first
  change p.2 + privateLift D p.1 = q.2 + privateLift D q.1 at second
  rw [first] at second
  exact Prod.ext first (add_right_cancel second)

private def raised : OrderedPortDrawing G ports where
  drawing := mapPlaneDrawing D.drawing (raiseBoundary D) (raiseBoundary_injective D)
  nonnegative v := add_nonneg (D.nonnegative v) (privateLift_nonneg D _)
  curves e t ht := add_pos_of_pos_of_nonneg (D.curves e t ht) (privateLift_nonneg D _)
  axis i := by
    change (D.drawing.point (ports i)).2 + privateLift D (D.drawing.point (ports i)).1 = 0
    rw [privateLift_port,D.axis,add_zero]
  order := D.order

/-- Every private vertex can be made strictly interior while all
listed boundary points stay at their exact original coordinates. -/
theorem exists_drawing_privateHeight :
    ∃ D' : OrderedPortDrawing G ports,
      (∀ i, D'.drawing.point (ports i) = D.drawing.point (ports i)) ∧
      ∀ v, v ∉ Set.range ports → 0 < (D'.drawing.point v).2 := by
  refine ⟨raised D,?_,?_⟩
  · intro i
    apply Prod.ext
    · rfl
    · change (D.drawing.point (ports i)).2 + privateLift D (D.drawing.point (ports i)).1 = _
      rw [privateLift_port,add_zero]
  · intro v privateVertex
    change 0 < (D.drawing.point v).2 + privateLift D (D.drawing.point v).1
    rcases eq_or_lt_of_le (D.nonnegative v) with atLine | above
    · rw [← atLine,zero_add]
      apply Finset.prod_pos
      intro i _
      apply sq_pos_of_ne_zero
      intro equal
      have horizontal : (D.drawing.point v).1 = (D.drawing.point (ports i)).1 := sub_eq_zero.mp equal
      have coords : D.drawing.point (ports i) = D.drawing.point v :=
        Prod.ext horizontal.symm ((D.axis i).trans atLine)
      exact privateVertex ⟨i,D.drawing.point_injective coords⟩
    · exact add_pos_of_pos_of_nonneg above (privateLift_nonneg D _)

end SymPlGH.OrderedPortDrawing
