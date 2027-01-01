module

public import SymPlGH.Problem.Local.LocalPeriodRawType
public import PlanarHom.IntegerStraightDrawing
public import PlanarHom.PlanarTransport

/-!
# The ordered radial frame of the cube

The six cube faces are rows and the eight corners are columns.
A column joins the three faces containing its corner. Two incident
faces have boundary ports in an exact straight-line drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom PlanarHom.MultiGraph unitInterval

/-- The six faces of the cube. -/
abbrev Face := Fin 6
/-- The eight corners of the cube. -/
abbrev Corner := Fin 8
/-- The three axes of the cube. -/
abbrev Axis := Fin 3
/-- The arms of the frame: a corner and an axis. -/
abbrev Arm := Corner × Axis

/-- Each axis gives two faces, ordered by the coordinate bit. -/
def face (axis : Axis) (bit : Bool) : Face :=
  ⟨2 * axis.val + (if bit then 1 else 0), by have := axis.isLt; split <;> omega⟩

/-- The coordinate of a corner along an axis. -/
def cornerBit (c : Corner) (axis : Axis) : Bool := c.val.testBit axis.val

/-- The face reached by the arm of a corner along an axis. -/
def armFace (c : Corner) (axis : Axis) : Face := face axis (cornerBit c axis)

/-- The radial graph has one edge per corner and axis. -/
def frame : MultiGraph (Face ⊕ Corner) Arm where
  src e := .inl (armFace e.1 e.2)
  dst e := .inr e.1

def StarCubeFrame.framePoint : Face ⊕ Corner → IntegerStraightDrawing.Point
  | .inl i => ![(0, 0), (96, 30), (185, 0), (59, 30), (55, 75), (85, 15)] i
  | .inr j => ![(0, 185), (112, 35), (38, 35), (70, 45), (90, 5), (122, 15), (48, 15), (80, 25)] j
open StarCubeFrame

private theorem framePoint_injective : Function.Injective framePoint := by
  change ∀ x y, framePoint x = framePoint y → x = y
  decide

private theorem frame_edges_separated (e f : Arm) (different : e ≠ f) : IntegerStraightDrawing.Separated
    (framePoint (frame.src e)) (framePoint (frame.dst e))
    (framePoint (frame.src f)) (framePoint (frame.dst f)) := by
  revert different f
  obtain ⟨c, a⟩ := e
  fin_cases c <;> fin_cases a <;> decide

private theorem frame_edges_avoid (e : Arm) (v : Face ⊕ Corner) : IntegerStraightDrawing.Avoids
    (framePoint (frame.src e)) (framePoint (frame.dst e)) (framePoint v) := by
  revert v
  obtain ⟨c, a⟩ := e
  fin_cases c <;> fin_cases a <;> decide

theorem StarCubeFrame.frameCertificate : IntegerStraightDrawing.Certificate frame framePoint where
  injective := framePoint_injective
  nondegenerate := fun _ eq => Sum.inl_ne_inr (framePoint_injective eq)
  separated := frame_edges_separated
  avoids := frame_edges_avoid

def StarCubeFrame.frameDrawing : PlaneDrawing frame := IntegerStraightDrawing.drawing frameCertificate

private theorem framePoint_nonnegative : ∀ v, 0 ≤ (framePoint v).2 := by decide

private theorem cornerPoint_positive : ∀ j : Corner, 0 < (framePoint (.inr j)).2 := by decide

private theorem frameDrawing_positive (e : Arm) (t : I) (inside : Inside t) :
    0 < (frameDrawing.curve e t).2 := by
  change 0 < (1 - (t : ℝ)) * ((framePoint (frame.src e)).2 : ℝ) +
    (t : ℝ) * ((framePoint (.inr e.1)).2 : ℝ)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr inside.2.le)
    (by exact_mod_cast framePoint_nonnegative (frame.src e)))
    (mul_pos inside.1 (by exact_mod_cast cornerPoint_positive e.1))

/-- The numbered sorted version preserves the corner and arm indices. -/
def frameCode : GraphCode where
  leftVertices := 6
  rightVertices := 8
  edges := List.ofFn fun e : Fin (8 * 3) =>
    let p := (finProdFinEquiv : Arm ≃ Fin (8 * 3)).symm e
    ((armFace p.1 p.2).val, p.1.val)

/-- The numbering of the arms by the edges of the frame code. -/
def edgeNumber : Arm ≃ Fin frameCode.edges.length :=
  finProdFinEquiv.trans (finCongr (by unfold frameCode; rw [List.length_ofFn]))

/-- The edge of the frame code at an arm joins its face and corner. -/
theorem frameCode_get (p : Arm) : frameCode.edges.get (edgeNumber p) = ((armFace p.1 p.2).val, p.1.val) := by
  let ends (e : Fin (8 * 3)) : ℕ × ℕ :=
    let q := (finProdFinEquiv : Arm ≃ Fin (8 * 3)).symm e
    ((armFace q.1 q.2).val, q.1.val)
  let i : Fin (List.ofFn ends).length := edgeNumber p
  change (List.ofFn ends).get i = _
  rw [List.get_ofFn, show Fin.cast List.length_ofFn i = finProdFinEquiv p from Fin.ext rfl]
  exact congrArg (fun q : Arm => ((armFace q.1 q.2).val, q.1.val)) (Equiv.symm_apply_apply finProdFinEquiv p)

/-- The star cube frame code is valid. -/
theorem frameCode_valid : frameCode.Valid := by
  intro e
  obtain ⟨p, rfl⟩ := edgeNumber.surjective e
  rw [frameCode_get]
  exact ⟨(armFace p.1 p.2).isLt, p.1.isLt⟩

def StarCubeFrame.frameIncidence : IncidenceEquiv frame (toPlanarHomGraph (frameCode.toGraph frameCode_valid)) where
  vertex := Equiv.refl _
  edge := edgeNumber
  src_eq p := congrArg Sum.inl (Fin.ext (congrArg Prod.fst (frameCode_get p)))
  dst_eq p := congrArg Sum.inr (Fin.ext (congrArg Prod.snd (frameCode_get p)))

def StarCubeFrame.codeDrawing : PlaneDrawing (toPlanarHomGraph (frameCode.toGraph frameCode_valid)) :=
  frameDrawing.transport frameIncidence

/-- The radial frame viewed as a plane input of the sorted model. -/
def framePlane : PlaneInput :=
  ⟨frameCode, frameCode_valid, fromPlanarHomGraph_isPlane ⟨codeDrawing⟩⟩

/-- The zero faces of the first two coordinates, in boundary order. -/
def ports : Fin 2 ↪ Face ⊕ Corner :=
  ⟨fun i => .inl (![0, 2] i), by decide⟩

/-- The star cube frame has its ports in order on the boundary. -/
theorem framePlane_ordered : framePlane.HasOrderedBoundary ports := by
  refine ⟨codeDrawing, ?_, ?_, ?_, ?_⟩
  · intro v
    change 0 ≤ ((framePoint v).2 : ℝ)
    exact_mod_cast framePoint_nonnegative v
  · intro e t ht
    exact frameDrawing_positive (edgeNumber.symm e) t ht
  · intro i
    change ((framePoint (ports i)).2 : ℝ) = 0
    exact_mod_cast (show (framePoint (ports i)).2 = 0 by fin_cases i <;> rfl)
  · intro i j h
    have pair : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨rfl, rfl⟩ := pair
    change ((framePoint (ports 0)).1 : ℝ) < ((framePoint (ports 1)).1 : ℝ)
    exact_mod_cast (show (framePoint (ports 0)).1 < (framePoint (ports 1)).1 by decide)

end SymPlGH.TwoSorted.StarCube
