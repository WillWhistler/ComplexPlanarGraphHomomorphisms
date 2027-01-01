module

public import SymPlGH.Problem.Local.LocalPeriodRawType
public import PlanarHom.IntegerStraightDrawing
public import PlanarHom.PlanarTransport

/-!
# The plane frame of the second star readout

The two wheels share their controls and one intermediate row.
Their outer row ports are on the boundary, and each wheel has
four star centres joined to its hub and two incident rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SecondStarReadout

open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom PlanarHom.MultiGraph unitInterval

/-- The seven row vertices of the frame. -/
abbrev Row := Fin 7
/-- The eight star centres of the frame. -/
abbrev Centre := Fin 8
/-- The three arm slots of a centre. -/
abbrev Slot := Fin 3
/-- The arms of the frame: a centre and a slot. -/
abbrev Arm := Centre × Slot

/-- Rows 0 and 1 are the ports, 2 and 3 the controls, 4 the
intermediate row, and 5 and 6 the two wheel hubs. -/
def armRow (c : Centre) (a : Slot) : Row :=
  (![![3, 5, 0], ![2, 5, 0], ![2, 5, 4], ![3, 5, 4],
     ![3, 6, 4], ![2, 6, 4], ![2, 6, 1], ![3, 6, 1]] : Centre → Slot → Row) c a

/-- One frame edge connects each star arm to its left row. -/
def frame : MultiGraph (Row ⊕ Centre) Arm where
  src e := .inl (armRow e.1 e.2)
  dst e := .inr e.1

def SecondStarReadoutFrame.framePoint : Row ⊕ Centre → IntegerStraightDrawing.Point
  | .inl i => ![(0, 0), (24, 0), (12, 6), (12, 24), (12, 15), (6, 9), (18, 9)] i
  | .inr i => ![(6, 11), (6, 5), (10, 10), (10, 16), (14, 16), (14, 10), (18, 5), (18, 11)] i
open SecondStarReadoutFrame

private theorem framePoint_injective : Function.Injective framePoint := by
  change ∀ x y, framePoint x = framePoint y → x = y
  decide

private theorem frame_edges_separated (e f : Arm) (different : e ≠ f) : IntegerStraightDrawing.Separated
    (framePoint (frame.src e)) (framePoint (frame.dst e))
    (framePoint (frame.src f)) (framePoint (frame.dst f)) := by
  revert different f
  obtain ⟨c, a⟩ := e
  fin_cases c <;> fin_cases a <;> decide

private theorem frame_edges_avoid (e : Arm) (v : Row ⊕ Centre) : IntegerStraightDrawing.Avoids
    (framePoint (frame.src e)) (framePoint (frame.dst e)) (framePoint v) := by
  revert v
  obtain ⟨c, a⟩ := e
  fin_cases c <;> fin_cases a <;> decide

theorem SecondStarReadoutFrame.frameCertificate : IntegerStraightDrawing.Certificate frame framePoint where
  injective := framePoint_injective
  nondegenerate := fun _ eq => Sum.inl_ne_inr (framePoint_injective eq)
  separated := frame_edges_separated
  avoids := frame_edges_avoid

def SecondStarReadoutFrame.frameDrawing : PlaneDrawing frame := IntegerStraightDrawing.drawing frameCertificate

private theorem framePoint_nonnegative : ∀ v, 0 ≤ (framePoint v).2 := by decide

private theorem centrePoint_positive : ∀ c : Centre, 0 < (framePoint (.inr c)).2 := by decide

private theorem frameDrawing_positive (e : Arm) (t : I) (inside : Inside t) :
    0 < (frameDrawing.curve e t).2 := by
  change 0 < (1 - (t : ℝ)) * ((framePoint (frame.src e)).2 : ℝ) +
    (t : ℝ) * ((framePoint (.inr e.1)).2 : ℝ)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr inside.2.le)
    (by exact_mod_cast framePoint_nonnegative (frame.src e)))
    (mul_pos inside.1 (by exact_mod_cast centrePoint_positive e.1))

/-- The numbered graph preserves every star centre and arm index. -/
def frameCode : GraphCode where
  leftVertices := 7
  rightVertices := 8
  edges := List.ofFn fun e : Fin (8 * 3) =>
    let p := (finProdFinEquiv : Arm ≃ Fin (8 * 3)).symm e
    ((armRow p.1 p.2).val, p.1.val)

/-- The numbering of the arms by the edges of the frame code. -/
def edgeNumber : Arm ≃ Fin frameCode.edges.length :=
  finProdFinEquiv.trans (finCongr (by unfold frameCode; rw [List.length_ofFn]))

/-- The edge of the frame code at an arm joins its row and centre. -/
theorem frameCode_get (p : Arm) : frameCode.edges.get (edgeNumber p) = ((armRow p.1 p.2).val, p.1.val) := by
  let ends (e : Fin (8 * 3)) : ℕ × ℕ :=
    let q := (finProdFinEquiv : Arm ≃ Fin (8 * 3)).symm e
    ((armRow q.1 q.2).val, q.1.val)
  let i : Fin (List.ofFn ends).length := edgeNumber p
  change (List.ofFn ends).get i = _
  rw [List.get_ofFn, show Fin.cast List.length_ofFn i = finProdFinEquiv p from Fin.ext rfl]
  exact congrArg (fun q : Arm => ((armRow q.1 q.2).val, q.1.val)) (Equiv.symm_apply_apply finProdFinEquiv p)

/-- The second-star frame code is valid. -/
theorem frameCode_valid : frameCode.Valid := by
  intro e
  obtain ⟨a, rfl⟩ := edgeNumber.surjective e
  rw [frameCode_get]
  exact ⟨(armRow a.1 a.2).isLt, a.1.isLt⟩

def SecondStarReadoutFrame.frameIncidence : IncidenceEquiv frame (toPlanarHomGraph (frameCode.toGraph frameCode_valid)) where
  vertex := Equiv.refl _
  edge := edgeNumber
  src_eq p := congrArg Sum.inl (Fin.ext (congrArg Prod.fst (frameCode_get p)))
  dst_eq p := congrArg Sum.inr (Fin.ext (congrArg Prod.snd (frameCode_get p)))

def SecondStarReadoutFrame.codeDrawing : PlaneDrawing (toPlanarHomGraph (frameCode.toGraph frameCode_valid)) :=
  frameDrawing.transport frameIncidence

/-- The fixed ordered plane graph before parallel replication. -/
def framePlane : PlaneInput :=
  ⟨frameCode, frameCode_valid, fromPlanarHomGraph_isPlane ⟨codeDrawing⟩⟩

/-- The two ports of the frame, rows 0 and 1. -/
def ports : Fin 2 ↪ Row ⊕ Centre :=
  ⟨fun i => .inl (![0, 1] i), by decide⟩

/-- The second-star frame has its ports in order on the boundary. -/
theorem framePlane_ordered : framePlane.HasOrderedBoundary ports := by
  refine ⟨codeDrawing, ?_, ?_, ?_, ?_⟩
  · intro v
    change 0 ≤ ((framePoint v).2 : ℝ)
    exact_mod_cast framePoint_nonnegative v
  · intro e t inside
    exact frameDrawing_positive (edgeNumber.symm e) t inside
  · intro i
    change ((framePoint (ports i)).2 : ℝ) = 0
    exact_mod_cast (show (framePoint (ports i)).2 = 0 by fin_cases i <;> rfl)
  · intro i j h
    have pair : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨rfl, rfl⟩ := pair
    change ((framePoint (ports 0)).1 : ℝ) < ((framePoint (ports 1)).1 : ℝ)
    exact_mod_cast (show (framePoint (ports 0)).1 < (framePoint (ports 1)).1 by decide)

end SymPlGH.TwoSorted.SecondStarReadout
