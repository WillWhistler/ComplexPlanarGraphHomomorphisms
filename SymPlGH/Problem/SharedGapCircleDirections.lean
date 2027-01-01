module

public import PlanarHom.FiniteCirclePointOrder
public import PlanarHom.PlaneDrawingPolePlacement
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Place ordered tag sockets in a single circle gap

The socket directions lie in the real interval of a fixed pole
chart, with strictly intermediate heights. The later-printed bank
occupies the first part of the gap. Its numeric ports, and those of
the earlier bank, are read in reverse printing order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SharedGap

open PlanarHom PlanarHom.MultiGraph
open PlanarHom.CirclePoleChart PlanarHom.PlanarityCircleCrossing
open PlanarHom.RadialPottsAssemblyGeometry

variable {a b m n k : ℕ} (pole : Plane) (unit : rayLength pole = 1)
variable (lo hi : ℝ) (nonempty : lo < hi)

/-- The real positions of the sockets strictly between the two
original sides of the gap. -/
def socketHeight (i : Fin k) : ℝ :=
  lo + (hi-lo) * ((i.val+1 : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ)

include nonempty in
/-- Every socket height is above the lower bound. -/
theorem lo_lt_socketHeight (i : Fin k) : lo < socketHeight lo hi i := by
  unfold socketHeight
  have step : 0 < (hi-lo) * ((i.val+1 : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ) :=
    div_pos (mul_pos (sub_pos.mpr nonempty) (by positivity)) (by positivity)
  linarith

include nonempty in
/-- Every socket height is below the upper bound. -/
theorem socketHeight_lt_hi (i : Fin k) : socketHeight lo hi i < hi := by
  unfold socketHeight
  have index : ((i.val+1 : ℕ) : ℝ) < ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ i.isLt
  have prod : (hi-lo) * ((i.val+1 : ℕ) : ℝ) < (hi-lo) * ((k+1 : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_left index (sub_pos.mpr nonempty)
  have bound := (div_lt_iff₀ (show 0 < ((k+1 : ℕ) : ℝ) by positivity)).mpr prod
  linarith

include nonempty in
/-- Socket heights are strictly increasing. -/
theorem socketHeight_strictMono : StrictMono (socketHeight (k := k) lo hi) := by
  intro i j earlier
  have index : ((i.val+1 : ℕ) : ℝ) < ((j.val+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_lt_succ earlier
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left index (sub_pos.mpr nonempty)) (show 0 < ((k+1 : ℕ) : ℝ) by positivity)) _

/-- The literal circle points at the reserved heights in this chart. -/
def direction (i : Fin k) : Plane :=
  unrotate pole (diskMap (0,socketHeight lo hi i))

include unit in
/-- Every socket direction lies on the unit circle. -/
theorem direction_circle (i : Fin k) : rayLength (direction pole lo hi i) = 1 := by
  rw [direction,unrotate_rayLength unit,diskMap_boundary_rayLength]

/-- First place the later bank when reading the gap, then the
earlier bank. Logical indices retain the original printing numbers. -/
def bankSlot (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (n+m) :=
  (Equiv.sumComm _ _).trans ((Fin.revPerm.sumCongr Fin.revPerm).trans finSumFinEquiv)

variable (left : Fin a → Plane) (right : Fin b → Plane)

end SymPlGH.SharedGap
