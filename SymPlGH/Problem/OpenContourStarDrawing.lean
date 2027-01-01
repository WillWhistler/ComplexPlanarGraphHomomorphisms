module

public import SymPlGH.Problem.Marked.MarkedBinaryStrip

/-!
# Complete the ordered exterior with a distinguished star

Place a single apex below the port axis. Every retained port has
a straight spoke to the apex. A further spoke from the first port
bends to the left, providing a separate exterior occurrence to
use for a tree cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped unitInterval

variable {V E : Type} {n : ℕ} {G : MultiGraph V E}
local notation "Spoke" => Fin (n+1) ⊕ Unit

/-- The additional occurrence at the first port is separate
from its straight retained spoke. -/
def exteriorStar (G : MultiGraph V E) (ports : Fin (n+1) ↪ V) :
    MultiGraph (V ⊕ Unit) (E ⊕ Spoke) where
  src e := .inl (e.elim G.src (Sum.elim ports (fun _ => ports 0)))
  dst
    | .inl e => .inl (G.dst e)
    | .inr _ => .inr ()

def exteriorSpokeCurve (x : ℝ) (bend : Bool) : C(I, Plane) where
  toFun t := ((1-(t : ℝ))*x - if bend then (t : ℝ)*(1-(t : ℝ)) else 0, -(t : ℝ))
  continuous_toFun := by cases bend <;> simp <;> constructor <;> fun_prop

variable {ports : Fin (n+1) ↪ V}

def exteriorAxis (D : OrderedPortDrawing G ports) (a : Spoke) : ℝ :=
  (D.drawing.point (a.elim ports (fun _ => ports 0))).1

def exteriorCurve (D : OrderedPortDrawing G ports) (a : Spoke) : C(I, Plane) :=
  exteriorSpokeCurve (exteriorAxis D a) a.isRight

private theorem exteriorCurve_first_lt_left
    (D : OrderedPortDrawing G ports) (i : Fin (n+1)) (t : I) (active : Inside t) :
    (exteriorCurve D (.inr ()) t).1 < (exteriorCurve D (.inl i) t).1 := by
  change (1-(t:ℝ))*(D.drawing.point (ports 0)).1 - (t:ℝ)*(1-(t:ℝ)) <
    (1-(t:ℝ))*(D.drawing.point (ports i)).1 - 0
  rw [sub_zero]
  exact (sub_lt_self _ (mul_pos active.1 (sub_pos.mpr active.2))).trans_le
    (mul_le_mul_of_nonneg_left (D.order.monotone (Fin.zero_le i)) (sub_nonneg.mpr active.2.le))

theorem exteriorCurve_injective_at
    (D : OrderedPortDrawing G ports) (t : I) (ht : Inside t) :
    Function.Injective (fun a : Spoke => (exteriorCurve D a t).1) := by
  rintro (i | i) (j | j) same
  · apply Sum.inl.inj_iff.mpr
    change (1-(t:ℝ))*(D.drawing.point (ports i)).1 - 0 =
      (1-(t:ℝ))*(D.drawing.point (ports j)).1 - 0 at same
    simp only [sub_zero] at same
    exact D.order.injective (mul_left_cancel₀ (sub_pos.mpr ht.2).ne' same)
  · cases j
    exact ((exteriorCurve_first_lt_left D i t ht).ne' same).elim
  · cases i
    exact ((exteriorCurve_first_lt_left D j t ht).ne same).elim
  · cases i
    cases j
    rfl

/-- Keep every old plane curve and add the exterior spokes
below the common ordered axis. -/
def OrderedPortDrawing.exteriorStar (D : OrderedPortDrawing G ports) :
    PlaneDrawing (exteriorStar G ports) where
  point := Sum.elim D.drawing.point (fun _ => (0,-1))
  point_injective := by
    rintro (v | v) (w | w) same
    · exact congrArg Sum.inl (D.drawing.point_injective same)
    · have nonneg := D.nonnegative v
      have h := congrArg Prod.snd same
      change (D.drawing.point v).2 = -1 at h
      linarith
    · have nonneg := D.nonnegative w
      have h := congrArg Prod.snd same
      change (-1 : ℝ) = (D.drawing.point w).2 at h
      linarith
    · cases v
      cases w
      rfl
  curve := Sum.elim D.drawing.curve (exteriorCurve D)
  curve_zero := by
    rintro (e | a)
    · exact D.drawing.curve_zero e
    · have axis : (D.drawing.point (a.elim ports (fun _ => ports 0))).2 = 0 := by
        rcases a with i | i
        · exact D.axis i
        · exact D.axis 0
      apply Prod.ext
      · change (1-(0:ℝ))*exteriorAxis D a - (if a.isRight then (0:ℝ)*(1-0) else 0) = _
        simp [exteriorAxis, SymPlGH.exteriorStar]
      · change -(0:ℝ) = _
        rw [neg_zero]
        exact axis.symm
  curve_one := by
    rintro (e | a)
    · exact D.drawing.curve_one e
    · apply Prod.ext
      · change (1-(1:ℝ))*exteriorAxis D a - (if a.isRight then (1:ℝ)*(1-1) else 0) = 0
        simp
      · rfl
  interior_injective := by
    rintro (e | a) (f | b) s t hs ht same
    · obtain ⟨rfl,rfl⟩ := D.drawing.interior_injective e f s t hs ht same
      exact ⟨rfl,rfl⟩
    · have h := congrArg Prod.snd same
      change (D.drawing.curve e s).2 = -(t:ℝ) at h
      linarith [D.curves e s hs, ht.1]
    · have h := congrArg Prod.snd same
      change -(s:ℝ) = (D.drawing.curve f t).2 at h
      linarith [D.curves f t ht, hs.1]
    · have h := congrArg Prod.snd same
      change -(s:ℝ) = -(t:ℝ) at h
      have eq : s = t := Subtype.ext (neg_inj.mp h)
      subst t
      exact ⟨congrArg Sum.inr (exteriorCurve_injective_at D s hs (congrArg Prod.fst same)),rfl⟩
  interior_avoids := by
    rintro (e | a) t ht (v | v) same
    · exact D.drawing.interior_avoids e t ht v same
    · have h := congrArg Prod.snd same
      change (D.drawing.curve e t).2 = -1 at h
      linarith [D.curves e t ht]
    · have h := congrArg Prod.snd same
      change -(t:ℝ) = (D.drawing.point v).2 at h
      linarith [ht.1, D.nonnegative v]
    · have h := congrArg Prod.snd same
      change -(t:ℝ) = -1 at h
      linarith [ht.2]

end SymPlGH
