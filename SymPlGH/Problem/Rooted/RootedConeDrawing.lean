module

public import SymPlGH.Problem.AdjacentPairGraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Drawing a rooted graph in a narrow cone

A one-port drawing can be compressed into a bounded cone with the
root at its apex. Injectivity is needed on the drawing, where only
the root lies on the original boundary axis.
-/

@[expose] public section

noncomputable section

open unitInterval

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open Set

def squeezedCoordinate (x : ℝ) : ℝ := Real.arctan x / (Real.pi / 2)

private theorem squeezedCoordinate_injective : Function.Injective squeezedCoordinate := by
  intro x y same
  apply Real.arctan_injective
  exact (div_left_inj₀ (by positivity : Real.pi / 2 ≠ 0)).mp same

private theorem squeezedCoordinate_abs_lt_one (x : ℝ) : |squeezedCoordinate x| < 1 := by
  have positive : 0 < Real.pi / 2 := by positivity
  rw [squeezedCoordinate,abs_div,abs_of_pos positive,div_lt_iff₀ positive,one_mul]
  exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan x,Real.arctan_lt_pi_div_two x⟩

private theorem squeezedCoordinate_pos {x : ℝ} (positive : 0 < x) : 0 < squeezedCoordinate x :=
  div_pos (Real.arctan_pos.mpr positive) (by positivity)

@[simp] theorem squeezedCoordinate_zero : squeezedCoordinate 0 = 0 := by
  simp [squeezedCoordinate]

/-- The private part of the placement lies in the open cone around
the positive vertical ray and within the specified radius. -/
def InRootCone (slope radius : ℝ) (x : Plane) : Prop :=
  0 < x.2 ∧ |x.1| < slope * x.2 ∧ dist x 0 < radius

/-- A strict unary drawing admits a rooted placement of arbitrarily
small radius and slope, preserving all incidences and occurrences. -/
theorem OrderedBoundaryDrawing.exists_rootConeDrawing {W F : Type}
    {G : MultiGraph (Fin 1 ⊕ W) F} (D : OrderedBoundaryDrawing G)
    (slope radius : ℝ) (slopePos : 0 < slope) (radiusPos : 0 < radius) :
    ∃ d : PlaneDrawing G, d.point (.inl 0) = 0 ∧
      (∀ w, InRootCone slope radius (d.point (.inr w))) ∧
      ∀ e t, Inside t → InRootCone slope radius (d.curve e t) := by
  let width := min slope 1
  have widthPos : 0 < width := lt_min slopePos zero_lt_one
  let height (y : ℝ) := radius * squeezedCoordinate y
  have heightInj : Function.Injective height := fun x y eq =>
    squeezedCoordinate_injective (mul_left_cancel₀ radiusPos.ne' eq)
  have heightZero : height 0 = 0 := by simp [height]
  have heightPos (y : ℝ) (hy : 0 < y) : 0 < height y :=
    mul_pos radiusPos (squeezedCoordinate_pos hy)
  let move : C(Plane,Plane) :=
    ⟨fun p => (width * height p.2 * squeezedCoordinate p.1,height p.2),by
      dsimp [height,squeezedCoordinate]
      fun_prop⟩
  let root := D.drawing.point (.inl 0)
  let covered : Set Plane := {p | p = root ∨ 0 < p.2}
  have rootHeight : root.2 = 0 := D.boundaryAxis 0
  have injective : Set.InjOn move covered := by
    intro p hp q hq same
    have heights := congrArg Prod.snd same
    change height p.2 = height q.2 at heights
    have ysame := heightInj heights
    by_cases pzero : p.2 = 0
    · have qzero := ysame.symm.trans pzero
      have first : p = root := hp.resolve_right (by simp [pzero])
      have second : q = root := hq.resolve_right (by simp [qzero])
      exact first.trans second.symm
    · have flat := congrArg Prod.fst same
      change width * height p.2 * squeezedCoordinate p.1 =
        width * height q.2 * squeezedCoordinate q.1 at flat
      rw [← ysame] at flat
      have heightLive : height p.2 ≠ 0 := fun zero =>
        pzero (heightInj (zero.trans heightZero.symm))
      exact Prod.ext (squeezedCoordinate_injective
        (mul_left_cancel₀ (mul_ne_zero widthPos.ne' heightLive) flat)) ysame
  have pointMem (v : Fin 1 ⊕ W) : D.drawing.point v ∈ covered := by
    cases v with
    | inl i =>
      have same : i = 0 := Subsingleton.elim _ _
      subst i
      exact Or.inl rfl
    | inr w => exact Or.inr (D.privateVertices w)
  have edgeMem (e : F) (t : I) (ht : Inside t) : D.drawing.curve e t ∈ covered :=
    Or.inr (D.privateCurves e t ht)
  let d : PlaneDrawing G := {
    point := fun v => move (D.drawing.point v)
    point_injective := fun v w eq =>
      D.drawing.point_injective (injective (pointMem v) (pointMem w) eq)
    curve := fun e => move.comp (D.drawing.curve e)
    curve_zero := fun e => congrArg move (D.drawing.curve_zero e)
    curve_one := fun e => congrArg move (D.drawing.curve_one e)
    interior_injective := fun e e' s t hs ht eq =>
      D.drawing.interior_injective e e' s t hs ht (injective (edgeMem e s hs) (edgeMem e' t ht) eq)
    interior_avoids := fun e t ht v eq =>
      D.drawing.interior_avoids e t ht v (injective (edgeMem e t ht) (pointMem v) eq) }
  have inCone (p : Plane) (pos : 0 < p.2) : InRootCone slope radius (move p) := by
    change InRootCone slope radius (width * height p.2 * squeezedCoordinate p.1,height p.2)
    have up := heightPos p.2 pos
    have bound : height p.2 < radius := by
      have := lt_of_le_of_lt (le_abs_self (squeezedCoordinate p.2)) (squeezedCoordinate_abs_lt_one p.2)
      simpa only [height,mul_one] using mul_lt_mul_of_pos_left this radiusPos
    have widthBound : |width * height p.2 * squeezedCoordinate p.1| < width * height p.2 := by
      rw [abs_mul,abs_of_pos (mul_pos widthPos up)]
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left (squeezedCoordinate_abs_lt_one p.1) (mul_pos widthPos up)
    have widthSlope : width * height p.2 ≤ slope * height p.2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) up.le
    have widthRadius : width * height p.2 ≤ height p.2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right slope 1) up.le
    refine ⟨up,widthBound.trans_le widthSlope,?_⟩
    rw [Prod.dist_eq]
    simp only [Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,abs_of_pos up]
    exact max_lt (widthBound.trans_le widthRadius |>.trans bound) bound
  refine ⟨d,?_,fun w => inCone _ (D.privateVertices w),
    fun e t ht => inCone _ (D.privateCurves e t ht)⟩
  change (width * height root.2 * squeezedCoordinate root.1,height root.2) = 0
  rw [rootHeight,heightZero,mul_zero,zero_mul]
  rfl

end SymPlGH
