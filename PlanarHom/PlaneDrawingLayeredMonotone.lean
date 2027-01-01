module

public import PlanarHom.PlaneDrawingBoundaryGluing

/-!
# Straight drawings of monotone layered graphs

Place every vertex on its integer depth line and join adjacent layers by
straight segments. A common strict order of edge destinations, compatible
with the weak order of their sources, makes open segments disjoint. Translating
all depth lines puts a chosen final layer on the boundary `x = 0`.
-/

@[expose] public section

noncomputable section
open unitInterval

namespace PlanarHom.MultiGraph.PlaneDrawing

variable {V E : Type*} (G : MultiGraph V E)

def layeredCurve (depth : V → ℕ) (height : V → ℝ)
    (boundary : ℕ) (e : E) : C(I, Plane) where
  toFun t := ((depth (G.src e) : ℝ) - (boundary : ℝ) + (t : ℝ),
    height (G.src e) +
      (height (G.dst e) - height (G.src e)) * (t : ℝ))
  continuous_toFun := by fun_prop

/-- A literal plane drawing when every edge advances exactly one layer and
the source/destination orders agree within each layer. A shared source is
allowed; distinct edges must then have strictly ordered destinations. -/
def layeredMonotoneDrawing (depth : V → ℕ) (height : V → ℝ)
    (boundary : ℕ)
    (hstep : ∀ e, depth (G.dst e) = depth (G.src e) + 1)
    (hpoint : ∀ u v, depth u = depth v → height u = height v → u = v)
    (horder : ∀ e f, e ≠ f → depth (G.src e) = depth (G.src f) →
      (height (G.src e) ≤ height (G.src f) ∧
        height (G.dst e) < height (G.dst f)) ∨
      (height (G.src f) ≤ height (G.src e) ∧
        height (G.dst f) < height (G.dst e))) : PlaneDrawing G where
  point v := ((depth v : ℝ) - (boundary : ℝ), height v)
  point_injective := by
    intro u v h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    have hd : depth u = depth v := by
      exact_mod_cast (show (depth u : ℝ) = (depth v : ℝ) by linarith)
    exact hpoint u v hd hy
  curve := layeredCurve G depth height boundary
  curve_zero := by
    intro e
    simp [layeredCurve]
  curve_one := by
    intro e
    simp [layeredCurve, hstep e]
    ring
  interior_injective := by
    intro e f s t hs ht h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    dsimp [layeredCurve] at hx hy
    have hdepth : depth (G.src e) = depth (G.src f) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi : (depth (G.src e) : ℝ) + 1 ≤ depth (G.src f) := by
          exact_mod_cast (Nat.succ_le_iff.mpr hlt)
        linarith [hs.2, ht.1]
      · have hi : (depth (G.src f) : ℝ) + 1 ≤ depth (G.src e) := by
          exact_mod_cast (Nat.succ_le_iff.mpr hgt)
        linarith [hs.1, ht.2]
    have hst : s = t := by
      apply Subtype.ext
      have hcast : (depth (G.src e) : ℝ) = depth (G.src f) :=
        congrArg Nat.cast hdepth
      linarith
    subst t
    by_cases hef : e = f
    · exact ⟨hef, rfl⟩
    rcases horder e f hef hdepth with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · have hnonneg : 0 ≤ (1 - (s : ℝ)) *
          (height (G.src f) - height (G.src e)) :=
        mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hsrc)
      have hpos : 0 < (s : ℝ) *
          (height (G.dst f) - height (G.dst e)) :=
        mul_pos hs.1 (sub_pos.mpr hdst)
      exfalso
      nlinarith
    · have hnonneg : 0 ≤ (1 - (s : ℝ)) *
          (height (G.src e) - height (G.src f)) :=
        mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hsrc)
      have hpos : 0 < (s : ℝ) *
          (height (G.dst e) - height (G.dst f)) :=
        mul_pos hs.1 (sub_pos.mpr hdst)
      exfalso
      nlinarith
  interior_avoids := by
    intro e t ht v h
    have hx := congrArg Prod.fst h
    dsimp [layeredCurve] at hx
    by_cases hv : depth v < depth (G.src e) + 1
    · have hle : depth v ≤ depth (G.src e) := by omega
      have hle' : (depth v : ℝ) ≤ depth (G.src e) := by exact_mod_cast hle
      linarith [ht.1]
    · have hge : depth (G.src e) + 1 ≤ depth v := by omega
      have hge' : (depth (G.src e) : ℝ) + 1 ≤ depth v := by
        exact_mod_cast hge
      linarith [ht.2]

@[simp] theorem layeredMonotoneDrawing_point
    (depth : V → ℕ) (height : V → ℝ) (boundary : ℕ)
    (hstep : ∀ e, depth (G.dst e) = depth (G.src e) + 1)
    (hpoint : ∀ u v, depth u = depth v → height u = height v → u = v)
    (horder : ∀ e f, e ≠ f → depth (G.src e) = depth (G.src f) →
      (height (G.src e) ≤ height (G.src f) ∧
        height (G.dst e) < height (G.dst f)) ∨
      (height (G.src f) ≤ height (G.src e) ∧
        height (G.dst f) < height (G.dst e))) (v : V) :
    (layeredMonotoneDrawing G depth height boundary hstep hpoint horder).point v =
      ((depth v : ℝ) - (boundary : ℝ), height v) := rfl

/-- All open edge interiors lie strictly left of the named boundary layer. -/
theorem layeredMonotoneDrawing_left
    (depth : V → ℕ) (height : V → ℝ) (boundary : ℕ)
    (hstep : ∀ e, depth (G.dst e) = depth (G.src e) + 1)
    (hpoint : ∀ u v, depth u = depth v → height u = height v → u = v)
    (horder : ∀ e f, e ≠ f → depth (G.src e) = depth (G.src f) →
      (height (G.src e) ≤ height (G.src f) ∧
        height (G.dst e) < height (G.dst f)) ∨
      (height (G.src f) ≤ height (G.src e) ∧
        height (G.dst f) < height (G.dst e)))
    (hbound : ∀ e, depth (G.dst e) ≤ boundary)
    (e : E) (t : I) (ht : Inside t) :
    ((layeredMonotoneDrawing G depth height boundary hstep hpoint horder).curve e t).1 < 0 := by
  change (depth (G.src e) : ℝ) - (boundary : ℝ) + (t : ℝ) < 0
  have hd : depth (G.src e) + 1 ≤ boundary := by
    simpa only [hstep e] using hbound e
  have hd' : (depth (G.src e) : ℝ) + 1 ≤ boundary := by
    exact_mod_cast hd
  linarith [ht.2]

end PlanarHom.MultiGraph.PlaneDrawing
