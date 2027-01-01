module

public import SymPlGH.Problem.Projecting.ProjectingSpiderLocalStrip

/-!
# Projecting-spider strips at ordered port heights

Each triangle is stretched affinely in its own height interval. Adjacent
triangles still share their private vertex, and strict ordering keeps their
open interiors in disjoint intervals. This lets the local chain use the
actual port heights chosen by a host drawing.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement unitInterval

noncomputable section

variable (k : ℕ) (height : Fin k → ℝ) (hheight : StrictMono height)

/-- The lower port height of the `i`-th strip triangle. -/
def flexibleLower (i : Fin (k - 1)) : ℝ :=
  height ⟨i.val, by omega⟩

/-- The upper port height of the `i`-th strip triangle. -/
def flexibleUpper (i : Fin (k - 1)) : ℝ :=
  height ⟨i.val + 1, by omega⟩

/-- The lower height of each triangle is below its upper height. -/
theorem flexibleLower_lt_upper (hheight : StrictMono height) (i : Fin (k - 1)) :
    flexibleLower k height i < flexibleUpper k height i :=
  hheight (show (⟨i.val, by omega⟩ : Fin k) < ⟨i.val + 1, by omega⟩ by
    change i.val < i.val + 1
    omega)

/-- The position of a strip vertex: ports on the vertical axis at their heights, inner vertices one
    unit to the left. -/
def flexibleStripPoint : LocalStripVertex k → Plane
  | .inl p => (0, height p)
  | .inr y => (-1, height ⟨y.val, by omega⟩)

/-- Affine rescaling of one triangle's height interval. -/
def flexibleTriangleMap (i : Fin (k - 1)) (p : Plane) : Plane :=
  (p.1, flexibleLower k height i +
    (flexibleUpper k height i - flexibleLower k height i) *
      (p.2 - i.val))

/-- Each flexible triangle map is injective. -/
theorem flexibleTriangleMap_injective (hheight : StrictMono height)
    (i : Fin (k - 1)) :
    Function.Injective (flexibleTriangleMap k height i) := by
  intro p q hpq
  have hx := congrArg Prod.fst hpq
  have hy := congrArg Prod.snd hpq
  apply Prod.ext
  · exact hx
  · dsimp [flexibleTriangleMap] at hy
    have hpos := flexibleLower_lt_upper k height hheight i
    nlinarith

/-- Each flexible triangle map is continuous. -/
theorem flexibleTriangleMap_continuous (i : Fin (k - 1)) :
    Continuous (flexibleTriangleMap k height i) := by
  unfold flexibleTriangleMap
  fun_prop

/-- Each physical triangle edge is the corresponding old edge rescaled
inside its own ordered height interval. -/
def flexibleStripCurve (e : LocalStripEdge k) : C(I, Plane) :=
  ⟨fun t => flexibleTriangleMap k height e.1 (localStripCurve k e t),
    (flexibleTriangleMap_continuous k height e.1).comp
      (localStripCurve k e).continuous⟩

/-- The flexible strip curve has the horizontal coordinate of the local strip curve. -/
theorem flexibleStripCurve_x (e : LocalStripEdge k) (t : I) :
    (flexibleStripCurve k height e t).1 = (localStripCurve k e t).1 := rfl

/-- The height of a strip curve is affinely rescaled from the local strip. -/
theorem flexibleStripCurve_y (e : LocalStripEdge k) (t : I) :
    (flexibleStripCurve k height e t).2 =
      flexibleLower k height e.1 +
        (flexibleUpper k height e.1 - flexibleLower k height e.1) *
          ((localStripCurve k e t).2 - e.1.val) := rfl

/-- The triangle map sends local corners to strip corners. -/
theorem flexibleTriangleMap_corner (i : Fin (k - 1)) (side : Fin 3) :
    flexibleTriangleMap k height i
      (localStripPoint k (localStripCorner k i side)) =
    flexibleStripPoint k height (localStripCorner k i side) := by
  fin_cases side
  · simp [localStripCorner, flexibleTriangleMap, flexibleStripPoint,
      localStripPoint, flexibleLower, flexibleUpper]
  · simp [localStripCorner, flexibleTriangleMap, flexibleStripPoint,
      localStripPoint, flexibleLower, flexibleUpper]
  · simp [localStripCorner, localStripNext, flexibleTriangleMap,
      flexibleStripPoint, localStripPoint, flexibleLower, flexibleUpper]
    split_ifs <;> simp

/-- Each strip curve starts at its source. -/
theorem flexibleStripCurve_zero (e : LocalStripEdge k) :
    flexibleStripCurve k height e 0 =
      flexibleStripPoint k height ((localStripGraph k).src e) := by
  rw [show flexibleStripCurve k height e 0 =
      flexibleTriangleMap k height e.1 (localStripCurve k e 0) from rfl,
    localStripCurve_zero]
  exact flexibleTriangleMap_corner k height e.1 e.2

/-- Each strip curve ends at its target. -/
theorem flexibleStripCurve_one (e : LocalStripEdge k) :
    flexibleStripCurve k height e 1 =
      flexibleStripPoint k height ((localStripGraph k).dst e) := by
  rw [show flexibleStripCurve k height e 1 =
      flexibleTriangleMap k height e.1 (localStripCurve k e 1) from rfl,
    localStripCurve_one]
  exact flexibleTriangleMap_corner k height e.1 (e.2 + 1)

/-- Strip points are injective. -/
theorem flexibleStripPoint_injective (hheight : StrictMono height) :
    Function.Injective (flexibleStripPoint k height) := by
  intro v w h
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      apply congrArg Sum.inl
      exact hheight.injective (congrArg Prod.snd h)
    | inr w =>
      have hx := congrArg Prod.fst h
      norm_num [flexibleStripPoint] at hx
  | inr v =>
    cases w with
    | inl w =>
      have hx := congrArg Prod.fst h
      norm_num [flexibleStripPoint] at hx
    | inr w =>
      apply congrArg Sum.inr
      apply Fin.ext
      have hy := hheight.injective (congrArg Prod.snd h)
      have hv : (⟨v.val, by omega⟩ : Fin k).val =
          (⟨w.val, by omega⟩ : Fin k).val := congrArg Fin.val hy
      exact hv

/-- Interior strip curve heights lie in the triangle's height band. -/
theorem flexibleStripCurve_height_bounds (hheight : StrictMono height)
    (e : LocalStripEdge k) (t : I) (ht : Inside t) :
    flexibleLower k height e.1 ≤ (flexibleStripCurve k height e t).2 ∧
      (flexibleStripCurve k height e t).2 < flexibleUpper k height e.1 := by
  have h := localStripCurve_height_bounds k e t ht
  have hd := flexibleLower_lt_upper k height hheight e.1
  rw [flexibleStripCurve_y]
  constructor <;> nlinarith

/-- Earlier triangles lie below later ones. -/
theorem flexibleUpper_le_lower_of_lt (hheight : StrictMono height)
    (i j : Fin (k - 1)) (hij : i < j) :
    flexibleUpper k height i ≤ flexibleLower k height j := by
  apply hheight.monotone
  change i.val + 1 ≤ j.val
  omega

/-- Curves meeting at interior points belong to the same triangle. -/
theorem flexibleStripCurve_same_triangle_of_interior_eq
    (hheight : StrictMono height)
    (e f : LocalStripEdge k) (s t : I)
    (hs : Inside s) (ht : Inside t)
    (heq : flexibleStripCurve k height e s =
      flexibleStripCurve k height f t) :
    e.1 = f.1 := by
  have he := flexibleStripCurve_height_bounds k height hheight e s hs
  have hf := flexibleStripCurve_height_bounds k height hheight f t ht
  have hy := congrArg Prod.snd heq
  by_cases hef : e.1 < f.1
  · have hsep := flexibleUpper_le_lower_of_lt k height hheight e.1 f.1 hef
    linarith
  by_cases hfe : f.1 < e.1
  · have hsep := flexibleUpper_le_lower_of_lt k height hheight f.1 e.1 hfe
    linarith
  exact le_antisymm (le_of_not_gt hfe) (le_of_not_gt hef)

/-- Strip curves are injective on interiors. -/
theorem flexibleStripCurve_interior_injective (hheight : StrictMono height)
    (e f : LocalStripEdge k) (s t : I)
    (hs : Inside s) (ht : Inside t)
    (heq : flexibleStripCurve k height e s =
      flexibleStripCurve k height f t) :
    e = f ∧ s = t := by
  have htri := flexibleStripCurve_same_triangle_of_interior_eq
    k height hheight e f s t hs ht heq
  rcases e with ⟨i, a⟩
  rcases f with ⟨j, b⟩
  dsimp only at htri
  subst j
  have hraw : localStripCurve k (i, a) s = localStripCurve k (i, b) t :=
    flexibleTriangleMap_injective k height hheight i heq
  exact localStripCurve_interior_injective k (i, a) (i, b) s t hs ht hraw

/-- The triangle map sends the private vertex to its strip point. -/
theorem flexibleTriangleMap_private (i : Fin (k - 1)) :
    flexibleTriangleMap k height i (localStripPoint k (.inr i)) =
      flexibleStripPoint k height (.inr i) := by
  simp [flexibleTriangleMap, flexibleStripPoint, localStripPoint, flexibleLower]

/-- Interior strip curve points avoid the strip points. -/
theorem flexibleStripCurve_interior_avoids (hheight : StrictMono height)
    (e : LocalStripEdge k) (t : I) (ht : Inside t)
    (v : LocalStripVertex k) :
    flexibleStripCurve k height e t ≠ flexibleStripPoint k height v := by
  intro heq
  cases v with
  | inl p =>
    have hx := congrArg Prod.fst heq
    have hleft := localStripCurve_left k e t ht
    change (localStripCurve k e t).1 = 0 at hx
    linarith
  | inr y =>
    have hb := flexibleStripCurve_height_bounds k height hheight e t ht
    have hy := congrArg Prod.snd heq
    change (flexibleStripCurve k height e t).2 =
      height ⟨y.val, by omega⟩ at hy
    by_cases hless : y < e.1
    · have hs : height ⟨y.val, by omega⟩ < flexibleLower k height e.1 :=
        hheight (show (⟨y.val, by omega⟩ : Fin k) <
          ⟨e.1.val, by omega⟩ by
          change y.val < e.1.val
          exact hless)
      linarith
    by_cases hmore : e.1 < y
    · have hs := flexibleUpper_le_lower_of_lt k height hheight e.1 y hmore
      change flexibleUpper k height e.1 ≤ height ⟨y.val, by omega⟩ at hs
      linarith
    have hindex : y = e.1 := le_antisymm (le_of_not_gt hmore) (le_of_not_gt hless)
    subst y
    have hraw : localStripCurve k e t = localStripPoint k (.inr e.1) := by
      apply flexibleTriangleMap_injective k height hheight e.1
      exact heq.trans (flexibleTriangleMap_private k height e.1).symm
    exact localStripCurve_interior_avoids k e t ht (.inr e.1) hraw

/-- An ordinary plane drawing of a local chain at any strictly ordered
finite list of port heights. -/
def flexibleStripDrawing (hheight : StrictMono height) :
    PlaneDrawing (localStripGraph k) where
  point := flexibleStripPoint k height
  point_injective := flexibleStripPoint_injective k height hheight
  curve := flexibleStripCurve k height
  curve_zero := flexibleStripCurve_zero k height
  curve_one := flexibleStripCurve_one k height
  interior_injective := flexibleStripCurve_interior_injective k height hheight
  interior_avoids := flexibleStripCurve_interior_avoids k height hheight

/-- The interior of a flexible strip curve lies in the open left half plane. -/
theorem flexibleStripCurve_left (e : LocalStripEdge k) (t : I)
    (ht : Inside t) :
    (flexibleStripCurve k height e t).1 < 0 := by
  rw [flexibleStripCurve_x]
  exact localStripCurve_left k e t ht

end
end SymPlGH.ProjectingSpider
