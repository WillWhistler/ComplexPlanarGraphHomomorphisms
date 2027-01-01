module

public import PlanarHom.PlaneDrawingCircleCutToHalfPlane

/-!
# The four-port annulus layer

The mask sites lie on the four radial lines and the sector sites
lie inside the four quadrants. Each sector has two inner and two
outer incidences. The two radial incidences have opposite signs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry unitInterval

/-- The vertices of the annulus layer. -/
inductive Vertex
  | inner (port : Fin 4)
  | outer (port : Fin 4)
  | radial (port : Fin 4)
  | sector (port : Fin 4)
  deriving DecidableEq, Fintype

/-- The edges of the annulus layer. -/
inductive Edge
  | radial (port : Fin 4) (outside : Bool)
  | sector (port : Fin 4) (corner : Fin 4)
  deriving DecidableEq, Fintype

/-- The annulus layer graph. -/
def graph : MultiGraph Vertex Edge where
  src
    | .radial i false => .inner i
    | .radial i true => .outer i
    | .sector i k => ![.inner i,.inner (i+1),.outer i,.outer (i+1)] k
  dst
    | .radial i _ => .radial i
    | .sector i _ => .sector i

/-- Orientation of the interaction, including the reversed inner
copy of each sector. -/
def conjugated : Edge → Bool
  | .radial i outside => if Even i.val then !outside else outside
  | .sector _ k => ![true,false,false,true] k

def MaskedMaskedAnnulusLayer.turn (i : Fin 4) (p : Plane) : Plane :=
  ![p,(-p.2,p.1),(-p.1,-p.2),(p.2,-p.1)] i
open MaskedMaskedAnnulusLayer

private theorem turn_injective (i : Fin 4) : Function.Injective (turn i) := by
  fin_cases i <;>
    intro a b equal <;>
    simpa [turn,Prod.ext_iff,and_comm] using equal

private theorem turn_sq (i : Fin 4) (p : Plane) :
    (turn i p).1^2 + (turn i p).2^2 = p.1^2 + p.2^2 := by
  fin_cases i <;> simp [turn,add_comm]

private theorem turn_succ_axis (i : Fin 4) (x : ℝ) :
    turn (i+1) (x,0) = turn i (0,x) := by
  fin_cases i <;> norm_num [turn]

/-- The direction of port `i`. -/
def direction (i : Fin 4) : Plane := turn i (1,0)

/-- The cut pole `(3/5, -4/5)` on the unit circle. -/
def cutPole : Plane := (3/5,-4/5)

/-- The cut pole lies on the unit circle. -/
theorem cutPole_circle : rayLength cutPole = 1 := by
  apply (pow_left_inj₀ (rayLength_nonneg cutPole) zero_le_one (by decide : (2 : ℕ) ≠ 0)).mp
  rw [rayLength_sq]
  norm_num [cutPole]

/-- Each of the four terminal directions lies on the unit circle. -/
theorem direction_circle (i : Fin 4) : rayLength (direction i) = 1 := by
  apply (pow_left_inj₀ (rayLength_nonneg (direction i)) zero_le_one (by decide : (2 : ℕ) ≠ 0)).mp
  rw [rayLength_sq,direction,turn_sq]
  norm_num

/-- No terminal direction equals the cut pole. -/
theorem direction_ne_cutPole (i : Fin 4) : direction i ≠ cutPole := by
  fin_cases i <;> norm_num [direction,turn,cutPole]

/-- Measured from the cut pole, the heights of the four terminal directions are strictly increasing
    in the terminal index. -/
theorem direction_height_order : StrictMono (fun i => height cutPole (direction i)) := by
  intro i j strict
  fin_cases i <;> fin_cases j <;> norm_num at strict
  all_goals norm_num [direction,turn,cutPole,height,rotate,halfPlaneMap,inverseDen]

/-- Normalize the outer boundary to the unit circle. The inner
boundary is the same four directions at one third of its radius. -/
def point : Vertex → Plane
  | .inner i => turn i (1/3,0)
  | .outer i => direction i
  | .radial i => turn i (2/3,0)
  | .sector i => turn i (2/3,2/3)

/-- Squared distance to the centre of the common disk. -/
theorem point_sq (v : Vertex) :
    (point v).1^2 + (point v).2^2 =
      match v with
      | .inner _ => 1/9
      | .outer _ => 1
      | .radial _ => 4/9
      | .sector _ => 8/9 := by
  cases v <;> norm_num [point,direction,turn_sq]

/-- The same four cyclic positions are used on the two rims. -/
theorem inner_point_eq (i : Fin 4) :
    point (.inner i) = (1/3 : ℝ) • direction i := by
  fin_cases i <;> norm_num [point,direction,turn,Prod.ext_iff,smul_eq_mul]

private theorem sector_tip (i k : Fin 4) :
    point (graph.src (.sector i k)) =
      turn i (![(1/3,0),(0,1/3),(1,0),(0,1)] k) := by
  fin_cases k <;> simp [graph,point,direction,turn_succ_axis]

private theorem radial_tip (i : Fin 4) (outside : Bool) :
    point (graph.src (.radial i outside)) = turn i (if outside then 1 else 1/3,0) := by
  cases outside <;> simp [graph,point,direction]

def MaskedMaskedAnnulusLayer.interpolate (a b : Plane) (t : ℝ) : Plane :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

private theorem interpolate_turn (i : Fin 4) (a b : Plane) (t : ℝ) :
    interpolate (turn i a) (turn i b) t = turn i (interpolate a b t) := by
  fin_cases i <;> ext <;> simp [turn,interpolate] <;> ring

/-- The curve of an edge. -/
def curve (e : Edge) : C(I,Plane) where
  toFun t := interpolate (point (graph.src e)) (point (graph.dst e)) t.val
  continuous_toFun := by unfold interpolate; fun_prop

private def cornerPoint (k : Fin 4) : Plane := ![(1/3,0),(0,1/3),(1,0),(0,1)] k

private def sectorPath (k : Fin 4) (t : ℝ) : Plane :=
  interpolate (cornerPoint k) (2/3,2/3) t

private def radialRadius (outside : Bool) (t : ℝ) : ℝ :=
  (1-t)*(if outside then 1 else 1/3)+t*(2/3)

private theorem sector_curve (i k : Fin 4) (t : I) :
    curve (.sector i k) t = turn i (sectorPath k t.val) := by
  change interpolate (point (graph.src (.sector i k))) (turn i (2/3,2/3)) t.val = _
  rw [sector_tip,interpolate_turn]
  rfl

private theorem radial_curve (i : Fin 4) (outside : Bool) (t : I) :
    curve (.radial i outside) t = turn i (radialRadius outside t.val,0) := by
  change interpolate (point (graph.src (.radial i outside))) (turn i (2/3,0)) t.val = _
  rw [radial_tip,interpolate_turn]
  simp [interpolate,radialRadius]

private theorem sectorPath_positive (k : Fin 4) {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    0 < (sectorPath k t).1 ∧ 0 < (sectorPath k t).2 := by
  fin_cases k <;> simp [sectorPath,cornerPoint,interpolate] <;> constructor <;> linarith

private theorem radialRadius_bounds (outside : Bool) {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    (if outside then 2/3 else 1/3) < radialRadius outside t ∧
      radialRadius outside t < (if outside then 1 else 2/3) := by
  cases outside <;> simp [radialRadius] <;> constructor <;> linarith

private theorem axis_injective {i j : Fin 4} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (equal : turn i (a,0) = turn j (b,0)) : i = j := by
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | have h := congrArg Prod.fst equal
      have k := congrArg Prod.snd equal
      norm_num [turn] at h k
      linarith

private theorem sector_injective {i j : Fin 4} {p q : Plane}
    (hp : 0 < p.1 ∧ 0 < p.2) (hq : 0 < q.1 ∧ 0 < q.2)
    (equal : turn i p = turn j q) : i = j := by
  obtain ⟨hx,hy⟩ := hp
  obtain ⟨kx,ky⟩ := hq
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | have h := congrArg Prod.fst equal
      have k := congrArg Prod.snd equal
      norm_num [turn] at h k
      linarith

private theorem sector_ne_axis {i j : Fin 4} {p : Plane} (hp : 0 < p.1 ∧ 0 < p.2) (x : ℝ) :
    turn i p ≠ turn j (x,0) := by
  obtain ⟨hx,hy⟩ := hp
  intro equal
  fin_cases i <;> fin_cases j
  all_goals
    have h := congrArg Prod.fst equal
    have k := congrArg Prod.snd equal
    norm_num [turn] at h k
    linarith

private theorem sectorPath_injective {k l : Fin 4} {s t : ℝ}
    (hs : s < 1) (ht : t < 1)
    (equal : sectorPath k s = sectorPath l t) : k = l ∧ s = t := by
  have x := congrArg Prod.fst equal
  have y := congrArg Prod.snd equal
  fin_cases k <;> fin_cases l <;> norm_num [sectorPath,cornerPoint,interpolate] at x y ⊢
  all_goals linarith [hs,ht]

private theorem radialRadius_injective {b c : Bool} {s t : ℝ}
    (hs : s < 1) (ht : t < 1)
    (equal : radialRadius b s = radialRadius c t) : b = c ∧ s = t := by
  cases b <;> cases c <;> norm_num [radialRadius] at equal ⊢
  all_goals linarith [hs,ht]

private theorem radialRadius_in_range (outside : Bool) {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    1/3 < radialRadius outside t ∧ radialRadius outside t < 1 := by
  have bound := radialRadius_bounds outside ht h1
  cases outside <;> norm_num at bound ⊢ <;> constructor <;> linarith [bound.1,bound.2]

/-- At interior times, every edge curve of the annulus layer lies strictly between the circles of
    squared radius 1/9 and 1. -/
theorem curve_in_annulus (e : Edge) (t : I) (inside : Inside t) :
    (1/9 : ℝ) < (curve e t).1^2+(curve e t).2^2 ∧
      (curve e t).1^2+(curve e t).2^2 < 1 := by
  have between : 0 ≤ (t : ℝ)*(1-(t : ℝ)) := mul_nonneg inside.1.le (sub_nonneg.mpr inside.2.le)
  cases e with
  | radial i b =>
    rw [radial_curve,turn_sq]
    obtain ⟨inner,outer⟩ := radialRadius_in_range b inside.1 inside.2
    change 1/9 < radialRadius b t.val ^ 2 + 0^2 ∧ radialRadius b t.val ^ 2 + 0^2 < 1
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
    constructor
    · have bound := pow_lt_pow_left₀ inner (by norm_num : 0 ≤ (1/3 : ℝ)) (by decide : (2 : ℕ) ≠ 0)
      norm_num at bound
      exact bound
    · simpa only [one_pow] using
        pow_lt_pow_left₀ outer (by linarith : 0 ≤ radialRadius b t.val) (by decide : (2 : ℕ) ≠ 0)
  | sector i k =>
    rw [sector_curve,turn_sq]
    fin_cases k <;> norm_num [sectorPath,cornerPoint,interpolate] <;>
      constructor <;> nlinarith [inside.1,inside.2]

theorem MaskedMaskedAnnulusLayer.point_injective : Function.Injective point := by
  intro a b eq
  have sq := congrArg (fun p : Plane => p.1^2+p.2^2) eq
  rw [point_sq,point_sq] at sq
  cases a <;> cases b <;> norm_num at sq
  all_goals first
    | congr 1
      exact axis_injective (by norm_num) (by norm_num) eq
    | congr 1
      exact sector_injective ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ eq

theorem curve_interiors (e f : Edge) (s t : I) (hs : Inside s) (ht : Inside t)
    (eq : curve e s = curve f t) : e = f ∧ s = t := by
  cases e with
  | radial i b =>
    rw [radial_curve] at eq
    have positive : 0 < radialRadius b s.val :=
      (by norm_num : (0 : ℝ) < 1/3).trans (radialRadius_in_range b hs.1 hs.2).1
    cases f with
    | radial j c =>
      rw [radial_curve] at eq
      have positive' : 0 < radialRadius c t.val :=
        (by norm_num : (0 : ℝ) < 1/3).trans (radialRadius_in_range c ht.1 ht.2).1
      have ports := axis_injective positive positive' eq
      subst j
      have value := congrArg Prod.fst (turn_injective i eq)
      obtain ⟨same,param⟩ := radialRadius_injective hs.2 ht.2 value
      exact ⟨congrArg (Edge.radial i) same,Subtype.ext param⟩
    | sector j c =>
      rw [sector_curve] at eq
      exact False.elim (sector_ne_axis (sectorPath_positive c ht.1 ht.2) _ eq.symm)
  | sector i b =>
    rw [sector_curve] at eq
    have positive := sectorPath_positive b hs.1 hs.2
    cases f with
    | radial j c =>
      rw [radial_curve] at eq
      exact False.elim (sector_ne_axis positive _ eq)
    | sector j c =>
      rw [sector_curve] at eq
      have ports := sector_injective positive (sectorPath_positive c ht.1 ht.2) eq
      subst j
      obtain ⟨same,param⟩ := sectorPath_injective hs.2 ht.2 (turn_injective i eq)
      exact ⟨congrArg (Edge.sector i) same,Subtype.ext param⟩

private theorem sectorPath_ne_center (k : Fin 4) {t : ℝ} (ht : t < 1) :
    sectorPath k t ≠ (2/3,2/3) := by
  intro eq
  have x := congrArg Prod.fst eq
  fin_cases k <;> norm_num [sectorPath,cornerPoint,interpolate] at x <;> linarith

theorem curve_avoids (e : Edge) (t : I) (ht : Inside t) (v : Vertex) :
    curve e t ≠ point v := by
  intro eq
  have sq := congrArg (fun p : Plane => p.1^2+p.2^2) eq
  rw [point_sq] at sq
  have inside := curve_in_annulus e t ht
  cases v with
  | inner _ => linarith [inside.1]
  | outer _ => linarith [inside.2]
  | radial j =>
    cases e with
    | radial i b =>
      have bound := radialRadius_bounds b ht.1 ht.2
      rw [radial_curve,turn_sq] at sq
      cases b <;> norm_num at sq bound <;> nlinarith
    | sector i k =>
      rw [sector_curve] at eq
      exact sector_ne_axis (sectorPath_positive k ht.1 ht.2) _ eq
  | sector j =>
    cases e with
    | radial i b =>
      rw [radial_curve] at eq
      exact sector_ne_axis (by norm_num : 0 < (2/3 : ℝ) ∧ 0 < (2/3 : ℝ)) _ eq.symm
    | sector i k =>
      rw [sector_curve] at eq
      have same := sector_injective (sectorPath_positive k ht.1 ht.2)
        (by norm_num : 0 < (2/3 : ℝ) ∧ 0 < (2/3 : ℝ)) eq
      subst j
      exact sectorPath_ne_center k ht.2 (turn_injective i eq)

/-- One fixed planar layer, with every open arc strictly between its
inner and outer circles. -/
def drawing : PlaneDrawing graph where
  point := point
  point_injective := point_injective
  curve := curve
  curve_zero e := by simp [curve,interpolate]
  curve_one e := by simp [curve,interpolate]
  interior_injective := curve_interiors
  interior_avoids := curve_avoids

end SymPlGH.TwoSorted.MaskedAnnulusLayer
