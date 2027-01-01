module

public import SymPlGH.Problem.Ordered.OrderedRootedAttachment

/-!
# An ordered drawing for every triangular face fan

Each cell holds one side square and, when there is a following port,
one triangle column. The two arms of a square are distinct. The
cells meet only at the root and where they use the same rim port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarHom PlanarHom.MultiGraph unitInterval

/-- Side columns and triangle columns in their original slot order. -/
abbrev ReverseFanColumn (k : ℕ) := Fin k ⊕ Fin (k-1)

namespace ReverseFanColumn

variable {k : ℕ}

/-- The fan cell of a column. -/
def cell : ReverseFanColumn k → Fin k
  | .inl i => i
  | .inr i => ⟨i.val,by have := i.isLt; omega⟩

/-- Whether a column is a triangle column. -/
def triangle : ReverseFanColumn k → Bool
  | .inl _ => false
  | .inr _ => true

/-- Two fan cells with the same triangle are equal. -/
theorem ext_cell_triangle {p q : ReverseFanColumn k} (atCell : p.cell = q.cell)
    (atTriangle : p.triangle = q.triangle) : p = q := by
  rcases p with a | a <;> rcases q with b | b
  · exact congrArg Sum.inl atCell
  · cases atTriangle
  · cases atTriangle
  · exact congrArg Sum.inr (Fin.ext (congrArg (fun i : Fin k => i.val) atCell))

/-- The `i`-th corner of a fan column on the face boundary. -/
def corner (p : ReverseFanColumn k) (i : Fin 3) : Fin (k+1) :=
  if i = 0 then 0 else
  match p with
  | .inl j => j.succ
  | .inr j => if i = 1 then (cell (.inr j)).succ
    else ⟨j.val+2,by have := j.isLt; omega⟩

end ReverseFanColumn

/-- The literal fan incidence with a repeated port on its side column.
Each of the three arms remains its own graph occurrence. -/
def reverseFaceFanGraph (k : ℕ) :
    MultiGraph (Fin (k+1) ⊕ ReverseFanColumn k) (ReverseFanColumn k × Fin 3) :=
  ⟨fun p => .inl (p.1.corner p.2), fun p => .inr p.1⟩

def fanCoordinates (triangle : Bool) (arm : Fin 3) (t : ℝ) : Plane :=
  if triangle then ![(1/2,t/2),(t/2,1-t/2),(1-t/2,1-t/2)] arm else
    ![(1/4,t/4),(t/4,1-3*t/4+t*(1-t)/8),(t/4,1-3*t/4-t*(1-t)/8)] arm

def fanCentre (triangle : Bool) : Plane := fanCoordinates triangle 0 1

theorem fanCoordinates_into (triangle : Bool) (arm : Fin 3) {t : ℝ}
    (live : 0 < t) (unfinished : t < 1) :
    let p := fanCoordinates triangle arm t
    0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  have margin : 0 ≤ t*(1-t) := mul_nonneg live.le (by linarith)
  have bound : t*(1-t) ≤ t := mul_le_of_le_one_right live.le (by linarith)
  cases triangle <;> fin_cases arm <;> dsimp [fanCoordinates] <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem fanCentre_into (triangle : Bool) :
    let p := fanCentre triangle
    0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  cases triangle <;> norm_num [fanCentre,fanCoordinates]

theorem fanCoordinates_finish (triangle : Bool) (arm : Fin 3) :
    fanCoordinates triangle arm 1 = fanCentre triangle := by
  cases triangle <;> fin_cases arm <;> norm_num [fanCoordinates,fanCentre]

theorem fanCoordinates_interiors
    (a b : Bool) (i j : Fin 3) {s t : ℝ}
    (sPos : 0 < s) (sTop : s < 1) (tPos : 0 < t) (tTop : t < 1)
    (same : fanCoordinates a i s = fanCoordinates b j t) :
    a = b ∧ i = j ∧ s = t := by
  have x := congrArg Prod.fst same
  have y := congrArg Prod.snd same
  have sMargin : 0 < s*(1-s) := mul_pos sPos (by linarith)
  have tMargin : 0 < t*(1-t) := mul_pos tPos (by linarith)
  have sBound : s*(1-s) ≤ s := mul_le_of_le_one_right sPos.le (by linarith)
  have tBound : t*(1-t) ≤ t := mul_le_of_le_one_right tPos.le (by linarith)
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> dsimp [fanCoordinates] at x y
  all_goals first
    | exact ⟨rfl,rfl,by linarith⟩
    | exfalso; linarith

theorem fanCoordinates_ne_centre (a b : Bool) (i : Fin 3) {t : ℝ}
    (live : 0 < t) (unfinished : t < 1) : fanCoordinates a i t ≠ fanCentre b := by
  intro same
  have x := congrArg Prod.fst same
  have y := congrArg Prod.snd same
  cases a <;> cases b <;> fin_cases i <;> dsimp [fanCoordinates,fanCentre] at x y <;> linarith

def fanPlane (z u : ℝ) : Plane := (z*u,z*u*(z-z*u))

private theorem fanPlane_above {z u : ℝ} (zPos : 0 < z) (uPos : 0 < u) (uTop : u < 1) :
    0 < (fanPlane z u).2 := by
  exact mul_pos (mul_pos zPos uPos) (sub_pos.mpr
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left uTop zPos))

theorem fanPlane_injective {z w u t : ℝ} (zPos : 0 < z) (uPos : 0 < u)
    (same : fanPlane z u = fanPlane w t) : z = w ∧ u = t := by
  have x : z*u = w*t := congrArg Prod.fst same
  have y : z*u*(z-z*u) = w*t*(w-w*t) := congrArg Prod.snd same
  rw [← x] at y
  have difference : z - z*u = w - z*u := mul_left_cancel₀ (mul_pos zPos uPos).ne' y
  have first : z = w := by linarith only [difference]
  exact ⟨first,mul_left_cancel₀ zPos.ne' (by rwa [← first] at x)⟩

variable {k : ℕ}

def cellBase (s : ReverseFanColumn k) : ℝ := (s.cell.val : ℝ)+1

theorem cellBase_pos (s : ReverseFanColumn k) : 0 < cellBase s := by unfold cellBase; positivity

theorem cell_from_overlap (s t : ReverseFanColumn k) {z w : ℝ}
    (zPos : 0 < z) (zTop : z < 1) (wPos : 0 < w) (wTop : w < 1)
    (same : cellBase s+z = cellBase t+w) : s.cell = t.cell := by
  apply Fin.ext
  by_contra different
  rcases lt_or_gt_of_ne different with earlier | later
  · have strict : (s.cell.val : ℝ)+1 ≤ t.cell.val := by exact_mod_cast earlier
    unfold cellBase at same
    linarith
  · have strict : (t.cell.val : ℝ)+1 ≤ s.cell.val := by exact_mod_cast later
    unfold cellBase at same
    linarith

def reverseFanPoint (a : Fin (k+1) ⊕ ReverseFanColumn k) : Plane :=
  match a with
  | .inl i => (i.val,0)
  | .inr s =>
    let centre := fanCentre s.triangle
    fanPlane (cellBase s+centre.1) centre.2

def reverseFanCurve (p : ReverseFanColumn k × Fin 3) : C(I,Plane) where
  toFun t :=
    let loc := fanCoordinates p.1.triangle p.2 t
    fanPlane (cellBase p.1+loc.1) loc.2
  continuous_toFun := by
    rcases p with ⟨s,leg⟩
    rcases s with s | s <;> fin_cases leg <;>
      dsimp [fanCoordinates,fanPlane,ReverseFanColumn.triangle] <;> fun_prop

theorem reverseFanCurve_upper (p : ReverseFanColumn k × Fin 3) {t : I} (live : Inside t) :
    0 < (reverseFanCurve p t).2 := by
  obtain ⟨zPos,_,uPos,uTop⟩ := fanCoordinates_into p.1.triangle p.2 live.1 live.2
  exact fanPlane_above (add_pos (cellBase_pos _) zPos) uPos uTop

theorem reverseFanPoint_upper (s : ReverseFanColumn k) :
    0 < (reverseFanPoint (.inr s)).2 := by
  obtain ⟨zPos,_,uPos,uTop⟩ := fanCentre_into s.triangle
  exact fanPlane_above (add_pos (cellBase_pos _) zPos) uPos uTop

def reverseFanDrawing (k : ℕ) : PlaneDrawing (reverseFaceFanGraph k) where
  point := reverseFanPoint
  curve := reverseFanCurve
  point_injective := by
    rintro (a | a) (b | b) same
    · have first : (a.val : ℝ) = b.val := congrArg Prod.fst same
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast first))
    · exact ((reverseFanPoint_upper b).ne' (congrArg Prod.snd same).symm).elim
    · exact ((reverseFanPoint_upper a).ne' (congrArg Prod.snd same)).elim
    · let x := fanCentre a.triangle
      let y := fanCentre b.triangle
      obtain ⟨xPos,xTop,uPos,_⟩ := fanCentre_into a.triangle
      obtain ⟨yPos,yTop,_,_⟩ := fanCentre_into b.triangle
      have ⟨base,u⟩ := fanPlane_injective (add_pos (cellBase_pos a) xPos) uPos same
      have cell := cell_from_overlap a b xPos xTop yPos yTop base
      have baseEq : cellBase a = cellBase b := by simp only [cellBase,cell]
      have z : x.1 = y.1 := add_left_cancel (baseEq ▸ base)
      have bit : a.triangle = b.triangle := (show Function.Injective (fun p : Bool => (fanCentre p).1) from by
        intro a b same
        cases a <;> cases b
        · rfl
        · have impossible : (1 : ℝ)/4 = 1/2 := same
          norm_num at impossible
        · have impossible : (1 : ℝ)/2 = 1/4 := same
          norm_num at impossible
        · rfl) z
      exact congrArg Sum.inr (ReverseFanColumn.ext_cell_triangle cell bit)
  curve_zero := by
    rintro ⟨s,leg⟩
    rcases s with s | s <;> fin_cases leg <;>
      norm_num [reverseFaceFanGraph,reverseFanPoint,reverseFanCurve,fanCoordinates,
        fanPlane,cellBase,ReverseFanColumn.triangle,ReverseFanColumn.corner,ReverseFanColumn.cell] ; ring
  curve_one := by
    rintro ⟨s,leg⟩
    change fanPlane (cellBase s+(fanCoordinates s.triangle leg 1).1)
      (fanCoordinates s.triangle leg 1).2 = _
    rw [fanCoordinates_finish]
    rfl
  interior_injective := by
    rintro ⟨a,i⟩ ⟨b,j⟩ s t hs ht same
    let x := fanCoordinates a.triangle i s
    let y := fanCoordinates b.triangle j t
    obtain ⟨xPos,xTop,uPos,_⟩ := fanCoordinates_into a.triangle i hs.1 hs.2
    obtain ⟨yPos,yTop,_,_⟩ := fanCoordinates_into b.triangle j ht.1 ht.2
    have ⟨base,u⟩ := fanPlane_injective (add_pos (cellBase_pos a) xPos) uPos same
    have cell := cell_from_overlap a b xPos xTop yPos yTop base
    have baseEq : cellBase a = cellBase b := by simp only [cellBase,cell]
    have z : x.1 = y.1 := add_left_cancel (baseEq ▸ base)
    have ⟨bit,arm,time⟩ := fanCoordinates_interiors a.triangle b.triangle i j hs.1 hs.2 ht.1 ht.2
      (Prod.ext z u)
    exact ⟨Prod.ext (ReverseFanColumn.ext_cell_triangle cell bit) arm,Subtype.ext time⟩
  interior_avoids := by
    rintro ⟨a,i⟩ t ht (v | b) same
    · exact (reverseFanCurve_upper (a,i) ht).ne' (congrArg Prod.snd same)
    · let x := fanCoordinates a.triangle i t
      let y := fanCentre b.triangle
      obtain ⟨xPos,xTop,uPos,_⟩ := fanCoordinates_into a.triangle i ht.1 ht.2
      obtain ⟨yPos,yTop,_,_⟩ := fanCentre_into b.triangle
      have ⟨base,u⟩ := fanPlane_injective (add_pos (cellBase_pos a) xPos) uPos same
      have cell := cell_from_overlap a b xPos xTop yPos yTop base
      have baseEq : cellBase a = cellBase b := by simp only [cellBase,cell]
      have z : x.1 = y.1 := add_left_cancel (baseEq ▸ base)
      exact fanCoordinates_ne_centre a.triangle b.triangle i ht.1 ht.2 (Prod.ext z u)

/-- An actual ordered disk model for any number of original visits. -/
def reverseFaceFanOrderedDrawing (k : ℕ) : OrderedBoundaryDrawing (reverseFaceFanGraph k) where
  drawing := reverseFanDrawing k
  boundaryAxis _ := rfl
  boundaryOrder _ _ less := Nat.cast_lt.mpr less
  privateVertices := reverseFanPoint_upper
  privateCurves := fun a _ ht => reverseFanCurve_upper a ht

end SymPlGH.ProjectingSpider
