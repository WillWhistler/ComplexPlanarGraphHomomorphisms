module

public import SymPlGH.Problem.Projecting.ProjectingSpiderChainGraph
public import Mathlib.Tactic

/-!
# A local geometric strip for the projecting spider chain

For `k ≥ 2`, the `k - 1` triangles of one right-vertex chain use ports
`0, …, k - 1` on the line `x = 0`. Triangle `i` lies between heights `i`
and `i + 1`; its private vertex is at `(-1, i)`. Its three physical edge
occurrences have explicit straight or parabolic curves. The final
port-to-port side bends into the strip, so every edge interior is on the
same side of the port line.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement unitInterval

noncomputable section

variable (k : ℕ)

/-- The vertices of the local strip: `k` ports and `k - 1` inner vertices. -/
abbrev LocalStripVertex := Fin k ⊕ Fin (k - 1)
/-- The edges of the local strip: three per triangle. -/
abbrev LocalStripEdge := Fin (k - 1) × Fin 3

/-- The third corner is the next private vertex, except in the last triangle,
where it is the last port. -/
def localStripNext (t : Fin (k - 1)) : LocalStripVertex k :=
  if h : t.val + 1 < k - 1 then .inr ⟨t.val + 1, h⟩
  else .inl ⟨t.val + 1, by omega⟩

/-- The three corners of the `t`-th strip triangle. -/
def localStripCorner (t : Fin (k - 1)) : Fin 3 → LocalStripVertex k :=
  ![.inr t, .inl ⟨t.val, by omega⟩, localStripNext k t]

/-- The uncontracted one-right-vertex chain, with distinct boundary ports. -/
def localStripGraph :
    MultiGraph (LocalStripVertex k) (LocalStripEdge k) :=
  triangleGraph (localStripCorner k)

/-- Boundary ports lie on `x = 0`; private chain vertices lie on `x = -1`. -/
def localStripPoint : LocalStripVertex k → Plane
  | .inl p => (0, p.val)
  | .inr y => (-1, y.val)

/-- Horizontal side from the private vertex to its current port. -/
def horizontalSide (i : ℕ) : C(I, Plane) where
  toFun s := (-1 + (s : ℝ), i)
  continuous_toFun := by fun_prop

/-- Diagonal side from the current port to the next private vertex. -/
def risingSide (i : ℕ) : C(I, Plane) where
  toFun s := (-(s : ℝ), (i : ℝ) + s)
  continuous_toFun := by fun_prop

/-- Last triangle's port-to-port side, bowed strictly to `x < 0`. -/
def bowedSide (i : ℕ) : C(I, Plane) where
  toFun s := (-(s : ℝ) * (1 - s), (i : ℝ) + s)
  continuous_toFun := by fun_prop

/-- Return side down the private line. -/
def verticalSide (i : ℕ) : C(I, Plane) where
  toFun s := (-1, (i : ℝ) + 1 - s)
  continuous_toFun := by fun_prop

/-- Last triangle's return diagonal from its final port. -/
def fallingSide (i : ℕ) : C(I, Plane) where
  toFun s := (-(s : ℝ), (i : ℝ) + 1 - s)
  continuous_toFun := by fun_prop

/-- The exact oriented curve of each side of each local triangle. -/
def localStripCurve (e : LocalStripEdge k) : C(I, Plane) :=
  if e.2 = 0 then horizontalSide e.1.val
  else if e.2 = 1 then
    if e.1.val + 1 < k - 1 then risingSide e.1.val
    else bowedSide e.1.val
  else if e.1.val + 1 < k - 1 then verticalSide e.1.val
    else fallingSide e.1.val

/-- Local strip points are injective. -/
theorem localStripPoint_injective : Function.Injective (localStripPoint k) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      apply congrArg Sum.inl
      apply Fin.ext
      have hy := congrArg Prod.snd h
      simp only [localStripPoint] at hy
      exact_mod_cast hy
    | inr b =>
      have hx := congrArg Prod.fst h
      norm_num [localStripPoint] at hx
  | inr a =>
    cases b with
    | inl b =>
      have hx := congrArg Prod.fst h
      norm_num [localStripPoint] at hx
    | inr b =>
      apply congrArg Sum.inr
      apply Fin.ext
      have hy := congrArg Prod.snd h
      simp only [localStripPoint] at hy
      exact_mod_cast hy

/-- A local strip curve starts at the point of its source vertex. -/
theorem localStripCurve_zero (e : LocalStripEdge k) :
    localStripCurve k e 0 =
      localStripPoint k ((localStripGraph k).src e) := by
  rcases e with ⟨t, side⟩
  fin_cases side <;>
    simp [localStripCurve, localStripGraph, triangleGraph,
      localStripCorner, localStripNext, localStripPoint,
      horizontalSide, risingSide, bowedSide, verticalSide,
      fallingSide] <;> split_ifs <;> simp

/-- A local strip curve ends at the point of its target vertex. -/
theorem localStripCurve_one (e : LocalStripEdge k) :
    localStripCurve k e 1 =
      localStripPoint k ((localStripGraph k).dst e) := by
  rcases e with ⟨t, side⟩
  fin_cases side <;>
    simp [localStripCurve, localStripGraph, triangleGraph,
      localStripCorner, localStripNext, localStripPoint,
      horizontalSide, risingSide, bowedSide, verticalSide,
      fallingSide] <;> split_ifs <;> simp

/-- The height coordinate depends only on the side number. -/
theorem localStripCurve_height (e : LocalStripEdge k) (s : I) :
    (localStripCurve k e s).2 =
      if e.2 = 0 then (e.1.val : ℝ)
      else if e.2 = 1 then (e.1.val : ℝ) + s
      else (e.1.val : ℝ) + 1 - s := by
  rcases e with ⟨t, side⟩
  fin_cases side <;>
    simp [localStripCurve, horizontalSide, risingSide, bowedSide,
      verticalSide, fallingSide] <;> split_ifs <;> rfl

/-- Horizontal displacement records the straight and bowed sides. -/
theorem localStripCurve_x (e : LocalStripEdge k) (s : I) :
    (localStripCurve k e s).1 =
      if e.2 = 0 then -1 + (s : ℝ)
      else if e.2 = 1 then
        if e.1.val + 1 < k - 1 then -(s : ℝ)
        else -(s : ℝ) * (1 - s)
      else if e.1.val + 1 < k - 1 then -1
        else -(s : ℝ) := by
  rcases e with ⟨t, side⟩
  fin_cases side <;>
    simp [localStripCurve, horizontalSide, risingSide, bowedSide,
      verticalSide, fallingSide] <;> split_ifs <;> rfl

/-- Every open side interior belongs to its own half-open height strip. -/
theorem localStripCurve_height_bounds (e : LocalStripEdge k)
    (s : I) (hs : Inside s) :
    (e.1.val : ℝ) ≤ (localStripCurve k e s).2 ∧
      (localStripCurve k e s).2 < (e.1.val : ℝ) + 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  rw [localStripCurve_height]
  split_ifs <;> constructor <;> linarith

/-- The two nonhorizontal sides have heights strictly above their lower
strip boundary. -/
theorem localStripCurve_height_gt_of_ne_zero
    (e : LocalStripEdge k) (hside : e.2 ≠ 0)
    (s : I) (hs : Inside s) :
    (e.1.val : ℝ) < (localStripCurve k e s).2 := by
  obtain ⟨hs0, hs1⟩ := hs
  rw [localStripCurve_height, ite_eq_right hside]
  split_ifs <;> linarith

/-- Every open side interior is strictly left of the port boundary. -/
theorem localStripCurve_left (e : LocalStripEdge k)
    (s : I) (hs : Inside s) :
    (localStripCurve k e s).1 < 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases e with ⟨t, side⟩
  fin_cases side
  · simp [localStripCurve, horizontalSide]
    exact_mod_cast hs1
  · simp [localStripCurve, risingSide, bowedSide]
    split_ifs
    · dsimp
      linarith
    · dsimp
      exact neg_lt_zero.mpr
        (mul_pos hs0 (sub_pos.mpr hs1))
  · simp [localStripCurve, verticalSide, fallingSide]
    split_ifs <;> dsimp <;> linarith

/-- Open interiors of distinct triangles occupy disjoint height strips. -/
theorem localStripCurve_same_triangle_of_interior_eq
    (e f : LocalStripEdge k) (s t : I)
    (hs : Inside s) (ht : Inside t)
    (heq : localStripCurve k e s = localStripCurve k f t) :
    e.1 = f.1 := by
  have hse := localStripCurve_height_bounds k e s hs
  have htf := localStripCurve_height_bounds k f t ht
  have hy := congrArg Prod.snd heq
  by_cases hef : e.1.val < f.1.val
  · have hle : (e.1.val : ℝ) + 1 ≤ f.1.val := by
      exact_mod_cast (show e.1.val + 1 ≤ f.1.val by omega)
    linarith
  by_cases hfe : f.1.val < e.1.val
  · have hle : (f.1.val : ℝ) + 1 ≤ e.1.val := by
      exact_mod_cast (show f.1.val + 1 ≤ e.1.val by omega)
    linarith
  exact Fin.ext (by omega)

/-- The rising or bowed side never meets the return side in their open
interiors, including at the last triangle. -/
private theorem localStripCurve_one_two_disjoint
    (i : Fin (k - 1)) (s t : I)
    (hs : Inside s) (ht : Inside t) :
    localStripCurve k (i, 1) s ≠ localStripCurve k (i, 2) t := by
  intro h
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  rw [localStripCurve_height, localStripCurve_height] at hy
  rw [localStripCurve_x, localStripCurve_x] at hx
  by_cases hnext : i.val + 1 < k - 1
  · simp [hnext] at hx hy
    have hcast : (s : ℝ) = 1 := by
      simpa using congrArg (fun u : I => (u : ℝ)) hx
    linarith
  · simp [hnext] at hx hy
    have hsq : 0 < (1 - (s : ℝ)) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr hs1)
    nlinarith

private theorem localStripCurve_horizontal_height
    (i : Fin (k - 1)) (s : I) :
    (localStripCurve k (i, 0) s).2 = (i.val : ℝ) := by
  rw [localStripCurve_height]
  simp

/-- Distinct sides of one local triangle have disjoint open interiors. -/
theorem localStripCurve_same_side_of_interior_eq
    (i : Fin (k - 1)) (a b : Fin 3) (s t : I)
    (hs : Inside s) (ht : Inside t)
    (h : localStripCurve k (i, a) s =
      localStripCurve k (i, b) t) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · have hy : (localStripCurve k (i, 0) s).2 =
        (localStripCurve k (i, 1) t).2 := by
      simpa using congrArg Prod.snd h
    have hgt := localStripCurve_height_gt_of_ne_zero k (i, 1)
      (by simp) t ht
    rw [localStripCurve_horizontal_height] at hy
    linarith
  · have hy : (localStripCurve k (i, 0) s).2 =
        (localStripCurve k (i, 2) t).2 := by
      simpa using congrArg Prod.snd h
    have hgt := localStripCurve_height_gt_of_ne_zero k (i, 2)
      (by simp) t ht
    rw [localStripCurve_horizontal_height] at hy
    linarith
  · have hy : (localStripCurve k (i, 1) s).2 =
        (localStripCurve k (i, 0) t).2 := by
      simpa using congrArg Prod.snd h
    have hgt := localStripCurve_height_gt_of_ne_zero k (i, 1)
      (by simp) s hs
    rw [localStripCurve_horizontal_height] at hy
    linarith
  · rfl
  · exact (localStripCurve_one_two_disjoint k i s t hs ht h).elim
  · have hy : (localStripCurve k (i, 2) s).2 =
        (localStripCurve k (i, 0) t).2 := by
      simpa using congrArg Prod.snd h
    have hgt := localStripCurve_height_gt_of_ne_zero k (i, 2)
      (by simp) s hs
    rw [localStripCurve_horizontal_height] at hy
    linarith
  · exact (localStripCurve_one_two_disjoint k i t s ht hs h.symm).elim
  · rfl

/-- Each individual side is parametrized injectively, including the bowed
last side. -/
theorem localStripCurve_side_injective
    (i : Fin (k - 1)) (a : Fin 3) :
    Function.Injective (localStripCurve k (i, a)) := by
  intro s t h
  fin_cases a
  · have hx := congrArg Prod.fst h
    rw [localStripCurve_x, localStripCurve_x] at hx
    have hs : (s : ℝ) = (t : ℝ) := by simpa using hx
    exact Subtype.ext hs
  · have hy := congrArg Prod.snd h
    rw [localStripCurve_height, localStripCurve_height] at hy
    have hs : (s : ℝ) = (t : ℝ) := by simpa using hy
    exact Subtype.ext hs
  · have hy := congrArg Prod.snd h
    rw [localStripCurve_height, localStripCurve_height] at hy
    have hs : (s : ℝ) = (t : ℝ) := by simpa using hy
    exact Subtype.ext hs

/-- Interior points of local strip curves determine the edge and the time. -/
theorem localStripCurve_interior_injective
    (e f : LocalStripEdge k) (s t : I)
    (hs : Inside s) (ht : Inside t)
    (h : localStripCurve k e s = localStripCurve k f t) :
    e = f ∧ s = t := by
  obtain ⟨i, a⟩ := e
  obtain ⟨j, b⟩ := f
  have hij := localStripCurve_same_triangle_of_interior_eq
    k (i, a) (j, b) s t hs ht h
  dsimp only at hij
  subst j
  have hab := localStripCurve_same_side_of_interior_eq
    k i a b s t hs ht h
  subst b
  exact ⟨rfl, localStripCurve_side_injective k i a h⟩

/-- Open chain-edge interiors never pass through a boundary port or a
private chain vertex. -/
theorem localStripCurve_interior_avoids
    (e : LocalStripEdge k) (s : I) (hs : Inside s)
    (v : LocalStripVertex k) :
    localStripCurve k e s ≠ localStripPoint k v := by
  intro h
  cases v with
  | inl p =>
    have hx := congrArg Prod.fst h
    have hleft := localStripCurve_left k e s hs
    simp only [localStripPoint] at hx
    linarith
  | inr y =>
    have hy := congrArg Prod.snd h
    simp only [localStripPoint] at hy
    have hb := localStripCurve_height_bounds k e s hs
    have hle : e.1.val ≤ y.val := by
      exact_mod_cast (show (e.1.val : ℝ) ≤ y.val by linarith)
    have hlt : y.val < e.1.val + 1 := by
      exact_mod_cast (show (y.val : ℝ) < e.1.val + 1 by linarith)
    have hval : y.val = e.1.val := by omega
    by_cases hside : e.2 = 0
    · have hx := congrArg Prod.fst h
      simp only [localStripPoint] at hx
      rw [localStripCurve_x, ite_eq_left hside] at hx
      have hs0 := hs.1
      linarith
    · have hgt := localStripCurve_height_gt_of_ne_zero k e hside s hs
      have hvalR : (y.val : ℝ) = e.1.val :=
        congrArg (fun n : ℕ => (n : ℝ)) hval
      linarith

/-- A literal plane drawing of every local chain. The port order is the
numeric order on the vertical boundary; arities zero and one have no edges. -/
def localStripDrawing : PlaneDrawing (localStripGraph k) where
  point := localStripPoint k
  point_injective := localStripPoint_injective k
  curve := localStripCurve k
  curve_zero := localStripCurve_zero k
  curve_one := localStripCurve_one k
  interior_injective := localStripCurve_interior_injective k
  interior_avoids := localStripCurve_interior_avoids k

/-- Strip ports are drawn on the vertical axis. -/
@[simp] theorem localStripDrawing_port (p : Fin k) :
    (localStripDrawing k).point (.inl p) = (0, (p.val : ℝ)) := rfl

/-- Private strip vertices are drawn on the line `x = -1`. -/
@[simp] theorem localStripDrawing_private (y : Fin (k - 1)) :
    (localStripDrawing k).point (.inr y) = (-1, (y.val : ℝ)) := rfl

end
end SymPlGH.ProjectingSpider
