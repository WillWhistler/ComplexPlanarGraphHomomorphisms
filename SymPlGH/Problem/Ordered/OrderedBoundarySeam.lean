module

public import SymPlGH.Problem.Ordered.OrderedBoundaryJoin
public import SymPlGH.Problem.Ordered.OrderedBoundaryAlignment

/-!
# Joining two ordered graphs along a boundary interval

The two graph pieces can differ, but their shared ordered lists have
the same length. The right piece is reflected at the seam. All other
boundary positions stay distinct, in left order then reversed right
order, and every old edge occurrence is retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {a b c : ℕ} {V W E F : Type}

abbrev Joined_orderedBoundarySeam (a b c : ℕ) (V W : Type) := Fin (a+c) ⊕ (Fin b ⊕ (V ⊕ W))

/-- Embed the left piece, keeping its original retained port order. -/
def seamLeft : Fin a ⊕ (Fin b ⊕ V) → Joined_orderedBoundarySeam a b c V W
  | .inl i => .inl (Fin.castAdd c i)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr v) => .inr (.inr (.inl v))

/-- Embed the right piece with reflected retained port order. -/
def seamRight : Fin c ⊕ (Fin b ⊕ W) → Joined_orderedBoundarySeam a b c V W
  | .inl i => .inl (Fin.natAdd a i.rev)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr w) => .inr (.inr (.inr w))

/-- The consecutive shared terminals become one private interval. -/
def boundarySeamGraph (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E)
    (H : MultiGraph (Fin c ⊕ (Fin b ⊕ W)) F) :
    MultiGraph (Joined_orderedBoundarySeam a b c V W) (E ⊕ F) where
  src := Sum.elim (seamLeft ∘ G.src) (seamRight ∘ H.src)
  dst := Sum.elim (seamLeft ∘ G.dst) (seamRight ∘ H.dst)

theorem seamVertex_cases (u : Joined_orderedBoundarySeam a b c V W) :
    (∃ x, seamLeft x = u) ∨ (∃ y, seamRight y = u) := by
  rcases u with i | (j | (v | w))
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact Or.inl ⟨.inl k,rfl⟩
    · exact Or.inr ⟨.inl k.rev,by simp [seamRight]⟩
  · exact Or.inl ⟨.inr (.inl j),rfl⟩
  · exact Or.inl ⟨.inr (.inr v),rfl⟩
  · exact Or.inr ⟨.inr (.inr w),rfl⟩

def seamDistance (k : ℝ) (p : Plane) : ℝ := max (k-p.1) 0 + p.2

private theorem quadrant_left_x (k : ℝ) (p : Plane) :
    (quadrant k false p).1 = -seamDistance k p := rfl

private theorem quadrant_right_x (k : ℝ) (p : Plane) :
    (quadrant k true p).1 = seamDistance k p := rfl

theorem quadrant_shared_at {k : ℝ} {p : Plane}
    (axis : p.2 = 0) (after : k < p.1) (mirror : Bool) :
    quadrant k mirror p = (0,p.1-k) := by
  change ((if mirror then seamDistance k p else -seamDistance k p),
    max (p.1-k) 0 + p.2) = _
  cases mirror <;>
    simp [seamDistance,axis,max_eq_right (sub_nonpos.mpr after.le),
      max_eq_left (sub_nonneg.mpr after.le)]

theorem seamDistance_of_height_pos {k : ℝ} {p : Plane} (positive : 0 < p.2) :
    0 < seamDistance k p := add_pos_of_nonneg_of_pos (le_max_right _ _) positive

namespace SplitBoundaryDrawing

variable {G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E}
variable {H : MultiGraph (Fin c ⊕ (Fin b ⊕ W)) F}

theorem distance_nonnegative (D : SplitBoundaryDrawing G) (u : Fin a ⊕ (Fin b ⊕ V)) :
    0 ≤ seamDistance D.cut (D.drawing.point u) := by
  rcases u with i | (j | v)
  · have r := congrArg Prod.fst (quadrant_kept (D.keptAxis i) (D.keptBefore i) true)
    change seamDistance D.cut (D.drawing.point (.inl i)) = _ at r
    rw [r]
    exact sub_nonneg.mpr (D.keptBefore i).le
  · have r := congrArg Prod.fst (quadrant_shared_at (D.sharedAxis j) (D.sharedAfter j) true)
    change seamDistance D.cut (D.drawing.point (.inr (.inl j))) = 0 at r
    rw [r]
  · exact (seamDistance_of_height_pos (D.privateVertices v)).le

private theorem shared_of_distance_zero (D : SplitBoundaryDrawing G)
    {u : Fin a ⊕ (Fin b ⊕ V)} (zero : seamDistance D.cut (D.drawing.point u) = 0) :
    ∃ j, u = .inr (.inl j) := by
  rcases u with i | (j | v)
  · have r := congrArg Prod.fst (quadrant_kept (D.keptAxis i) (D.keptBefore i) true)
    change seamDistance D.cut (D.drawing.point (.inl i)) = _ at r
    rw [r] at zero
    exact ((sub_pos.mpr (D.keptBefore i)).ne' zero).elim
  · exact ⟨j,rfl⟩
  · exact ((seamDistance_of_height_pos (D.privateVertices v)).ne' zero).elim

variable (D : SplitBoundaryDrawing G) (R : SplitBoundaryDrawing H)

def seamPoint : Joined_orderedBoundarySeam a b c V W → Plane
  | .inl i => Fin.addCases
      (fun j => quadrant D.cut false (D.drawing.point (.inl j)))
      (fun j => quadrant R.cut true (R.drawing.point (.inl j.rev))) i
  | .inr (.inl j) => quadrant D.cut false (D.drawing.point (.inr (.inl j)))
  | .inr (.inr (.inl v)) => quadrant D.cut false (D.drawing.point (.inr (.inr v)))
  | .inr (.inr (.inr w)) => quadrant R.cut true (R.drawing.point (.inr (.inr w)))

theorem seamPoint_left (v : Fin a ⊕ (Fin b ⊕ V)) :
    D.seamPoint R (seamLeft v) = quadrant D.cut false (D.drawing.point v) := by
  rcases v with i | (j | v)
  · simp [seamPoint,seamLeft,Fin.addCases_left]
  · rfl
  · rfl

variable (aligned : ∀ j : Fin b,
  (D.drawing.point (.inr (.inl j))).1-D.cut =
    (R.drawing.point (.inr (.inl j))).1-R.cut)

include aligned

theorem seamPoint_right (v : Fin c ⊕ (Fin b ⊕ W)) :
    D.seamPoint R (seamRight v) = quadrant R.cut true (R.drawing.point v) := by
  rcases v with i | (j | v)
  · simp only [seamPoint,seamRight,Fin.addCases_right,Fin.rev_rev]
  · change quadrant D.cut false (D.drawing.point (.inr (.inl j))) =
      quadrant R.cut true (R.drawing.point (.inr (.inl j)))
    rw [quadrant_shared_at (D.sharedAxis j) (D.sharedAfter j),
      quadrant_shared_at (R.sharedAxis j) (R.sharedAfter j),aligned]
  · rfl

theorem seam_cross (u : Fin a ⊕ (Fin b ⊕ V)) (v : Fin c ⊕ (Fin b ⊕ W))
    (eq : quadrant D.cut false (D.drawing.point u) = quadrant R.cut true (R.drawing.point v)) :
    seamLeft u = seamRight v := by
  have x := congrArg Prod.fst eq
  rw [quadrant_left_x,quadrant_right_x] at x
  have nonnegL := D.distance_nonnegative u
  have nonnegR := R.distance_nonnegative v
  obtain ⟨i,rfl⟩ := D.shared_of_distance_zero (show seamDistance D.cut (D.drawing.point u) = 0 by linarith)
  obtain ⟨j,rfl⟩ := R.shared_of_distance_zero (show seamDistance R.cut (R.drawing.point v) = 0 by linarith)
  have same : D.drawing.point (.inr (.inl i)) = D.drawing.point (.inr (.inl j)) := by
    apply quadrant_injective D.cut false
    rw [eq, ← D.seamPoint_right R aligned (.inr (.inl j))]
    rfl
  exact congrArg seamLeft (D.drawing.point_injective same)

/-- Join two split drawings whose seam coordinates agree. -/
def joinSeamDrawing : PlaneDrawing (boundarySeamGraph G H) where
  point := D.seamPoint R
  point_injective u v eq := by
    rcases seamVertex_cases u with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases seamVertex_cases v with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [D.seamPoint_left R,D.seamPoint_left R] at eq
      exact congrArg seamLeft (D.drawing.point_injective (quadrant_injective _ _ eq))
    · rw [D.seamPoint_left R,D.seamPoint_right R aligned] at eq
      exact D.seam_cross R aligned x y eq
    · rw [D.seamPoint_right R aligned,D.seamPoint_left R] at eq
      exact (D.seam_cross R aligned y x eq.symm).symm
    · rw [D.seamPoint_right R aligned,D.seamPoint_right R aligned] at eq
      exact congrArg seamRight (R.drawing.point_injective (quadrant_injective _ _ eq))
  curve := Sum.elim (fun e => (quadrant D.cut false).comp (D.drawing.curve e))
    (fun e => (quadrant R.cut true).comp (R.drawing.curve e))
  curve_zero e := by
    rcases e with g | h
    · change quadrant D.cut false (D.drawing.curve g 0) = D.seamPoint R (seamLeft (G.src g))
      rw [D.drawing.curve_zero,D.seamPoint_left]
    · change quadrant R.cut true (R.drawing.curve h 0) = D.seamPoint R (seamRight (H.src h))
      rw [R.drawing.curve_zero,D.seamPoint_right R aligned]
  curve_one e := by
    rcases e with g | h
    · change quadrant D.cut false (D.drawing.curve g 1) = D.seamPoint R (seamLeft (G.dst g))
      rw [D.drawing.curve_one,D.seamPoint_left]
    · change quadrant R.cut true (R.drawing.curve h 1) = D.seamPoint R (seamRight (H.dst h))
      rw [R.drawing.curve_one,D.seamPoint_right R aligned]
  interior_injective e f s t hs ht eq := by
    rcases e with e | e <;> rcases f with f | f
    · obtain ⟨rfl,rfl⟩ := D.drawing.interior_injective e f s t hs ht
        (quadrant_injective D.cut false eq)
      exact ⟨rfl,rfl⟩
    · have x := congrArg Prod.fst eq
      change -seamDistance D.cut (D.drawing.curve e s) = seamDistance R.cut (R.drawing.curve f t) at x
      have hl := seamDistance_of_height_pos (k := D.cut) (D.privateCurves e s hs)
      have hr := seamDistance_of_height_pos (k := R.cut) (R.privateCurves f t ht)
      linarith
    · have x := congrArg Prod.fst eq
      change seamDistance R.cut (R.drawing.curve e s) = -seamDistance D.cut (D.drawing.curve f t) at x
      have hl := seamDistance_of_height_pos (k := D.cut) (D.privateCurves f t ht)
      have hr := seamDistance_of_height_pos (k := R.cut) (R.privateCurves e s hs)
      linarith
    · obtain ⟨rfl,rfl⟩ := R.drawing.interior_injective e f s t hs ht
        (quadrant_injective R.cut true eq)
      exact ⟨rfl,rfl⟩
  interior_avoids e t ht v eq := by
    rcases seamVertex_cases v with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · change _ = D.seamPoint R (seamLeft u) at eq
      rw [D.seamPoint_left] at eq
      rcases e with e | e
      · exact D.drawing.interior_avoids e t ht u (quadrant_injective D.cut false eq)
      · have x := congrArg Prod.fst eq
        change seamDistance R.cut (R.drawing.curve e t) = -seamDistance D.cut (D.drawing.point u) at x
        have hr := seamDistance_of_height_pos (k := R.cut) (R.privateCurves e t ht)
        have hl := D.distance_nonnegative u
        linarith
    · change _ = D.seamPoint R (seamRight u) at eq
      rw [D.seamPoint_right R aligned] at eq
      rcases e with e | e
      · have x := congrArg Prod.fst eq
        change -seamDistance D.cut (D.drawing.curve e t) = seamDistance R.cut (R.drawing.point u) at x
        have hl := seamDistance_of_height_pos (k := D.cut) (D.privateCurves e t ht)
        have hr := R.distance_nonnegative u
        linarith
      · exact R.drawing.interior_avoids e t ht u (quadrant_injective R.cut true eq)

theorem joinSeam_leftPoint (i : Fin a) :
    (D.joinSeamDrawing R aligned).point (.inl (Fin.castAdd c i)) =
      ((D.drawing.point (.inl i)).1-D.cut,0) := by
  change D.seamPoint R (seamLeft (.inl i)) = _
  rw [D.seamPoint_left,quadrant_kept (D.keptAxis i) (D.keptBefore i)]
  rfl

theorem joinSeam_rightPoint (i : Fin c) :
    (D.joinSeamDrawing R aligned).point (.inl (Fin.natAdd a i)) =
      (R.cut-(R.drawing.point (.inl i.rev)).1,0) := by
  have eq : seamRight (.inl i.rev : Fin c ⊕ (Fin b ⊕ W)) =
      (.inl (Fin.natAdd a i) : Joined_orderedBoundarySeam a b c V W) := by simp [seamRight]
  change D.seamPoint R (.inl (Fin.natAdd a i)) = _
  rw [← eq,D.seamPoint_right R aligned,quadrant_kept (R.keptAxis i.rev) (R.keptBefore i.rev)]
  rfl

/-- No exposed port is lost outside the specified shared interval. -/
def joinSeamOrdered : OrderedBoundaryDrawing (boundarySeamGraph G H) where
  drawing := D.joinSeamDrawing R aligned
  boundaryAxis i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [D.joinSeam_leftPoint R aligned]
    · rw [D.joinSeam_rightPoint R aligned]
  boundaryOrder i j := by
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;> intro order <;> dsimp only
    · rw [D.joinSeam_leftPoint R aligned,D.joinSeam_leftPoint R aligned]
      exact sub_lt_sub_right (D.keptOrder (show x < y from order)) _
    · rw [D.joinSeam_leftPoint R aligned,D.joinSeam_rightPoint R aligned]
      exact (sub_neg.mpr (D.keptBefore x)).trans (sub_pos.mpr (R.keptBefore y.rev))
    · exfalso
      simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at order
      omega
    · rw [D.joinSeam_rightPoint R aligned,D.joinSeam_rightPoint R aligned]
      apply sub_lt_sub_left
      apply R.keptOrder
      simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_rev] at *
      omega
  privateVertices v := by
    rcases v with j | (v | w)
    · change 0 < (quadrant D.cut false (D.drawing.point (.inr (.inl j)))).2
      rw [quadrant_shared_at (D.sharedAxis j) (D.sharedAfter j)]
      exact sub_pos.mpr (D.sharedAfter j)
    · exact quadrant_height (D.privateVertices v) false
    · exact quadrant_height (R.privateVertices w) true
  privateCurves e t ht := by
    rcases e with e | e
    · exact quadrant_height (D.privateCurves e t ht) false
    · exact quadrant_height (R.privateCurves e t ht) true

omit aligned

def alongAxis (f : C(ℝ,ℝ)) : C(Plane,Plane) where
  toFun p := (f p.1,p.2)
  continuous_toFun := by fun_prop

def alignAxis {G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E}
    (D : SplitBoundaryDrawing G) (f : C(ℝ,ℝ)) (order : StrictMono f) :
    SplitBoundaryDrawing G where
  drawing := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing D.drawing (alongAxis f) (by
    intro p q eq
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    exact Prod.ext (order.injective x) y)
  cut := f D.cut
  keptAxis := D.keptAxis
  keptOrder := order.comp D.keptOrder
  keptBefore i := order (D.keptBefore i)
  sharedAxis := D.sharedAxis
  sharedAfter j := order (D.sharedAfter j)
  privateVertices := D.privateVertices
  privateCurves := D.privateCurves

theorem order_cut_and_shared {b : ℕ} {s : Fin b → ℝ} {cut : ℝ}
    (after : ∀ j, cut < s j) (order : StrictMono s) :
    StrictMono (Fin.cons cut s) := by
  intro i j
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
  · simp
  · intro _
    exact after y
  · intro impossible
    exact ((not_lt_of_ge (Fin.zero_le _)) impossible).elim
  · intro smaller
    exact order (Fin.succ_lt_succ_iff.mp smaller)

/-- Two ordered boundaries with corresponding final intervals can be
joined by a certified drawing. Alignment moves only the real drawing,
keeping every vertex, occurrence and boundary label of each piece. -/
def joinOrderedSeam {G : MultiGraph (Fin (a+b) ⊕ V) E}
    {H : MultiGraph (Fin (c+b) ⊕ W) F}
    (D : OrderedBoundaryDrawing G) (R : OrderedBoundaryDrawing H) :
    OrderedBoundaryDrawing (boundarySeamGraph (splitBoundaryGraph G) (splitBoundaryGraph H)) := by
  let L := SplitBoundaryDrawing.ofOrdered D
  let S := SplitBoundaryDrawing.ofOrdered R
  let x (i : Fin b) := (L.drawing.point (.inr (.inl i))).1
  let y (i : Fin b) := (S.drawing.point (.inr (.inl i))).1
  have lx : StrictMono x := by
    intro i j lt
    exact D.boundaryOrder (show Fin.natAdd a i < Fin.natAdd a j from
      Nat.add_lt_add_left lt a)
  have ry : StrictMono y := by
    intro i j lt
    exact R.boundaryOrder (show Fin.natAdd c i < Fin.natAdd c j from
      Nat.add_lt_add_left lt c)
  let matchAxis := exists_orderedBoundaryAlignment (Fin.cons S.cut y) (Fin.cons L.cut x)
    (order_cut_and_shared S.sharedAfter ry) (order_cut_and_shared L.sharedAfter lx)
  let map := Classical.choose matchAxis
  have exactMatch := (Classical.choose_spec matchAxis).2
  let T := S.alignAxis map (Classical.choose_spec matchAxis).1
  apply L.joinSeamOrdered T
  intro j
  change x j-L.cut = map (y j)-map S.cut
  have base : map S.cut = L.cut := exactMatch 0
  have shared : map (y j) = x j := exactMatch j.succ
  rw [base,shared]

end SplitBoundaryDrawing

end SymPlGH
