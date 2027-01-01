module

public import SymPlGH.Problem.AdjacentPairGraph

/-!
# Ordered drawings of boundary Gram graphs

Map the upper half-plane into a quadrant, reflect a second copy, and
identify the summed terminals along the common side. The retained
terminals lie on the other sides in forward and reverse order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {a b : ℕ} {V E : Type}

abbrev BeforeFold (a b : ℕ) (V : Type) := Fin a ⊕ (Fin b ⊕ V)

abbrev AfterFold (a b : ℕ) (V : Type) :=
  Fin (a+a) ⊕ (Fin b ⊕ (V ⊕ V))

/-- The two vertex maps agree at every common terminal. -/
def boundaryGramVertex (mirror : Bool) : BeforeFold a b V → AfterFold a b V
  | .inl i => .inl (if mirror then Fin.natAdd a i.rev else Fin.castAdd a i)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr v) => .inr (.inr (if mirror then .inr v else .inl v))

/-- Reflect and join along the summed terminals. Every original edge
occurrence is retained in each copy. -/
def boundaryGramGraph (G : MultiGraph (BeforeFold a b V) E) :
    MultiGraph (AfterFold a b V) (E ⊕ E) where
  src := Sum.elim (boundaryGramVertex false ∘ G.src) (boundaryGramVertex true ∘ G.src)
  dst := Sum.elim (boundaryGramVertex false ∘ G.dst) (boundaryGramVertex true ∘ G.dst)

/-- The retained and summed boundary intervals lie on opposite sides
of a cut, with all other vertices and edge interiors above the axis. -/
structure SplitBoundaryDrawing (G : MultiGraph (BeforeFold a b V) E) where
  drawing : PlaneDrawing G
  cut : ℝ
  keptAxis : ∀ i : Fin a, (drawing.point (.inl i)).2 = 0
  keptOrder : StrictMono (fun i : Fin a => (drawing.point (.inl i)).1)
  keptBefore : ∀ i : Fin a, (drawing.point (.inl i)).1 < cut
  sharedAxis : ∀ j : Fin b, (drawing.point (.inr (.inl j))).2 = 0
  sharedAfter : ∀ j : Fin b, cut < (drawing.point (.inr (.inl j))).1
  privateVertices : ∀ v : V, 0 < (drawing.point (.inr (.inr v))).2
  privateCurves : ∀ e t, Inside t → 0 < (drawing.curve e t).2

/-- Reindex the two consecutive intervals for the fold. -/
def splitBoundaryVertexEquiv : BeforeFold a b V ≃ Fin (a+b) ⊕ V :=
  (Equiv.sumAssoc (Fin a) (Fin b) V).symm.trans
    (finSumFinEquiv.sumCongr (Equiv.refl V))

/-- Splitting the boundary list preserves every labelled occurrence. -/
def splitBoundaryGraph (G : MultiGraph (Fin (a+b) ⊕ V) E) :
    MultiGraph (BeforeFold a b V) E :=
  G.reindex splitBoundaryVertexEquiv.symm (Equiv.refl E)

theorem exists_cut (x : Fin (a+b) → ℝ) (order : StrictMono x) :
    ∃ c, (∀ i : Fin a, x (Fin.castAdd b i) < c) ∧
      ∀ j : Fin b, c < x (Fin.natAdd a j) := by
  cases a with
  | zero =>
    obtain ⟨m,lower⟩ := (Set.finite_range (fun j : Fin b => x (Fin.natAdd 0 j))).bddBelow
    refine ⟨m-1,fun i => i.elim0,fun j => ?_⟩
    exact (sub_lt_self _ zero_lt_one).trans_le (lower (Set.mem_range_self j))
  | succ a =>
    cases b with
    | zero =>
      obtain ⟨m,upper⟩ := (Set.finite_range (fun i : Fin (a+1) => x (Fin.castAdd 0 i))).bddAbove
      exact ⟨m+1,fun i => (upper (Set.mem_range_self i)).trans_lt
        (lt_add_of_pos_right _ zero_lt_one),fun j => j.elim0⟩
    | succ b =>
      have gap : Fin.castAdd (b+1) (Fin.last a) < Fin.natAdd (a+1) (0 : Fin (b+1)) := by
        simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_last,Fin.val_natAdd,Fin.val_zero,add_zero]
        omega
      obtain ⟨c, before, after⟩ := exists_between (order gap)
      refine ⟨c,fun i => ?_,fun j => ?_⟩
      · apply LT.lt.trans_le' before
        exact order.monotone (show Fin.castAdd (b+1) i ≤ Fin.castAdd (b+1) (Fin.last a) from Fin.le_last i)
      · apply after.trans_le
        exact order.monotone (by simp only [Fin.le_def,Fin.val_natAdd,Fin.val_zero]; omega)

/-- Any split of an ordered boundary into an initial interval and its
complement has a cut strictly between the two intervals. -/
def SplitBoundaryDrawing.ofOrdered {G : MultiGraph (Fin (a+b) ⊕ V) E}
    (D : OrderedBoundaryDrawing G) : SplitBoundaryDrawing (splitBoundaryGraph G) := by
  let gap := exists_cut _ D.boundaryOrder
  let d := D.drawing.transport (G.reindexEquiv splitBoundaryVertexEquiv.symm (Equiv.refl E))
  refine ⟨d,Classical.choose gap,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => D.boundaryAxis (Fin.castAdd b i)
  · intro i j ij
    exact D.boundaryOrder (show Fin.castAdd b i < Fin.castAdd b j from ij)
  · exact (Classical.choose_spec gap).1
  · exact fun j => D.boundaryAxis (Fin.natAdd a j)
  · exact (Classical.choose_spec gap).2
  · exact D.privateVertices
  · exact D.privateCurves

def distanceToSeam (c : ℝ) (p : Plane) : ℝ := max (c-p.1) 0 + p.2

def foldHeight (c : ℝ) (p : Plane) : ℝ := max (p.1-c) 0 + p.2

/-- Put an upper half-plane on one side of a vertical seam. -/
def quadrant (c : ℝ) (mirror : Bool) : C(Plane, Plane) where
  toFun p := (if mirror then distanceToSeam c p else -distanceToSeam c p,
    foldHeight c p)
  continuous_toFun := by
    unfold distanceToSeam foldHeight
    cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- The quadrant map is injective. -/
theorem quadrant_injective (c : ℝ) (mirror : Bool) :
    Function.Injective (quadrant c mirror) := by
  intro p q eq
  have horizontal : distanceToSeam c p = distanceToSeam c q := by
    have hx := congrArg Prod.fst eq
    cases mirror
    · exact neg_injective hx
    · exact hx
  have vertical : foldHeight c p = foldHeight c q := congrArg Prod.snd eq
  have recover (z : Plane) : foldHeight c z - distanceToSeam c z = z.1-c := by
    unfold foldHeight distanceToSeam
    rcases le_total c z.1 with h | h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
  have x : p.1 = q.1 := by linarith [recover p,recover q]
  have y : p.2 = q.2 := by
    unfold foldHeight at vertical
    rw [x] at vertical
    exact add_left_cancel vertical
  exact Prod.ext x y

private theorem seamDistance_kept {c : ℝ} {p : Plane}
    (axis : p.2 = 0) (before : p.1 < c) : distanceToSeam c p = c-p.1 := by
  simp [distanceToSeam,axis,max_eq_left (sub_nonneg.mpr before.le)]

private theorem seamDistance_shared {c : ℝ} {p : Plane}
    (axis : p.2 = 0) (after : c < p.1) : distanceToSeam c p = 0 := by
  simp [distanceToSeam,axis,max_eq_right (sub_nonpos.mpr after.le)]

theorem seamDistance_pos {c : ℝ} {p : Plane} (pos : 0 < p.2) :
    0 < distanceToSeam c p :=
  add_pos_of_nonneg_of_pos (le_max_right _ _) pos

/-- The quadrant map sends a point on the axis left of `c` to the axis point at signed distance
    `p.1 - c`, negated when mirrored. -/
theorem quadrant_kept {c : ℝ} {p : Plane} (axis : p.2 = 0)
    (before : p.1 < c) (mirror : Bool) :
    quadrant c mirror p = (if mirror then c-p.1 else p.1-c, 0) := by
  change ( (if mirror then distanceToSeam c p else -distanceToSeam c p),
    foldHeight c p) = _
  rw [seamDistance_kept axis before]
  cases mirror <;> simp [foldHeight, axis, max_eq_right (sub_nonpos.mpr before.le)]

private theorem quadrant_shared {c : ℝ} {p : Plane} (axis : p.2 = 0)
    (after : c < p.1) (mirror : Bool) : quadrant c mirror p = (0,p.1-c) := by
  change ( (if mirror then distanceToSeam c p else -distanceToSeam c p),
    foldHeight c p) = _
  rw [seamDistance_shared axis after]
  simp [foldHeight,axis,max_eq_left (sub_nonneg.mpr after.le)]

/-- If `p` has positive height, so does its quadrant image, for either mirror choice. -/
theorem quadrant_height {c : ℝ} {p : Plane} (positive : 0 < p.2)
    (mirror : Bool) : 0 < (quadrant c mirror p).2 :=
  add_pos_of_nonneg_of_pos (le_max_right _ _) positive

/-- At the cut point on the axis, the quadrant map gives the origin. -/
theorem quadrant_atCut {c : ℝ} {p : Plane} (axis : p.2 = 0) (cut : p.1 = c)
    (mirror : Bool) : quadrant c mirror p = (0,0) := by
  cases mirror <;> simp [quadrant,distanceToSeam,foldHeight,axis,cut]

/-- If `p` has positive height, its mirrored quadrant image has positive first coordinate. -/
theorem quadrant_right_of_height (c : ℝ) {p : Plane} (positive : 0 < p.2) :
    0 < (quadrant c true p).1 :=
  seamDistance_pos positive

namespace SplitBoundaryDrawing

variable {G : MultiGraph (BeforeFold a b V) E} (D : SplitBoundaryDrawing G)

def foldedPoint : AfterFold a b V → Plane
  | .inl i => Fin.addCases
      (fun j => quadrant D.cut false (D.drawing.point (.inl j)))
      (fun j => quadrant D.cut true (D.drawing.point (.inl j.rev))) i
  | .inr (.inl j) => quadrant D.cut false (D.drawing.point (.inr (.inl j)))
  | .inr (.inr (.inl v)) => quadrant D.cut false (D.drawing.point (.inr (.inr v)))
  | .inr (.inr (.inr v)) => quadrant D.cut true (D.drawing.point (.inr (.inr v)))

theorem foldedPoint_atVertex (mirror : Bool) (v : BeforeFold a b V) :
    D.foldedPoint (boundaryGramVertex mirror v) = quadrant D.cut mirror (D.drawing.point v) := by
  rcases v with i | (j | v)
  · cases mirror
    · simp [boundaryGramVertex,foldedPoint]
    · simp only [boundaryGramVertex, ite_true,foldedPoint,Fin.addCases_right,Fin.rev_rev]
  · cases mirror
    · rfl
    · simp only [boundaryGramVertex,foldedPoint]
      rw [quadrant_shared (D.sharedAxis j) (D.sharedAfter j) false,
        quadrant_shared (D.sharedAxis j) (D.sharedAfter j) true]
  · cases mirror <;> rfl

theorem exists_boundaryGramVertex (v : AfterFold a b V) :
    ∃ mirror w, boundaryGramVertex mirror w = v := by
  rcases v with i | (j | (v | v))
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact ⟨false,.inl k,rfl⟩
    · exact ⟨true,.inl k.rev,by simp [boundaryGramVertex]⟩
  · exact ⟨false,.inr (.inl j),rfl⟩
  · exact ⟨false,.inr (.inr v),rfl⟩
  · exact ⟨true,.inr (.inr v),rfl⟩

theorem seamDistance_nonneg (v : BeforeFold a b V) :
    0 ≤ distanceToSeam D.cut (D.drawing.point v) := by
  rcases v with i | (j | v)
  · rw [seamDistance_kept (D.keptAxis i) (D.keptBefore i)]
    exact sub_nonneg.mpr (D.keptBefore i).le
  · rw [seamDistance_shared (D.sharedAxis j) (D.sharedAfter j)]
  · exact (seamDistance_pos (D.privateVertices v)).le

private theorem shared_of_seamDistance_zero {v : BeforeFold a b V}
    (zero : distanceToSeam D.cut (D.drawing.point v) = 0) :
    ∃ j, v = .inr (.inl j) := by
  rcases v with i | (j | v)
  · rw [seamDistance_kept (D.keptAxis i) (D.keptBefore i)] at zero
    exact ((sub_pos.mpr (D.keptBefore i)).ne' zero).elim
  · exact ⟨j,rfl⟩
  · exact ((seamDistance_pos (D.privateVertices v)).ne' zero).elim

theorem same_side {s : Bool} {u v : BeforeFold a b V}
    (eq : quadrant D.cut s (D.drawing.point u) =
      quadrant D.cut s (D.drawing.point v)) :
    boundaryGramVertex s u = boundaryGramVertex s v :=
  congrArg _ (D.drawing.point_injective (quadrant_injective _ _ eq))

theorem across_seam {u v : BeforeFold a b V}
    (eq : quadrant D.cut false (D.drawing.point u) =
      quadrant D.cut true (D.drawing.point v)) :
    boundaryGramVertex false u = boundaryGramVertex true v := by
  have x : -distanceToSeam D.cut (D.drawing.point u) =
      distanceToSeam D.cut (D.drawing.point v) := congrArg Prod.fst eq
  have first := D.seamDistance_nonneg u
  have second := D.seamDistance_nonneg v
  obtain ⟨i,rfl⟩ := D.shared_of_seamDistance_zero (by linarith :
    distanceToSeam D.cut (D.drawing.point u) = 0)
  obtain ⟨j,rfl⟩ := D.shared_of_seamDistance_zero (by linarith :
    distanceToSeam D.cut (D.drawing.point v) = 0)
  have same : boundaryGramVertex false (.inr (.inl i) : BeforeFold a b V) =
      boundaryGramVertex false (.inr (.inl j)) := D.same_side (by
    rwa [quadrant_shared (D.sharedAxis j) (D.sharedAfter j) false,
      ← quadrant_shared (D.sharedAxis j) (D.sharedAfter j) true])
  exact same

theorem quadrant_opposite_ne {p q : Plane}
    (p_pos : 0 < distanceToSeam D.cut p)
    (q_nonnegative : 0 ≤ distanceToSeam D.cut q) (side : Bool) :
    quadrant D.cut side p ≠ quadrant D.cut (!side) q := by
  intro same
  have x := congrArg Prod.fst same
  cases side
  · change -distanceToSeam D.cut p = distanceToSeam D.cut q at x
    linarith
  · change distanceToSeam D.cut p = -distanceToSeam D.cut q at x
    linarith

/-- Fold both copies into the upper half-plane with the summed
vertices private and the retained vertices exposed. -/
def fold : PlaneDrawing (boundaryGramGraph G) where
  point := D.foldedPoint
  point_injective u v eq := by
    obtain ⟨s,u,rfl⟩ := exists_boundaryGramVertex u
    obtain ⟨t,v,rfl⟩ := exists_boundaryGramVertex v
    change D.foldedPoint _ = D.foldedPoint _ at eq
    rw [D.foldedPoint_atVertex,D.foldedPoint_atVertex] at eq
    cases s <;> cases t
    · exact D.same_side eq
    · exact D.across_seam eq
    · exact (D.across_seam eq.symm).symm
    · exact D.same_side eq
  curve := Sum.elim (fun e => (quadrant D.cut false).comp (D.drawing.curve e))
    (fun e => (quadrant D.cut true).comp (D.drawing.curve e))
  curve_zero e := by
    rcases e with e | e
    · change quadrant D.cut false (D.drawing.curve e 0) =
        D.foldedPoint (boundaryGramVertex false (G.src e))
      rw [D.drawing.curve_zero,D.foldedPoint_atVertex]
    · change quadrant D.cut true (D.drawing.curve e 0) =
        D.foldedPoint (boundaryGramVertex true (G.src e))
      rw [D.drawing.curve_zero,D.foldedPoint_atVertex]
  curve_one e := by
    rcases e with e | e
    · change quadrant D.cut false (D.drawing.curve e 1) =
        D.foldedPoint (boundaryGramVertex false (G.dst e))
      rw [D.drawing.curve_one,D.foldedPoint_atVertex]
    · change quadrant D.cut true (D.drawing.curve e 1) =
        D.foldedPoint (boundaryGramVertex true (G.dst e))
      rw [D.drawing.curve_one,D.foldedPoint_atVertex]
  interior_injective e f s t hs ht eq := by
    rcases e with e | e <;> rcases f with f | f
    · obtain ⟨rfl,rfl⟩ := D.drawing.interior_injective e f s t hs ht
        (quadrant_injective D.cut false eq)
      exact ⟨rfl,rfl⟩
    · exact (D.quadrant_opposite_ne (seamDistance_pos (D.privateCurves e s hs))
        (seamDistance_pos (D.privateCurves f t ht)).le false eq).elim
    · exact (D.quadrant_opposite_ne (seamDistance_pos (D.privateCurves e s hs))
        (seamDistance_pos (D.privateCurves f t ht)).le true eq).elim
    · obtain ⟨rfl,rfl⟩ := D.drawing.interior_injective e f s t hs ht
        (quadrant_injective D.cut true eq)
      exact ⟨rfl,rfl⟩
  interior_avoids e t ht v eq := by
    obtain ⟨s,v,rfl⟩ := exists_boundaryGramVertex v
    change _ = D.foldedPoint _ at eq
    rw [D.foldedPoint_atVertex] at eq
    rcases e with e | e <;> cases s
    · exact D.drawing.interior_avoids e t ht v (quadrant_injective D.cut false eq)
    · exact D.quadrant_opposite_ne (seamDistance_pos (D.privateCurves e t ht))
        (D.seamDistance_nonneg v) false eq
    · exact D.quadrant_opposite_ne (seamDistance_pos (D.privateCurves e t ht))
        (D.seamDistance_nonneg v) true eq
    · exact D.drawing.interior_avoids e t ht v (quadrant_injective D.cut true eq)

/-- The boundary vertices of the folded drawing lie on the horizontal axis. -/
theorem fold_axis (i : Fin (a+a)) : (D.fold.point (.inl i)).2 = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [fold,foldedPoint,quadrant_kept (D.keptAxis j) (D.keptBefore j)]
  · change (Fin.addCases _ _ (Fin.natAdd a j) : Plane).2 = 0
    rw [Fin.addCases_right,quadrant_kept (D.keptAxis j.rev) (D.keptBefore j.rev)]

private theorem fold_left_x (i : Fin a) :
    (D.fold.point (.inl (Fin.castAdd a i))).1 = (D.drawing.point (.inl i)).1-D.cut := by
  simp [fold,foldedPoint,quadrant_kept (D.keptAxis i) (D.keptBefore i)]

private theorem fold_right_x (i : Fin a) :
    (D.fold.point (.inl (Fin.natAdd a i))).1 = D.cut-(D.drawing.point (.inl i.rev)).1 := by
  change (Fin.addCases _ _ (Fin.natAdd a i) : Plane).1 = _
  rw [Fin.addCases_right,quadrant_kept (D.keptAxis i.rev) (D.keptBefore i.rev)]
  rfl

/-- The boundary vertices of the folded drawing are ordered strictly from left to right. -/
theorem fold_order : StrictMono (fun i : Fin (a+a) => (D.fold.point (.inl i)).1) := by
  intro i j
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;> intro lt <;> dsimp only
  · rw [D.fold_left_x,D.fold_left_x]
    exact sub_lt_sub_right (D.keptOrder (show u.val < v.val from lt)) _
  · rw [D.fold_left_x,D.fold_right_x]
    exact (sub_neg.mpr (D.keptBefore u)).trans (sub_pos.mpr (D.keptBefore v.rev))
  · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at lt
    omega
  · rw [D.fold_right_x,D.fold_right_x]
    apply sub_lt_sub_left
    apply D.keptOrder
    simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_rev] at *
    omega

/-- Private vertices of the folded drawing lie strictly in the upper half-plane. -/
theorem fold_privateVertices (v : Fin b ⊕ (V ⊕ V)) :
    0 < (D.fold.point (.inr v)).2 := by
  rcases v with j | (v | v)
  · change 0 < (quadrant D.cut false (D.drawing.point (.inr (.inl j)))).2
    rw [quadrant_shared (D.sharedAxis j) (D.sharedAfter j)]
    exact sub_pos.mpr (D.sharedAfter j)
  · exact quadrant_height (D.privateVertices v) false
  · exact quadrant_height (D.privateVertices v) true

/-- Interior points of the curves of the folded drawing lie strictly in the upper half-plane. -/
theorem fold_privateCurves (e : E ⊕ E) (t : I) (ht : Inside t) :
    0 < (D.fold.curve e t).2 := by
  rcases e with e | e
  · exact quadrant_height (D.privateCurves e t ht) false
  · exact quadrant_height (D.privateCurves e t ht) true

/-- The reflected graph can be used again with its new ordered boundary. -/
def foldOrdered : OrderedBoundaryDrawing (boundaryGramGraph G) where
  drawing := D.fold
  boundaryAxis := D.fold_axis
  boundaryOrder := D.fold_order
  privateVertices := D.fold_privateVertices
  privateCurves := D.fold_privateCurves

end SplitBoundaryDrawing
end SymPlGH
