module

public import SymPlGH.Problem.ProperCollapseSquare
public import PlanarHom.PlanarSeparatedTreeQuotient
public import PlanarHom.PlaneDrawingMap

/-!
# Ordered exterior under separated tree contraction

Each tree meets the axis at most at its root. A surrounding
square protects that axis segment. Restoring its boundary
after collapse keeps all original exterior roots fixed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval
open scoped Classical

variable {V E W F : Type} [Finite V] [Finite E] [Fintype W]
variable {G : MultiGraph V E}

private theorem dist_squareCentre {r : ℝ} {x : Plane} (height : x.2 < r) :
    dist x (0,r) = max |x.1| (r-x.2) := by
  rw [Prod.dist_eq]
  change max (dist x.1 0) (dist x.2 r) = _
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_neg (sub_neg.mpr height),neg_sub]

/-- Contract disjoint rooted trees whose only vertices on the
axis are roots. Every exposed root remains at its original
point, with private vertices and open edges above the axis. -/
theorem PolygonalDrawing.exists_quotientDrawing_preserving_axis
    (P : PolygonalDrawing G) (root : W → V) (edges : W → List E)
    (order : ∀ w, G.RootedInsertionOrder (root w) (edges w))
    (q : V → W) (atRoot : ∀ w, q (root w) = w)
    (owner : ∀ w x, x ∈ G.rootedEdgeVertexSet (root w) (edges w) ↔ q x = w)
    (keep : F → E) (keepInj : Function.Injective keep)
    (keepOff : ∀ e w, keep e ∉ edges w)
    (vertices : ∀ x, 0 ≤ (P.drawing.point x).2)
    (curves : ∀ e t, Inside t → 0 < (P.drawing.curve e t).2)
    (rootAxis : ∀ x, (P.drawing.point x).2 = 0 → x = root (q x)) :
    ∃ Q : PlaneDrawing (G.quotientGraph q keep),
      (∀ w, (P.drawing.point (root w)).2 = 0 → Q.point w = P.drawing.point (root w)) ∧
      (∀ w, 0 < (P.drawing.point (root w)).2 → 0 < (Q.point w).2) ∧
      (∀ e t, Inside t → 0 < (Q.curve e t).2) := by
  let D := P.drawing
  let S (w : W) := D.drawnTreeSupport (root w) (edges w)
  have vertex (w : W) (x : V) : D.point x ∈ S w ↔ q x = w :=
    (D.point_mem_drawnTreeSupport_iff (root w) (edges w) x).trans (owner w x)
  have separate (u v : W) (different : u ≠ v) : Disjoint (S u) (S v) := by
    apply D.drawnTreeSupport_disjoint_of_vertices
    exact Set.disjoint_left.mpr fun x hu hv => different (((owner _ _).mp hu).symm.trans ((owner _ _).mp hv))
  obtain ⟨C⟩ := P.exists_separatedTreeCollapse root edges order separate
  have onto : Function.Surjective q := fun w => ⟨root w,atRoot w⟩
  have field (x y : V) : q x = q y ↔ x = y ∨ ∃ w, D.point x ∈ S w ∧ D.point y ∈ S w := by
    simp only [vertex]
    constructor
    · intro same
      exact Or.inr ⟨q x,rfl,same.symm⟩
    · rintro (rfl | ⟨w,hx,hy⟩)
      · rfl
      · exact hx.trans hy.symm
  have avoids (e : F) (t : I) (inside : Inside t) (w : W) : D.curve (keep e) t ∉ S w := by
    intro member
    simp only [S,PlaneDrawing.drawnTreeSupport,Set.mem_union,Set.mem_singleton_iff,Set.mem_iUnion] at member
    rcases member with atVertex | ⟨f,hf,onEdge⟩
    · exact D.interior_avoids (keep e) t inside (root w) atVertex
    · apply D.interior_notMem_other_range _ inside onEdge
      exact fun equal => keepOff e w (equal.symm ▸ hf)
  have support (w : W) : S w ⊆ D.support := by
    intro x member
    simp only [S,PlaneDrawing.drawnTreeSupport,Set.mem_union,Set.mem_singleton_iff,Set.mem_iUnion] at member
    rcases member with eq | ⟨e,_,onEdge⟩
    · exact Or.inl ⟨root w,eq.symm⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨e,onEdge⟩)
  have supportHeight (x : Plane) (h : x ∈ D.support) : 0 ≤ x.2 := by
    rcases h with ⟨v,rfl⟩ | h
    · exact vertices v
    obtain ⟨e,t,rfl⟩ := Set.mem_iUnion.mp h
    rcases eq_or_ne t 0 with rfl | after
    · rw [D.curve_zero]
      exact vertices _
    rcases eq_or_ne t 1 with rfl | before
    · rw [D.curve_one]
      exact vertices _
    exact (curves e t (PlaneDrawing.inside_of_ne_endpoints after before)).le
  have axisTree (w : W) {x : Plane} (member : x ∈ S w) (axis : x.2 = 0) :
      x = D.point (root w) := by
    have atVertex (v : V) (read : D.point v = x) : x = D.point (root w) := by
      have belongs : D.point v ∈ S w := by rw [read]; exact member
      have height : (D.point v).2 = 0 := (congrArg Prod.snd read).trans axis
      have same : v = root w :=
        (rootAxis v height).trans (congrArg root ((vertex w v).mp belongs))
      rw [← read,same]
    have same := member
    simp only [S,PlaneDrawing.drawnTreeSupport,Set.mem_union,Set.mem_singleton_iff,Set.mem_iUnion] at same
    rcases same with eq | ⟨e,_,t,eq⟩
    · exact eq
    rcases eq_or_ne t 0 with rfl | after
    · exact atVertex (G.src e) ((D.curve_zero e).symm.trans eq)
    rcases eq_or_ne t 1 with rfl | before
    · exact atVertex (G.dst e) ((D.curve_one e).symm.trans eq)
    have above := curves e t (PlaneDrawing.inside_of_ne_endpoints after before)
    rw [eq,axis] at above
    exact (lt_irrefl _ above).elim
  obtain ⟨R,large,bound⟩ := D.isCompact_support.isBounded.subset_ball_lt 1 (0 : Plane)
  have positive : 0 < R := zero_lt_one.trans large
  let centre : Plane := (0,R)
  have squareRead (x : Plane) (member : x ∈ D.support) :
      x ∈ closedBall centre R ∧ (x ∈ sphere centre R ↔ x.2 = 0) := by
    have coords : |x.1| < R ∧ |x.2| < R := by
      have inside := bound member
      simpa only [mem_ball,Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] using inside
    have distance := dist_squareCentre ((abs_lt.mp coords.2).2)
    have level := supportHeight x member
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,distance]
      exact max_le coords.1.le (sub_le_self _ level)
    · rw [mem_sphere,distance]
      constructor
      · intro shell
        rcases max_choice |x.1| (R-x.2) with first | second
        · exact (coords.1.ne (first.symm.trans shell)).elim
        · linarith [second.symm.trans shell]
      · intro zero
        rw [zero,sub_zero,max_eq_right coords.1.le]
  have shellInj : InjOn C.map (sphere centre R) := by
    intro x hx y hy same
    rcases (C.fibers x y).mp same with eq | ⟨w,_,sx,sy⟩
    · exact eq
    · exact (axisTree w sx ((squareRead x (support w sx)).2.mp hx)).trans
        (axisTree w sy ((squareRead y (support w sy)).2.mp hy)).symm
  have outside (x : Plane) (far : x ∉ closedBall centre R) (y : Plane) (same : C.map x = C.map y) : x = y := by
    rcases (C.fibers x y).mp same with eq | ⟨w,_,sx,_⟩
    · exact eq
    · exact (far (squareRead _ (support w sx)).1).elim
  obtain ⟨H,fixed,inside⟩ := exists_squareBoundary_restoration C.map C.proper C.onto centre positive shellInj outside
  let raw := D.quotientBySeparatedCollapse S C q onto keep keepInj field avoids
  let Q := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing raw ⟨H,H.continuous⟩ H.injective
  have qPoint (w : W) : Q.point w = H (C.map (D.point (root w))) := by
    change H (C.map (D.point (Classical.choose (onto w)))) = _
    apply congrArg H
    apply (C.fibers _ _).mpr
    exact Or.inr ⟨w,Finset.mem_univ _,(vertex w _).mpr (Classical.choose_spec (onto w)),
      (vertex w _).mpr (atRoot w)⟩
  have strictlyAbove (x : Plane) (member : x ∈ D.support) (original : 0 < x.2)
      (away : ∀ w, x ∈ S w → 0 < (D.point (root w)).2) : 0 < (H (C.map x)).2 := by
    let y := H (C.map x)
    have inSquare : y ∈ closedBall centre R := inside (squareRead x member).1
    have vertical : |y.2-R| ≤ R := by
      have value := mem_closedBall.mp inSquare
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at value
      exact value.2
    have nonnegative : 0 ≤ y.2 := by linarith [(abs_le.mp vertical).1]
    by_contra! notAbove
    have axis : y.2 = 0 := le_antisymm notAbove nonnegative
    have onSquare : y ∈ sphere centre R := by
      apply mem_sphere.mpr
      refine le_antisymm (mem_closedBall.mp inSquare) ?_
      have less : y.2 < R := by rw [axis]; exact positive
      rw [dist_squareCentre less,axis,sub_zero]
      exact le_max_right _ _
    have same : C.map x = C.map y := H.injective (fixed y onSquare).symm
    rcases (C.fibers x y).mp same with eq | ⟨w,_,sx,sy⟩
    · exact original.ne' ((congrArg Prod.snd eq).trans axis)
    · exact (away w sx).ne' ((congrArg Prod.snd (axisTree w sy axis)).symm.trans axis)
  refine ⟨Q,?_,?_,?_⟩
  · intro w axis
    rw [qPoint]
    exact fixed _ ((squareRead _ (Or.inl ⟨root w,rfl⟩)).2.mpr axis)
  · intro w live
    rw [qPoint]
    refine strictlyAbove _ (Or.inl ⟨root w,rfl⟩) live (fun v member => ?_)
    rwa [← ((atRoot w).symm.trans ((vertex v _).mp member))]
  · intro e t openEdge
    change 0 < (H (C.map (D.curve (keep e) t))).2
    exact strictlyAbove _ (Or.inr (Set.mem_iUnion.mpr ⟨keep e,t,rfl⟩)) (curves (keep e) t openEdge)
      (fun w member => (avoids e t openEdge w member).elim)

end PlanarHom.MultiGraph
