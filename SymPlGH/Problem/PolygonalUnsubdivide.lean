module

public import SymPlGH.Problem.PlaneOccurrenceArc
public import SymPlGH.Problem.SubdividedCouponRows
public import PlanarHom.PlaneDrawingUnsubdivide
public import PlanarHom.PlanarPolygonalization
public import PlanarHom.PolygonalMidpointRefinement
public import SymPlGH.Problem.SubdividedForwardRotation

/-!
# Polygonal suppression of edge midpoints

A joined edge follows the two exact half-edge chains. Reparametrizing
their concatenation as a finite segment chain preserves each curve
range and permits coincident original endpoints.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Polygonal.Chain

open Set unitInterval MultiGraph PlanarityLRRealization
open scoped Convex

private theorem cons_strictPath_trans {U : Set Plane} {x a y : Plane}
    (first : [x -[ℝ] a] ⊆ U) (tail : Chain U a y) (live : tail.length ≠ 0) :
    (Chain.cons first tail).strictPath = (Path.segment x a).trans tail.strictPath := by
  cases tail with
  | nil => exact (live rfl).elim
  | cons => rfl

/-- The assembled finite chain retains a loop's two endpoint parameters. -/
theorem append_graphArc {U : Set Plane} {x y z : Plane} (p : Chain U x y) (q : Chain U y z)
    (pSimple : p.IsSimple) (qSimple : q.IsSimple) (qLive : q.length ≠ 0)
    (meet : ∀ w, w ∈ p.support → w ∈ q.support → w = y ∨ (w = x ∧ x = z))
    (qEnds : y ≠ z) :
    GraphArc (p.append q).strictPath := by
  cases p with
  | nil => exact graphArc_of_injective (q.strictPath_injective qSimple qEnds)
  | @cons x a y first tail =>
    have notTail : x ∉ tail.support := simple_source_notMem_tail first tail pSimple
    have onlyJoin (w : Plane) (inTail : w ∈ tail.support) (inQ : w ∈ q.support) : w = y := by
      rcases meet w (by rw [support_cons]; exact Or.inr inTail) inQ with join | ⟨atSource,_⟩
      · exact join
      · exact (notTail (atSource ▸ inTail)).elim
    have tailSimple := tail.append_simple q pSimple.2.1 qSimple onlyJoin
    have tailLive : (tail.append q).length ≠ 0 := by rw [length_append]; omega
    have apart : a ≠ z := by
      intro same
      exact qEnds ((onlyJoin a tail.source_mem_support (same ▸ q.target_mem_support)).symm.trans same)
    change GraphArc (Chain.cons first (tail.append q)).strictPath
    rw [cons_strictPath_trans first _ tailLive]
    apply graphArc_trans _ _ (fun s t equal => Subtype.ext (AffineMap.lineMap_injective ℝ pSimple.1 equal))
      ((tail.append q).strictPath_injective tailSimple apart)
    intro w initial remaining
    rw [Path.range_segment] at initial
    rw [range_strictPath,support_append] at remaining
    rcases remaining with inTail | inQ
    · exact Or.inl (pSimple.2.2 w initial inTail)
    · rcases meet w (by rw [support_cons]; exact Or.inl initial) inQ with join | ends
      · exact Or.inl (pSimple.2.2 w initial (join ▸ tail.target_mem_support))
      · exact Or.inr ends

private theorem germ_double {f g : I → Plane} {x ray : Plane} (germ : StraightGerm f x ray)
    (starts : ∀ t s : I, (s : ℝ) = 2 * (t : ℝ) → g t = f s) : StraightGerm g x ray := by
  obtain ⟨ε,k,εpos,kpos,read⟩ := germ
  refine ⟨min ε 1 / 2,2*k,half_pos (lt_min εpos zero_lt_one),by positivity,?_⟩
  intro t near
  have fit : 2 * (t : ℝ) ≤ min ε 1 := by linarith
  let s : I := ⟨2 * (t : ℝ),⟨mul_nonneg (by norm_num) t.property.1,fit.trans (min_le_right _ _)⟩⟩
  rw [starts t s rfl,read s (fit.trans (min_le_left _ _))]
  change x + (k * (2 * (t : ℝ))) • ray = x + ((2*k) * (t : ℝ)) • ray
  congr 2
  ring

/-- Concatenating a segment chain preserves the literal initial ray. -/
theorem strictPath_append_source_germ {U : Set Plane} {x y z ray : Plane}
    (p : Chain U x y) (q : Chain U y z) (pLive : p.length ≠ 0) (qLive : q.length ≠ 0)
    (germ : StraightGerm p.strictPath x ray) : StraightGerm (p.append q).strictPath x ray := by
  cases p with
  | nil => exact (pLive rfl).elim
  | @cons x a y first tail =>
    have tailLive : (tail.append q).length ≠ 0 := by rw [length_append]; omega
    change StraightGerm (Chain.cons first (tail.append q)).strictPath x ray
    rw [cons_strictPath_trans first _ tailLive]
    cases tail with
    | nil a ha =>
      apply germ_double germ
      intro t s read
      have same : PlaneDrawing.halfParameter false s = t := by
        apply Subtype.ext
        change (s : ℝ) / 2 = (t : ℝ)
        linarith
      rw [← same,trans_left_half]
      rfl
    | @cons a b y next tail =>
      obtain ⟨ε,k,εpos,kpos,read⟩ := germ
      refine ⟨min ε (1/2),k,lt_min εpos (by norm_num),kpos,?_⟩
      intro t near
      have formula := read t (near.trans (min_le_left _ _))
      have early := near.trans (min_le_right ε (1/2))
      simpa only [strictPath,Path.trans_apply,dite_eq_left early] using formula

/-- Concatenating a segment chain preserves the literal final ray. -/
theorem strictPath_append_target_germ {U : Set Plane} {x y z ray : Plane}
    (p : Chain U x y) (q : Chain U y z) (qLive : q.length ≠ 0)
    (germ : StraightGerm (q.strictPath ∘ unitInterval.symm) z ray) :
    StraightGerm ((p.append q).strictPath ∘ unitInterval.symm) z ray := by
  induction p with
  | nil => exact germ
  | @cons x a y first tail ih =>
    have tailLive : (tail.append q).length ≠ 0 := by rw [length_append]; omega
    change StraightGerm ((Chain.cons first (tail.append q)).strictPath ∘ unitInterval.symm) z ray
    rw [cons_strictPath_trans first _ tailLive]
    apply germ_double (ih q qLive germ)
    intro t s read
    have same : PlaneDrawing.halfParameter true (unitInterval.symm s) = unitInterval.symm t := by
      apply Subtype.ext
      change (1 + (1-(s : ℝ)))/2 = 1-(t : ℝ)
      linarith
    change ((Path.segment x a).trans (tail.append q).strictPath) (unitInterval.symm t) =
      (tail.append q).strictPath (unitInterval.symm s)
    rw [← same,trans_right_half]

end PlanarHom.Polygonal.Chain

namespace PlanarHom.MultiGraph.PolygonalDrawing

open Set unitInterval PlanarHom.Polygonal PlaneDrawing PlanarityLRRealization Kasteleyn
open scoped Convex

variable {V E : Type} {G : MultiGraph V E} (d : PolygonalDrawing G.subdivide)

def leftChain (e : E) :
    Chain univ (d.drawing.point (.inl (G.src e))) (d.drawing.point (.inr e)) :=
  d.chain (e,false)

def rightChain (e : E) :
    Chain univ (d.drawing.point (.inr e)) (d.drawing.point (.inl (G.dst e))) :=
  d.chain (e,true)

/-- The exact original edge chain formed from its two literal halves. -/
def joinedChain (e : E) :
    Chain univ (d.drawing.point (.inl (G.src e))) (d.drawing.point (.inl (G.dst e))) :=
  (d.leftChain e).append (d.rightChain e)

private alias endsApart := SymPlGH.Bridge.RotationWheel.subdivide_nonloop

private theorem half_support_intersection (e : E) (w : Plane)
    (left : w ∈ (d.chain (e,false)).support) (right : w ∈ (d.chain (e,true)).support) :
    w = d.drawing.point (.inr e) ∨
      (w = d.drawing.point (.inl (G.src e)) ∧
        d.drawing.point (.inl (G.src e)) = d.drawing.point (.inl (G.dst e))) := by
  rw [d.chain_support_eq_curve_range] at left right
  rcases left with ⟨s,rfl⟩
  rcases right with ⟨t,equal⟩
  by_cases start : s = 0
  · rw [start,d.drawing.curve_zero] at equal ⊢
    rcases (d.drawing.curve_eq_point_iff (e,true) t (.inl (G.src e))).mp equal with bad | finish
    · exact (Sum.inr_ne_inl bad.2).elim
    · exact Or.inr ⟨rfl,congrArg d.drawing.point finish.2.symm⟩
  by_cases finish : s = 1
  · rw [finish,d.drawing.curve_one]
    exact Or.inl rfl
  have sInside := inside_of_ne_endpoints start finish
  have tInside : Inside t := by
    apply inside_of_ne_endpoints
    · intro eq
      rw [eq,d.drawing.curve_zero] at equal
      exact d.drawing.interior_avoids _ _ sInside _ equal.symm
    · intro eq
      rw [eq,d.drawing.curve_one] at equal
      exact d.drawing.interior_avoids _ _ sInside _ equal.symm
  have same := (d.drawing.interior_injective _ _ s t sInside tInside equal.symm).1
  cases same

/-- The original edge is simple in its open parameter interval, even
when the original occurrence is a loop. -/
theorem joinedChain_graphArc (e : E) : GraphArc (d.joinedChain e).strictPath := by
  have halfInjective (b : Bool) : Function.Injective (d.chain (e,b)).strictPath := by
    change Function.Injective ((d.chain (e,b)).strictPath.toContinuousMap : I → Plane)
    rw [← d.curve_eq]
    exact d.drawing.curve_injective_of_distinct_ends _ (endsApart _)
  have rightEnds := endpoints_ne_of_path_injective (halfInjective true)
  have RightLive := d.chain_length_ne_zero (e,true)
  exact Chain.append_graphArc _ _ ((d.chain _).simple_of_strictPath_injective (halfInjective false))
    ((d.chain _).simple_of_strictPath_injective (halfInjective true)) RightLive
    (d.half_support_intersection e) rightEnds

private theorem joinedChain_support (e : E) :
    (d.joinedChain e).support = range (d.drawing.curve (e,false)) ∪ range (d.drawing.curve (e,true)) :=
  (Chain.support_append (d.leftChain e) (d.rightChain e)).trans
    (congrArg₂ (· ∪ ·) (d.chain_support_eq_curve_range (e,false)) (d.chain_support_eq_curve_range (e,true)))

/-- The joined chain of `e` has the same range as the curve of `e` in the unsubdivided drawing. -/
theorem joinedChain_range (e : E) :
    range (d.joinedChain e).strictPath = range (d.drawing.unsubdivide.curve e) := by
  change range (d.joinedChain e).strictPath = range (d.drawing.joinedPath e)
  rw [Chain.range_strictPath,d.joinedChain_support,PlaneDrawing.joinedPath,Path.trans_range]
  rfl

/-- Suppress the inserted midpoint vertices along the same polygonal
images and keep the original directions at their ends. -/
def unsubdivide : PolygonalDrawing G := by
  have avoids (e : E) (t : I) (inside : Inside t) (v : V) :
      (d.joinedChain e).strictPath t ≠ d.drawing.point (.inl v) := by
    intro hit
    have inRange : d.drawing.point (.inl v) ∈ range (d.drawing.unsubdivide.curve e) := by
      rw [← d.joinedChain_range]
      exact ⟨t,hit⟩
    obtain ⟨s,atVertex⟩ := inRange
    rcases (d.drawing.unsubdivide.curve_eq_point_iff e s v).mp atVertex with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (d.joinedChain_graphArc e).interior_ne_source inside hit
    · exact (d.joinedChain_graphArc e).interior_ne_target inside hit
  let original : PlaneDrawing G :=
    { point := fun v => d.drawing.point (.inl v)
      point_injective := d.drawing.point_injective.comp Sum.inl_injective
      curve := fun e => (d.joinedChain e).strictPath.toContinuousMap
      curve_zero := fun e => (d.joinedChain e).strictPath.source
      curve_one := fun e => (d.joinedChain e).strictPath.target
      interior_injective := by
        intro e f s t hs ht same
        change (d.joinedChain e).strictPath s = (d.joinedChain f).strictPath t at same
        have existsOld (w : E) (u : I) (inside : Inside u) :
            ∃ v : I, Inside v ∧ d.drawing.unsubdivide.curve w v = (d.joinedChain w).strictPath u := by
          have place : (d.joinedChain w).strictPath u ∈ range (d.drawing.unsubdivide.curve w) := by
            rw [← d.joinedChain_range]
            exact ⟨u,rfl⟩
          obtain ⟨v,read⟩ := place
          refine ⟨v,inside_of_ne_endpoints ?_ ?_,read⟩
          · intro start
            rw [start,d.drawing.unsubdivide.curve_zero] at read
            exact avoids w u inside (G.src w) read.symm
          · intro finish
            rw [finish,d.drawing.unsubdivide.curve_one] at read
            exact avoids w u inside (G.dst w) read.symm
        obtain ⟨u,hu,first⟩ := existsOld e s hs
        obtain ⟨v,hv,last⟩ := existsOld f t ht
        have edges := (d.drawing.unsubdivide.interior_injective e f u v hu hv (first.trans (same.trans last.symm))).1
        subst f
        exact ⟨rfl,(d.joinedChain_graphArc e).interior_injective hs ht same⟩
      interior_avoids := avoids }
  exact ⟨original,d.joinedChain,fun _ => rfl⟩

/-- Unsubdividing keeps the original vertex points. -/
@[simp] theorem unsubdivide_point (v : V) :
    d.unsubdivide.drawing.point v = d.drawing.point (.inl v) := rfl

/-- At either directed old endpoint, the joined polygon follows the
literal ray of the corresponding original half-edge. -/
theorem unsubdivide_straightGerm (a : Dart E) {ray : Plane}
    (germ : StraightGerm (d.drawing.dartPath (subdivideOriginalArm a))
      (d.drawing.point (.inl (G.dartPair a).1)) ray) :
    StraightGerm (d.unsubdivide.drawing.dartPath a)
      (d.unsubdivide.drawing.point (G.dartPair a).1) ray := by
  rcases a with ⟨e,b⟩
  cases b
  · change StraightGerm (d.drawing.curve (e,true) ∘ unitInterval.symm)
      (d.drawing.point (.inl (G.dst e))) ray at germ
    rw [d.curve_eq] at germ
    exact Chain.strictPath_append_target_germ (d.leftChain e) (d.rightChain e)
      (d.chain_length_ne_zero (e,true)) germ
  · change StraightGerm (d.drawing.curve (e,false))
      (d.drawing.point (.inl (G.src e))) ray at germ
    rw [d.curve_eq] at germ
    exact Chain.strictPath_append_source_germ (d.leftChain e) (d.rightChain e)
      (d.chain_length_ne_zero (e,false)) (d.chain_length_ne_zero (e,true)) germ

end PlanarHom.MultiGraph.PolygonalDrawing
