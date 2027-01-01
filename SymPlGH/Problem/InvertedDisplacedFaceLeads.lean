module

public import SymPlGH.Problem.Measured.MeasuredDisplacedFaceAccess
public import SymPlGH.Problem.UnboundedFaceChoice

/-!
# Invert the measured contours and all their original corner leads

An interior point of a nominated radial lead has a small clear ball.
A transverse nudge in that ball avoids its own lead as well. The
whole source and the open leads then lie in the common unbounded
component of the transported contours.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval
open scoped Classical

variable {V E W F A : Type} {G : MultiGraph V E} {B : MultiGraph W F}
    (D : PlaneDrawing G) (rim : PlaneDrawing B)
variable {source target : A → Plane} (lead : ∀ a, Path (source a) (target a))

private theorem beforeLead_inComponent (a : A) (start : source a ∉ rim.support)
    (clear : ∀ t, Inside t → lead a t ∉ rim.support) (t : I) (before : t < 1) :
    lead a t ∈ connectedComponentIn rim.supportᶜ (source a) := by
  let trace := lead a '' Iio (1 : I)
  have connected : IsPreconnected trace := isPreconnected_Iio.image _ (lead a).continuous.continuousOn
  have base : source a ∈ trace := ⟨0,by norm_num,(lead a).source⟩
  have safe : trace ⊆ rim.supportᶜ := by
    rintro _ ⟨u,early,rfl⟩
    by_cases eq : u = 0
    · simpa only [eq,Path.source,mem_compl_iff] using start
    · exact clear _ (inside_of_ne_endpoints eq (fun h => early.ne (congrArg Subtype.val h)))
  exact (connected.subset_connectedComponentIn base safe) ⟨t,before,rfl⟩

private theorem exists_transverse_toLead
    (a : A) (affine : ∀ t : I, lead a t = source a + (t : ℝ) • (target a-source a))
    (time : I) {δ : ℝ} (positive : 0 < δ) :
    ∃ p ∈ Metric.ball (lead a time) δ, p ∉ range (lead a) := by
  let direction := target a-source a
  let centre := lead a time
  by_cases vertical : direction.1 = 0
  · let p := centre + (δ/2,0)
    have near : p ∈ Metric.ball centre δ := by
      rw [Metric.mem_ball,dist_eq_norm]
      change ‖centre + (δ/2,0) - centre‖ < δ
      rw [add_sub_cancel_left,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (half_pos positive),abs_zero,
        max_eq_left (half_pos positive).le]
      exact half_lt_self positive
    refine ⟨p,near,?_⟩
    rintro ⟨t,hit⟩
    have first := congrArg Prod.fst hit
    change (lead a t).1 = (lead a time).1 + δ/2 at first
    rw [affine t,affine time] at first
    change (source a).1 + (t : ℝ)*direction.1 = (source a).1 + (time : ℝ)*direction.1 + δ/2 at first
    rw [vertical] at first
    linarith
  · let p := centre + (0,δ/2)
    have near : p ∈ Metric.ball centre δ := by
      rw [Metric.mem_ball,dist_eq_norm]
      change ‖centre + (0,δ/2) - centre‖ < δ
      rw [add_sub_cancel_left,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (half_pos positive),abs_zero,
        max_eq_right (half_pos positive).le]
      exact half_lt_self positive
    refine ⟨p,near,?_⟩
    rintro ⟨t,hit⟩
    have first := congrArg Prod.fst hit
    change (lead a t).1 = (lead a time).1 + 0 at first
    rw [affine t,affine time] at first
    change (source a).1 + (t : ℝ)*direction.1 = (source a).1 + (time : ℝ)*direction.1 + 0 at first
    rw [add_zero] at first
    have same : t = time := Subtype.ext (mul_right_cancel₀ vertical (add_left_cancel first))
    have last := congrArg Prod.snd hit
    change (lead a t).2 = (lead a time).2 + δ/2 at last
    rw [same] at last
    linarith

variable [Finite V] [Finite E] [Finite W] [Finite F] [Finite A]

/-- A small transverse nudge of the indicated measured corner lead
is a pole shared by the old graph, all contours and all lead paths. -/
theorem exists_inversionPole_atLead (root : A)
    (inOld : ∀ a, source a ∈ D.support) (apart : Disjoint rim.support D.support)
    (clear : ∀ a t, Inside t → lead a t ∉ (D.support ∪ rim.support))
    (separate : Pairwise (fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)))
    (affine : ∀ t : I, lead root t = source root + (t : ℝ) • (target root-source root)) :
    ∃ pole ∉ D.support, pole ∉ rim.support ∧ (∀ a t, lead a t ≠ pole) ∧
      pole ∈ connectedComponentIn rim.supportᶜ (source root) := by
  let excluded := D.support ∪ rim.support ∪ ⋃ a : {a : A // a ≠ root}, range (lead a.val)
  let pivot := lead root half
  have offBoth : pivot ∉ D.support ∪ rim.support := clear root half half_inside
  have offOther (a : A) (different : a ≠ root) : pivot ∉ range (lead a) := by
    rintro ⟨t,hit⟩
    by_cases start : t = 0
    · rw [start,Path.source] at hit
      exact offBoth (Or.inl (hit ▸ inOld a))
    · have pos : (0 : I) < t := lt_of_le_of_ne bot_le (Ne.symm start)
      exact Set.disjoint_left.mp (separate different)
        ⟨t,⟨pos,le_top⟩,hit⟩ ⟨half,⟨half_inside.1,le_top⟩,rfl⟩
  have offExcluded : pivot ∉ excluded := by
    rintro (bad | other)
    · exact offBoth bad
    · obtain ⟨a,hit⟩ := mem_iUnion.mp other
      exact offOther a.val a.prop hit
  have closed : IsClosed excluded :=
    (D.isCompact_support.union rim.isCompact_support |>.union
      (isCompact_iUnion fun (a : {a : A // a ≠ root}) => isCompact_range (lead a.val).continuous)).isClosed
  obtain ⟨δ,positive,ball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl pivot offExcluded
  obtain ⟨pole,inBall,avoidsRoot⟩ := exists_transverse_toLead lead root affine half positive
  have poleOff := ball inBall
  have oldOff : pole ∉ D.support := fun h => poleOff (Or.inl (Or.inl h))
  have rimOff : pole ∉ rim.support := fun h => poleOff (Or.inl (Or.inr h))
  have leadsOff (a : A) (t : I) : lead a t ≠ pole := by
    intro same
    by_cases eq : a = root
    · subst a
      exact avoidsRoot ⟨t,same⟩
    · exact poleOff (Or.inr (mem_iUnion.mpr ⟨⟨a,eq⟩,t,same⟩))
  have start : source root ∉ rim.support := fun hit => Set.disjoint_left.mp apart hit (inOld root)
  have atPivot := beforeLead_inComponent rim lead root start (fun t inside hit => clear root t inside (Or.inr hit))
    half half_inside.2
  have inComponent := Metric.isPreconnected_ball.subset_connectedComponentIn
    (Metric.mem_ball_self positive)
    (show Metric.ball pivot δ ⊆ rim.supportᶜ from fun _ h hit => ball h (Or.inl (Or.inr hit))) inBall
  change pole ∈ connectedComponentIn rim.supportᶜ (lead root half) at inComponent
  rw [← connectedComponentIn_eq atPivot] at inComponent
  exact ⟨pole,oldOff,rimOff,leadsOff,inComponent⟩

/-- The same original leads, numbered source and contours after inversion.
The unbounded component contains all open leads and the whole source. -/
theorem exists_invertedLeadExterior (root : A)
    (inOld : ∀ a, source a ∈ D.support) (apart : Disjoint rim.support D.support)
    (connected : IsPreconnected D.support)
    (clear : ∀ a t, Inside t → lead a t ∉ (D.support ∪ rim.support))
    (simple : ∀ a, Function.Injective (lead a))
    (separate : Pairwise (fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)))
    (affine : ∀ t : I, lead root t = source root + (t : ℝ) • (target root-source root)) :
    ∃ (pole : Plane) (safeOld : pole ∉ D.support) (safeRim : pole ∉ rim.support),
      let fresh := D.invertAbout pole safeOld
      let outline := rim.invertAbout pole safeRim
      let transport := radialInversion pole
      ∃ (paths : ∀ a, Path (transport (source a)) (transport (target a))) (U : Set Plane),
        IsPreconnected U ∧ ¬ Bornology.IsBounded U ∧ Disjoint U outline.support ∧ fresh.support ⊆ U ∧
        (∀ a t, paths a t = transport (lead a t)) ∧ (∀ a t, t < 1 → paths a t ∈ U) ∧
        (∀ a t, Inside t → paths a t ∉ fresh.support) ∧ (∀ a, Function.Injective (paths a)) ∧
        Pairwise (fun a b => Disjoint (paths a '' Ioc (0 : I) 1) (paths b '' Ioc (0 : I) 1)) := by
  obtain ⟨pole,safeOld,safeRim,safeLead,poleLocated⟩ :=
    D.exists_inversionPole_atLead rim lead root inOld apart clear separate affine
  let transport := radialInversion pole
  let fresh := D.invertAbout pole safeOld
  let outline := rim.invertAbout pole safeRim
  obtain ⟨site,safe,unbounded,read⟩ := rim.invertAbout_unboundedFace pole safeRim
  let U := connectedComponentIn outline.supportᶜ site
  let previous := connectedComponentIn rim.supportᶜ pole
  let paths (a : A) : Path (transport (source a)) (transport (target a)) :=
    { toFun := transport ∘ lead a
      continuous_toFun := (radialInversion_continuousOff pole).comp_continuous
        (lead a).continuous (safeLead a)
      source' := congrArg transport (lead a).source
      target' := congrArg transport (lead a).target }
  have oldIn : D.support ⊆ previous := by
    have off : D.support ⊆ rim.supportᶜ := fun _ h hit => Set.disjoint_left.mp apart hit h
    have previousRead : connectedComponentIn rim.supportᶜ (source root) = previous :=
      connectedComponentIn_eq poleLocated
    rw [← previousRead]
    exact connected.subset_connectedComponentIn (inOld root) off
  have lands {p : Plane} (inRegion : p ∈ previous) (notPole : p ≠ pole) : transport p ∈ U :=
    (read.subset ⟨p,⟨inRegion,notPole⟩,rfl⟩).1
  refine ⟨pole,safeOld,safeRim,paths,U,isPreconnected_connectedComponentIn,unbounded,?_,?_,
    fun _ _ => rfl,?_,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr (fun _ hU hRim => connectedComponentIn_subset _ _ hU hRim)
  · change fresh.support ⊆ U
    rw [D.invertAbout_support]
    rintro _ ⟨p,atOld,rfl⟩
    exact lands (oldIn atOld) (fun eq => safeOld (eq ▸ atOld))
  · intro a t early
    have base := oldIn (inOld a)
    have before := beforeLead_inComponent rim lead a
      (fun hit => Set.disjoint_left.mp apart hit (inOld a))
      (fun u live hit => clear a u live (Or.inr hit)) t early
    rw [← connectedComponentIn_eq base] at before
    exact lands before (safeLead a t)
  · intro a t inside hit
    exact (D.invertAbout_not_mem_iff pole safeOld (lead a t)).mpr
      (fun h => clear a t inside (Or.inl h)) hit
  · intro a
    exact (radialInversion_involutive pole).injective.comp (simple a)
  · intro a b different
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,same⟩
    exact Set.disjoint_left.mp (separate different) ⟨s,hs,rfl⟩
      ⟨t,ht,(radialInversion_involutive pole).injective same⟩

end PlanarHom.MultiGraph.PlaneDrawing

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization Set unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G} (M : MeasuredPlaneDrawing R)

abbrev displaced := alternatingBoundaryStep (R.rotation * reversePerm E)

/-- The original measured source and every displaced contour are
transported together at the nominated original corner. -/
theorem exists_displacedFaceExterior (d : PolygonalDrawing G) (same : d.drawing = M.drawing)
    (forward : ∀ v, (M.row v).Forward) (connected : IsPreconnected M.drawing.support)
    (root : Dart E) :
    ∃ (pole : Plane) (safe : pole ∉ M.drawing.support)
      (A : PlaneDrawing (permutationArrows (displaced (R := R)))),
      let fresh := M.drawing.invertAbout pole safe
      let arrive (a : Dart E) := fresh.point (G.dartPair ((reversePerm E) a)).1
      ∃ (lead : ∀ a, Path (arrive a) (A.curve (a,true) PlaneDrawing.half)) (U : Set Plane),
        IsPreconnected U ∧ ¬ Bornology.IsBounded U ∧ Disjoint U A.support ∧ fresh.support ⊆ U ∧
        (∀ a t, t < 1 → lead a t ∈ U) ∧
        (∀ a t, Inside t → lead a t ∉ fresh.support) ∧ (∀ a, Function.Injective (lead a)) ∧
        Pairwise (fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)) := by
  obtain ⟨A,off,lead,clear,simple,separate,affine⟩ := M.exists_displacedFaceBoundary_withAccessAndAffine d same forward
  obtain ⟨pole,safe,notRim,paths,U,pre,unbounded,noRim,oldIn,_,leadIn,leadOff,pathSimple,pathSeparate⟩ :=
    M.drawing.exists_invertedLeadExterior A lead root (fun a => Or.inl ⟨_,rfl⟩) off connected clear simple separate (affine root)
  exact ⟨pole,safe,A.invertAbout pole notRim,paths,U,pre,unbounded,noRim,oldIn,leadIn,leadOff,pathSimple,pathSeparate⟩

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
