module

public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport

/-!
# Affine and measured parameters of an oriented rim arc

A simple arc avoiding the basepoint occupies one closed interval of
the round traversal. Its literal parameter differs from the affine
subinterval parameter by an endpoint-preserving homeomorphism.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Topology RibbonDrawing PlaneDrawing

private def frontierTraversal (H : Plane ≃ₜ Plane) (base : Circle) :
    C(I,frontier (homeomorphicClosedDisk H)) :=
  ⟨fun t => ⟨roundRimTraversal H base t,roundRimTraversal_on_frontier H base t⟩,
    (roundRimTraversal H base).continuous.subtype_mk _⟩

private theorem frontierTraversal_surjective (H : Plane ≃ₜ Plane) (base : Circle) :
    Function.Surjective (frontierTraversal H base) := by
  intro x
  obtain ⟨t,_,read⟩ := exists_roundRimTraversal_before_end H base x.prop
  exact ⟨t,Subtype.ext read⟩

private def puncturedFrontier (H : Plane ≃ₜ Plane) (base : Circle) :
    Set (frontier (homeomorphicClosedDisk H)) := {frontierTraversal H base 0}ᶜ

private theorem frontierTraversal_inside (H : Plane ≃ₜ Plane) (base : Circle) {t : I}
    (off : frontierTraversal H base t ∈ puncturedFrontier H base) : Inside t := by
  apply inside_of_ne_endpoints
  · intro h
    exact off (mem_singleton_iff.mpr (congrArg (frontierTraversal H base) h))
  · intro h
    apply off
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    change roundRimTraversal H base t = roundRimTraversal H base 0
    rw [h,roundRimTraversal_one,roundRimTraversal_zero]

private def puncturedTraversal (H : Plane ≃ₜ Plane) (base : Circle) :
    ↥((frontierTraversal H base) ⁻¹' puncturedFrontier H base) ≃ₜ puncturedFrontier H base := by
  let f := (puncturedFrontier H base).restrictPreimage (frontierTraversal H base)
  have quotient : IsQuotientMap f :=
    (IsQuotientMap.of_surjective_continuous (frontierTraversal_surjective H base)
      (frontierTraversal H base).continuous).restrictPreimage_isOpen isClosed_singleton.isOpen_compl
  have injective : Function.Injective f := by
    intro t s equal
    apply Subtype.ext
    exact roundRimTraversal_simple H base (frontierTraversal_inside H base t.prop)
      (frontierTraversal_inside H base s.prop) (congrArg (fun v => v.val.val) equal)
  let e := Equiv.ofBijective f ⟨injective,quotient.surjective⟩
  exact
    { toEquiv := e
      continuous_toFun := quotient.continuous
      continuous_invFun := quotient.continuous_iff.mpr (by
        convert continuous_id using 1
        funext t
        exact e.symm_apply_apply t) }

/-- The exact old parameter of a simple rim arc between two named
interior times, with its original orientation. -/
theorem exists_roundRimArc_speed (H : Plane ≃ₜ Plane) (base : Circle) (p : C(I,Plane))
    (simple : Function.Injective p) (onRim : ∀ t, p t ∈ frontier (homeomorphicClosedDisk H))
    (offBase : ∀ t, p t ≠ roundRimTraversal H base 0)
    {a b : I} (ordered : a < b) (first : p 0 = roundRimTraversal H base a)
    (last : p 1 = roundRimTraversal H base b) :
    ∃ speed : I ≃ₜ I, speed 0 = 0 ∧ speed 1 = 1 ∧
      ∀ t : I, p t = roundRimTraversal H base (middleParameter a b ordered.le (speed t)) := by
  let p' (t : I) : puncturedFrontier H base :=
    ⟨⟨p t,onRim t⟩,fun hit => offBase t (congrArg Subtype.val (mem_singleton_iff.mp hit))⟩
  have pCont : Continuous p' := (p.continuous.subtype_mk _).subtype_mk _
  let T := puncturedTraversal H base
  let time (t : I) : I := (T.symm (p' t)).val
  have timeCont : Continuous time := continuous_subtypeVal.comp (T.symm.continuous.comp pCont)
  have read (t : I) : roundRimTraversal H base (time t) = p t :=
    congrArg (fun v => v.val.val) (T.apply_symm_apply (p' t))
  have injected : Function.Injective time := by
    intro t s equal
    exact simple ((read t).symm.trans ((congrArg (roundRimTraversal H base) equal).trans (read s)))
  have timeInside (t : I) : Inside (time t) :=
    frontierTraversal_inside H base (T.symm (p' t)).prop
  have endpoint (t r : I) (eq : p t = roundRimTraversal H base r) : time t = r :=
    roundRimTraversal_simple H base (timeInside t)
      (frontierTraversal_inside H base (by
        intro same
        exact offBase t (eq.trans (congrArg Subtype.val (mem_singleton_iff.mp same)))))
      ((read t).trans eq)
  have start : time 0 = a := endpoint 0 a first
  have finish : time 1 = b := endpoint 1 b last
  have increasing : StrictMono time :=
    timeCont.strictMono_of_inj_boundedOrder (by
      change time 0 ≤ time 1
      rw [start,finish]
      exact ordered.le) injected
  have timeBounds (t : I) : time t ∈ Icc a b :=
    ⟨start ▸ increasing.monotone bot_le,finish ▸ increasing.monotone le_top⟩
  let time' (t : I) : Icc a b := ⟨time t,timeBounds t⟩
  have time'_onto : Function.Surjective time' := by
    intro v
    have between : v.val ∈ Icc (time 0) (time 1) := by rw [start,finish]; exact v.prop
    obtain ⟨t,_,hit⟩ := intermediate_value_Icc zero_le_one timeCont.continuousOn between
    exact ⟨t,Subtype.ext hit⟩
  let timeEquiv := Equiv.ofBijective time'
    ⟨fun _ _ eq => injected (congrArg (fun z : Icc a b => z.val) eq),time'_onto⟩
  have timeEquivCont : Continuous timeEquiv := timeCont.subtype_mk _
  let middle := middleParameter a b ordered.le
  let middle' (t : I) : Icc a b := ⟨middle t,middleParameter_bounds _ _ _ _⟩
  have middle'_injective : Function.Injective middle' := fun _ _ eq =>
    (middleParameter_strictMono a b ordered).injective (congrArg Subtype.val eq)
  have middle'_onto : Function.Surjective middle' := by
    intro v
    obtain ⟨t,ht⟩ := middleParameter_surjective_Icc a b ordered v.prop.1 v.prop.2
    exact ⟨t,Subtype.ext ht⟩
  let middleEquiv := Equiv.ofBijective middle' ⟨middle'_injective,middle'_onto⟩
  have middleEquivCont : Continuous middleEquiv := middle.continuous.subtype_mk _
  let linear := middleEquivCont.homeoOfEquivCompactToT2
  let speed := timeEquivCont.homeoOfEquivCompactToT2.trans linear.symm
  have speedRead (t : I) : middle (speed t) = time t :=
    congrArg Subtype.val (linear.apply_symm_apply (timeEquiv t))
  refine ⟨speed,?_,?_,fun t => (read t).symm.trans
    (congrArg (roundRimTraversal H base) (speedRead t).symm)⟩
  · apply (middleParameter_strictMono a b ordered).injective
    exact (speedRead 0).trans (start.trans (middleParameter_zero a b ordered.le).symm)
  · apply (middleParameter_strictMono a b ordered).injective
    exact (speedRead 1).trans (finish.trans (middleParameter_one a b ordered.le).symm)

end PlanarHom.MultiGraph
