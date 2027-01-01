module

public import SymPlGH.Problem.BasedBodyRim
public import SymPlGH.Problem.Body.BodyMeasuredPortRoster

/-!
# Measure an embedded arc on an original based rim

The inverse of the original traversal away from its starting
point locates the full attached cap. A second read orders the
literal named points of an exposed branch along its chosen path.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval Topology PlaneDrawing

variable {A : Type*} {point : A → Plane} {common rim : Set Plane} {base : Plane} {word : List A}

/-- A cap that misses the based point occupies one interior
interval of the original traversal. Its interior points have
strictly interior parameters in that interval. -/
theorem exists_arc_interval (W : BasedRimWord point common rim base word)
    (P : C(I,Plane)) (simple : Function.Injective P)
    (onRim : range P ⊆ rim) (offBase : base ∉ range P) :
    ∃ u v : I, 0 < u ∧ u < v ∧ v < 1 ∧
      range P = W.path '' Icc u v ∧
      ∀ t : I, Inside t → ∃ s ∈ Ioo u v, W.path s = P t := by
  let traverse : C(I,rim) :=
    ⟨fun t => ⟨W.path t,W.boundary.subset (mem_range_self t)⟩,W.path.continuous.subtype_mk _⟩
  have onto : Function.Surjective traverse := by
    intro x
    obtain ⟨t,hit⟩ := W.boundary.symm.subset x.property
    exact ⟨t,Subtype.ext hit⟩
  let punctured : Set rim := {traverse 0}ᶜ
  let read := punctured.restrictPreimage traverse
  have inside (t : traverse ⁻¹' punctured) : Inside t.val := by
    apply inside_of_ne_endpoints
    · intro first
      exact t.property (mem_singleton_iff.mpr (congrArg traverse first))
    · intro last
      apply t.property
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      change W.path t.val = W.path 0
      rw [last,W.path.target,W.path.source]
  have quotient : IsQuotientMap read :=
    (IsQuotientMap.of_surjective_continuous onto traverse.continuous).restrictPreimage_isOpen
      isClosed_singleton.isOpen_compl
  have arrow : Function.Injective read := by
    intro s t equal
    apply Subtype.ext
    exact W.simple (inside s).2 (inside t).2 (congrArg (fun v => v.val.val) equal)
  let equiv := Equiv.ofBijective read ⟨arrow,quotient.surjective⟩
  let measure : ↥(traverse ⁻¹' punctured) ≃ₜ punctured :=
    { toEquiv := equiv
      continuous_toFun := quotient.continuous
      continuous_invFun := quotient.continuous_iff.mpr (by
        convert continuous_id using 1
        funext t
        exact equiv.symm_apply_apply t) }
  let p (t : I) : punctured :=
    ⟨⟨P t,onRim (mem_range_self t)⟩,fun hit => offBase
      ⟨t,(congrArg Subtype.val (mem_singleton_iff.mp hit)).trans W.path.source⟩⟩
  have contP : Continuous p := (P.continuous.subtype_mk _).subtype_mk _
  let time (t : I) := (measure.symm (p t)).val
  have cont : Continuous time := continuous_subtypeVal.comp (measure.symm.continuous.comp contP)
  have atTime (t : I) : W.path (time t) = P t :=
    congrArg (fun q => q.val.val) (measure.apply_symm_apply (p t))
  have eachInside (t : I) : Inside (time t) := inside (measure.symm (p t))
  have inj : Function.Injective time := by
    intro s t same
    exact simple ((atTime s).symm.trans ((congrArg W.path same).trans (atTime t)))
  have rangeFrom {u v : I} (rangeTime : range time = Icc u v) :
      range P = W.path '' Icc u v := by
    rw [← rangeTime,← range_comp]
    exact congrArg Set.range (funext fun t => (atTime t).symm)
  rcases cont.strictMono_of_inj_boundedOrder' inj with asc | desc
  · have ordering : time 0 < time 1 := asc zero_lt_one
    have rangeTime : range time = Icc (time 0) (time 1) := by
      apply subset_antisymm
      · rintro _ ⟨t,rfl⟩
        exact ⟨asc.monotone bot_le,asc.monotone le_top⟩
      · intro s live
        obtain ⟨t,_,read⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one) cont.continuousOn live
        exact ⟨t,read⟩
    exact ⟨_,_,(eachInside 0).1,ordering,(eachInside 1).2,rangeFrom rangeTime,
      fun t inner => ⟨time t,⟨asc inner.1,asc inner.2⟩,atTime t⟩⟩
  · have ordering : time 1 < time 0 := desc zero_lt_one
    have rangeTime : range time = Icc (time 1) (time 0) := by
      apply subset_antisymm
      · rintro _ ⟨t,rfl⟩
        exact ⟨desc.antitone le_top,desc.antitone bot_le⟩
      · intro s live
        obtain ⟨t,_,read⟩ := intermediate_value_Icc' (show (0 : I) ≤ 1 from zero_le_one) cont.continuousOn live
        exact ⟨t,read⟩
    exact ⟨_,_,(eachInside 1).1,ordering,(eachInside 0).2,rangeFrom rangeTime,
      fun t inner => ⟨time t,⟨desc inner.2,desc inner.1⟩,atTime t⟩⟩

end PlanarHom.MultiGraph.BasedRimWord

namespace PlanarHom.MultiGraph.OrderedRedexBoundaryArc

open Set unitInterval CirclePoleChart PlaneDrawing

/-- An exact finite set of named points on an oriented arc has
its order in the actual traversal of that arc. -/
theorem exists_of_finite_name_image {A : Type*} [DecidableEq A] {p q : Plane}
    {point : A → Plane} {common : Set Plane} (P : Path p q) (simple : Function.Injective P)
    (names : Finset A) (pointInj : Set.InjOn point (names : Set A))
    (exactImage : range P ∩ common = point '' (names : Set A))
    (offStart : p ∉ common) (offFinish : q ∉ common) :
    ∃ (word : List A) (arc : OrderedRedexBoundaryArc common (point ∘ word.get) p q),
      word.Nodup ∧ (∀ a, a ∈ word ↔ a ∈ names) ∧ arc.path = P := by
  classical
  have present (a : names) : point a.val ∈ range P ∩ common :=
    exactImage.symm.subset ⟨a.val,a.property,rfl⟩
  let time (a : names) : I := (present a).1.choose
  have atTime (a : names) : P (time a) = point a.val := (present a).1.choose_spec
  let key (a : A) : ℝ := if h : a ∈ names then time ⟨a,h⟩ else 0
  have keyEq {a : A} (h : a ∈ names) : key a = (time ⟨a,h⟩ : ℝ) := by simp [key,h]
  have unique : Set.InjOn key (names : Set A) := by
    intro a ha b hb same
    have atSameTime : time ⟨a,ha⟩ = time ⟨b,hb⟩ :=
      Subtype.ext ((keyEq ha).symm.trans (same.trans (keyEq hb)))
    exact pointInj ha hb ((atTime _).symm.trans ((congrArg P atSameTime).trans (atTime _)))
  obtain ⟨word,nodup,ordered,exactNames⟩ := exists_strict_heightWord names key unique
  let port (i : Fin word.length) : names := ⟨word.get i,(exactNames _).mp (List.get_mem _ _)⟩
  let address (i : Fin word.length) := time (port i)
  refine ⟨word,⟨P,simple,address,?_,?_,fun i => atTime (port i),?_⟩,nodup,exactNames,rfl⟩
  · intro i
    apply inside_of_ne_endpoints
    · intro eq
      have equals : p = point (port i).val :=
        P.source.symm.trans ((congrArg P eq.symm).trans (atTime _))
      exact offStart (equals.symm ▸ (present (port i)).2)
    · intro eq
      have equals : q = point (port i).val :=
        P.target.symm.trans ((congrArg P eq.symm).trans (atTime _))
      exact offFinish (equals.symm ▸ (present (port i)).2)
  · intro i j before
    have keys := List.pairwise_iff_getElem.mp ordered _ _ i.isLt j.isLt before
    change key (port i).val < key (port j).val at keys
    rw [keyEq (port i).property,keyEq (port j).property] at keys
    exact keys
  · rw [exactImage,range_comp]
    congr 1
    ext a
    exact (exactNames a).symm.trans List.mem_iff_get

end PlanarHom.MultiGraph.OrderedRedexBoundaryArc
