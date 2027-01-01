module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The winding of a plane homeomorphism at a point

Normalize the image of a positively traversed circle about the
image of its centre. Translating the centre and changing the
positive radius give a homotopy of the normalized circle maps.
-/

public section
noncomputable section

namespace PlanarHom.PlaneOrientation

open Set unitInterval Metric
open scoped «Real»

private abbrev Angle := AddCircle (2 * Real.pi)

private instance positivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def angleOfCircle : Circle ≃ₜ Angle := AddCircle.homeomorphCircle'.symm

private theorem angleOfCircle_one : angleOfCircle 1 = 0 := by
  apply (AddCircle.homeomorphCircle').injective
  rw [show AddCircle.homeomorphCircle' (angleOfCircle 1) = 1 from
      (AddCircle.homeomorphCircle').apply_symm_apply 1]
  change (1 : Circle) = AddCircle.homeomorphCircle' ((0 : ℝ) : Angle)
  rw [AddCircle.homeomorphCircle'_apply_mk, Circle.exp_zero]

private def basing (p : C(I,Circle)) (loop : p 1 = p 0) : Path (0 : Angle) 0 where
  toFun t := angleOfCircle (p t / p 0)
  continuous_toFun := angleOfCircle.continuous.comp (p.continuous.div' continuous_const)
  source' := by rw [div_self', angleOfCircle_one]
  target' := by rw [loop, div_self', angleOfCircle_one]

/-- The winding of a marked circular loop, based by dividing out
its initial point. -/
def circleWinding (p : C(I,Circle)) (loop : p 1 = p 0) : ℤ :=
  AddCircle.windingNumber (.of (.mk (basing p loop)))

/-- Winding is unchanged in a continuous family of loops even
when the initial point moves. -/
theorem circleWinding_eq_of_family (p q : C(I,Circle)) (pLoop : p 1 = p 0) (qLoop : q 1 = q 0)
    (F : C(I × I,Circle)) (start : ∀ t, F (0,t) = p t) (finish : ∀ t, F (1,t) = q t)
    (ends : ∀ t, F (t,1) = F (t,0)) :
    circleWinding p pLoop = circleWinding q qLoop := by
  let H : Path.Homotopy (basing p pLoop) (basing q qLoop) := {
    toFun st := angleOfCircle (F st / F (st.1,0))
    continuous_toFun := angleOfCircle.continuous.comp
      (F.continuous.div' (F.continuous.comp (continuous_fst.prodMk continuous_const)))
    map_zero_left := fun t => by simp [start, basing]
    map_one_left := fun t => by simp [finish, basing]
    prop' := by
      intro s t ht
      rcases ht with zero | one
      · rw [show t = 0 from zero]
        change angleOfCircle (F (s,0) / F (s,0)) = angleOfCircle (p 0 / p 0)
        rw [div_self', div_self']
      · rw [show t = 1 from one]
        change angleOfCircle (F (s,1) / F (s,0)) = angleOfCircle (p 1 / p 0)
        rw [ends, pLoop, div_self', div_self'] }
  have related : Path.Homotopic (basing p pLoop) (basing q qLoop) := ⟨H⟩
  exact congrArg (fun g : Path.Homotopic.Quotient (0 : Angle) 0 =>
    AddCircle.windingNumber (.of g)) (Quotient.sound related)

private theorem exists_circleWinding_lift (p : C(I,Circle)) (loop : p 1 = p 0) :
    ∃ g : C(I,ℝ), g 0 = 0 ∧
      g 1 = (circleWinding p loop : ℝ) * (2 * Real.pi) ∧
      ∀ t, Circle.exp (g t) = p t / p 0 := by
  let q := basing p loop
  have based : q.toContinuousMap 0 = ((0 : ℝ) : Angle) := q.source
  let cover := (AddCircle.isAddQuotientCoveringMap_coe (2 * Real.pi)).isCoveringMap
  obtain ⟨g, read, start⟩ := cover.exists_path_lifts q.toContinuousMap 0 based
  have index := AddCircle.windingNumber_eq_div q g read
  change (circleWinding p loop : ℝ) = (g 1 - g 0) / (2 * Real.pi) at index
  rw [start,sub_zero] at index
  refine ⟨g,start,((eq_div_iff positivePeriod.out.ne').mp index).symm,?_⟩
  intro t
  have readAt : ((g t : ℝ) : Angle) = angleOfCircle (p t / p 0) := congrFun read t
  calc
    Circle.exp (g t) = AddCircle.homeomorphCircle' ((g t : ℝ) : Angle) :=
      (AddCircle.homeomorphCircle'_apply_mk _).symm
    _ = p t / p 0 := by
      rw [readAt]
      exact AddCircle.homeomorphCircle'.apply_symm_apply _

/-- A positive winding loop which meets its base direction
only at its ends orders all directions met at a unique time.
The real lift keeps the original period and the exact ray read. -/
theorem exists_orderedAngles_of_winding_one (p : C(I,Circle)) (loop : p 1 = p 0)
    (turns : circleWinding p loop = 1) (off : ∀ t : I, t ∈ Ioo (0 : I) 1 → p t ≠ p 0) :
    ∃ a : C(I,ℝ), a 0 = 0 ∧ a 1 = 2 * Real.pi ∧
      (∀ t, Circle.exp (a t) = p t / p 0) ∧
      (∀ t : I, t ∈ Ioo (0 : I) 1 → 0 < a t ∧ a t < 2 * Real.pi) ∧
      ∀ s t : I, t ∈ Ioo (0 : I) 1 → s < t → (∀ u, p u = p t → u = t) → a s < a t := by
  obtain ⟨a,start,last,read⟩ := exists_circleWinding_lift p loop
  have finish : a 1 = 2 * Real.pi := by simpa only [turns,Int.cast_one,one_mul] using last
  have period := positivePeriod.out
  have baseRay (t : I) (h : a t = 0 ∨ a t = 2 * Real.pi) : p t = p 0 := by
    apply div_eq_one.mp
    rw [← read t]
    rcases h with zero | full
    · rw [zero,Circle.exp_zero]
    · rw [full,Circle.exp_two_pi]
  have bounds (t : I) (live : t ∈ Ioo (0 : I) 1) : 0 < a t ∧ a t < 2 * Real.pi := by
    constructor
    · by_contra! tooLow
      have target : (0 : ℝ) ∈ Icc (a t) (a 1) := ⟨tooLow,finish.symm ▸ period.le⟩
      obtain ⟨u,hu,zero⟩ := (intermediate_value_Icc (show t ≤ (1 : I) from le_top)
        a.continuous.continuousOn) target
      have uPos : (0 : I) < u := (show (0 : I) < t from live.1).trans_le hu.1
      have uShort : u < 1 := lt_of_le_of_ne hu.2 (fun eq => period.ne' (finish.symm.trans (eq ▸ zero)))
      exact off u ⟨uPos,uShort⟩ (baseRay u (Or.inl zero))
    · by_contra! tooHigh
      have target : (2 * Real.pi) ∈ Icc (a 0) (a t) := ⟨start.symm ▸ period.le,tooHigh⟩
      obtain ⟨u,hu,full⟩ := (intermediate_value_Icc (show (0 : I) ≤ t from bot_le)
        a.continuous.continuousOn) target
      have uPos : (0 : I) < u := lt_of_le_of_ne hu.1 (fun eq => period.ne'
        (full.symm.trans (eq.symm ▸ start)))
      have uShort : u < 1 := hu.2.trans_lt (show t < (1 : I) from live.2)
      exact off u ⟨uPos,uShort⟩ (baseRay u (Or.inr full))
  refine ⟨a,start,finish,read,bounds,?_⟩
  intro s t live earlier unique
  by_contra! reversed
  have target : a t ∈ Icc (a 0) (a s) := ⟨start.symm ▸ (bounds t live).1.le,reversed⟩
  obtain ⟨u,hu,same⟩ := (intermediate_value_Icc (show (0 : I) ≤ s from bot_le)
    a.continuous.continuousOn) target
  have baseSame : p u / p 0 = p t / p 0 := (read u).symm.trans ((congrArg Circle.exp same).trans (read t))
  have sameRay : p u = p t := by
    simpa [div_eq_mul_inv] using congrArg (fun x : Circle => x * p 0) baseSame
  exact (hu.2.trans_lt earlier).ne (unique u sameRay)

private def unitDirection {X : Type*} [TopologicalSpace X] (z : C(X,ℂ))
    (away : ∀ x, z x ≠ 0) : C(X,Circle) :=
  ⟨fun x => ⟨z x / (‖z x‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (away x))])⟩,
    continuous_induced_rng.mpr (z.continuous.div (Complex.continuous_ofReal.comp z.continuous.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (away x))))⟩

private theorem unitDirection_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {z : C(X,ℂ)} {w : C(Y,ℂ)} {za : ∀ x, z x ≠ 0} {wa : ∀ y, w y ≠ 0}
    {x : X} {y : Y} (same : z x = w y) :
    unitDirection z za x = unitDirection w wa y := by
  apply Circle.ext
  change z x / (‖z x‖ : ℂ) = w y / (‖w y‖ : ℂ)
  rw [same]

private def turn (t : I) : Circle := Circle.exp (2 * Real.pi * (t : ℝ))

private theorem turn_zero : turn 0 = 1 := by simp [turn]

private theorem turn_one : turn 1 = 1 := by simp [turn]

private def standardCircle : C(I,Circle) :=
  ⟨turn, Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)⟩

private theorem standardCircle_winding :
    circleWinding standardCircle (turn_one.trans turn_zero.symm) = 1 := by
  have base : basing standardCircle (turn_one.trans turn_zero.symm) =
      AddCircle.zsmulLoop (2 * Real.pi) 0 1 := by
    ext t
    change angleOfCircle (turn t / turn 0) = _
    rw [turn_zero,div_one]
    apply AddCircle.homeomorphCircle'.injective
    change AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm (turn t)) = _
    rw [Homeomorph.apply_symm_apply, AddCircle.zsmulLoop_apply, one_zsmul,
      show ((0 : ℝ) : Angle) = 0 from rfl, add_zero,
      AddCircle.homeomorphCircle'_apply_mk]
    unfold turn
    rw [mul_comm (2 * Real.pi)]
  change AddCircle.windingNumber (.of (.mk (basing standardCircle _))) = 1
  rw [base]
  exact AddCircle.windingNumber_zsmulLoop 0 1

private def orbit (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) : C(I,ℂ) :=
  ⟨fun t => f (x + (r : ℂ) * (turn t : ℂ)) - f x, by
    apply (f.continuous.comp _).sub continuous_const
    exact continuous_const.add (continuous_const.mul
      (continuous_subtypeVal.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtypeVal))))⟩

private theorem orbit_ne (f : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (positive : 0 < r) (t : I) :
    orbit f x r t ≠ 0 := by
  intro zero
  have same : x + (r : ℂ) * (turn t : ℂ) = x := f.injective (sub_eq_zero.mp zero)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr positive.ne') (turn t).coe_ne_zero (add_eq_left.mp same)

/-- The directions traversed by the image of a small positive circle,
as seen from the image of its centre. -/
def mappedCircle (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r) : C(I,Circle) :=
  unitDirection (orbit f x r) (orbit_ne f x positive)

/-- Read the direction of each point at its original circle time. -/
theorem mappedCircle_coe (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r) (t : I) :
    let z := f (x + (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)) - f x
    (mappedCircle f x r positive t : ℂ) = z / (‖z‖ : ℂ) := by
  unfold mappedCircle unitDirection orbit turn
  rfl

/-- The mapped circle is a closed loop. -/
theorem mappedCircle_ends (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r) :
    mappedCircle f x r positive 1 = mappedCircle f x r positive 0 := by
  apply unitDirection_congr
  change f (x+(r : ℂ)*(turn 1 : ℂ))-f x = f (x+(r : ℂ)*(turn 0 : ℂ))-f x
  rw [turn_one,turn_zero]

/-- Read a homeomorphism's orientation at any centre and positive radius. -/
@[expose] def windingAt (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r) : ℤ :=
  circleWinding (mappedCircle f x r positive) (mappedCircle_ends f x r positive)

/-- The centre and positive radius do not change the winding. -/
theorem windingAt_eq (f : ℂ ≃ₜ ℂ) (x y : ℂ) {r s : ℝ} (pr : 0 < r) (ps : 0 < s) :
    windingAt f x r pr = windingAt f y s ps := by
  let centre (t : I) := (1-(t : ℝ)) • x + (t : ℝ) • y
  let radius (t : I) := (1-(t : ℝ))*r+(t : ℝ)*s
  have pos (t : I) : 0 < radius t := by
    have hn : 0 ≤ (t : ℝ) := nonneg t
    have hle : (t : ℝ) ≤ 1 := le_one t
    rcases eq_or_lt_of_le hn with zero | live
    · simp [radius,← zero,pr]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hle) pr.le) (mul_pos live ps)
  let family : C(I × I,ℂ) := ⟨fun st => orbit f (centre st.1) (radius st.1) st.2, by
    change Continuous (fun st : I × I =>
      f (centre st.1 + (radius st.1 : ℂ) * (turn st.2 : ℂ)) - f (centre st.1))
    have c : Continuous centre := by unfold centre; fun_prop
    have d : Continuous radius := by unfold radius; fun_prop
    have w : Continuous (fun t : I => (turn t : ℂ)) := continuous_subtypeVal.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal))
    have w₂ : Continuous (fun st : I × I => (turn st.2 : ℂ)) := w.comp continuous_snd
    fun_prop⟩
  let F := unitDirection family (fun st => orbit_ne f (centre st.1) (pos st.1) st.2)
  apply circleWinding_eq_of_family _ _ _ _ F
  · intro t
    apply unitDirection_congr
    change orbit f (centre 0) (radius 0) t = orbit f x r t
    have c : centre 0 = x := by simp [centre]
    have d : radius 0 = r := by simp [radius]
    rw [c,d]
  · intro t
    apply unitDirection_congr
    change orbit f (centre 1) (radius 1) t = orbit f y s t
    have c : centre 1 = y := by simp [centre]
    have d : radius 1 = s := by simp [radius]
    rw [c,d]
  · intro t
    exact mappedCircle_ends f (centre t) (radius t) (pos t)

/-- Fixing a ball gives positive winding, which is then the read
at every centre and positive radius. -/
theorem windingAt_eq_one_of_fixed_ball (f : ℂ ≃ₜ ℂ) (x y : ℂ) {r s : ℝ}
    (pr : 0 < r) (ps : 0 < s) (fixed : EqOn f id (closedBall y s)) :
    windingAt f x r pr = 1 := by
  rw [windingAt_eq f x y pr ps]
  have imageCircle (t : I) : mappedCircle f y s ps t = turn t := by
    have onCircle : y + (s : ℂ) * (turn t : ℂ) ∈ closedBall y s := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ps]
    have onCentre : y ∈ closedBall y s := mem_closedBall_self ps.le
    have on_orbit : orbit f y s t = (s : ℂ) * (turn t : ℂ) := by
      change f (y + (s : ℂ) * (turn t : ℂ)) - f y = _
      rw [fixed onCircle, fixed onCentre, id_eq, id_eq, add_sub_cancel_left]
    apply Circle.ext
    change (orbit f y s t) / (‖orbit f y s t‖ : ℂ) = (turn t : ℂ)
    rw [on_orbit, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ps]
    field_simp [Complex.ofReal_ne_zero.mpr ps.ne']
  have exactCircle : mappedCircle f y s ps = standardCircle := ContinuousMap.ext imageCircle
  unfold windingAt
  have winding (p : C(I,Circle)) (loop : p 1 = p 0) (eq : p = standardCircle) :
      circleWinding p loop = 1 := by
    subst p
    exact standardCircle_winding
  exact winding _ _ exactCircle

/-- Any homeomorphism fixed outside a bounded set has positive
winding at every centre. -/
theorem windingAt_eq_one_of_fixed_off_bounded (f : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (bounded : Bornology.IsBounded K) (fixed : EqOn f id Kᶜ)
    (x : ℂ) {r : ℝ} (positive : 0 < r) : windingAt f x r positive = 1 := by
  obtain ⟨R, fits⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).mp bounded
  let s := max R 0 + 2
  let y : ℂ := (s : ℂ)
  have geZero : 0 ≤ s := by dsimp [s]; positivity
  have normY : ‖y‖ = s := by
    rw [show y = (s : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg geZero]
  have off : closedBall y 1 ⊆ Kᶜ := by
    intro z near inK
    have normZ : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using fits inK
    have distYZ : dist y z ≤ 1 := by simpa only [mem_closedBall, dist_comm] using near
    have t := (dist_triangle y z 0).trans (add_le_add distYZ (by simpa only [dist_zero_right] using normZ))
    rw [dist_zero_right, normY] at t
    have large : R ≤ max R 0 := le_max_left _ _
    dsimp [s] at t
    linarith
  exact windingAt_eq_one_of_fixed_ball f x y positive (by norm_num : (0 : ℝ) < 1) (fixed.mono off)

private def circlePointMap (F : C(Circle,Circle)) (η : Circle) : C(Angle,Angle) :=
  ⟨fun a => angleOfCircle (F (η * angleOfCircle.symm a) / F η), by
    apply angleOfCircle.continuous.comp
    apply (F.continuous.comp _).div' continuous_const
    exact continuous_const.mul angleOfCircle.symm.continuous⟩

private theorem circlePointMap_zero (F : C(Circle,Circle)) (η : Circle) : circlePointMap F η 0 = 0 := by
  have orig : angleOfCircle.symm (0 : Angle) = 1 :=
    (congrArg angleOfCircle.symm angleOfCircle_one).symm.trans (angleOfCircle.symm_apply_apply 1)
  change angleOfCircle (F (η * angleOfCircle.symm 0) / F η) = 0
  rw [orig,mul_one,div_self',angleOfCircle_one]

private theorem circlePointMap_loop (F : C(Circle,Circle)) (p : C(I,Circle)) (loops : p 1 = p 0) :
    FundamentalGroup.mapOfEq (circlePointMap F (p 0)) (circlePointMap_zero F (p 0))
      (.of (.mk (basing p loops))) =
    .of (.mk (basing (F.comp p) (congrArg F loops))) := by
  rw [FundamentalGroup.mapOfEq_apply]
  congr 1
  change (⟦((basing p loops).map (circlePointMap F (p 0)).continuous).cast
    (circlePointMap_zero F (p 0)).symm (circlePointMap_zero F (p 0)).symm⟧ :
      Path.Homotopic.Quotient (0 : Angle) 0) = _
  congr 1
  ext t
  change angleOfCircle (F (p 0 * angleOfCircle.symm (angleOfCircle (p t / p 0))) / F (p 0)) =
    angleOfCircle (F (p t) / F (p 0))
  rw [angleOfCircle.symm_apply_apply,mul_div_cancel]

private def rotatedStandard (η : Circle) : C(I,Circle) :=
  ⟨fun t => η * turn t, continuous_const.mul standardCircle.continuous⟩

private theorem rotatedStandard_loop (η : Circle) : rotatedStandard η 1 = rotatedStandard η 0 := by
  change η * turn 1 = η * turn 0
  rw [turn_one,turn_zero]

private theorem rotatedStandard_start (η : Circle) : rotatedStandard η 0 = η := by
  change η * turn 0 = η
  rw [turn_zero,mul_one]

private theorem rotatedStandard_winding (η : Circle) :
    circleWinding (rotatedStandard η) (rotatedStandard_loop η) = 1 := by
  have same : basing (rotatedStandard η) (rotatedStandard_loop η) =
      basing standardCircle (turn_one.trans turn_zero.symm) := by
    ext t
    simp only [basing,rotatedStandard_start]
    change angleOfCircle (η * turn t / η) = angleOfCircle (turn t / turn 0)
    rw [turn_zero,div_one,mul_div_cancel_left]
  unfold circleWinding
  rw [same]
  exact standardCircle_winding

private theorem circleWinding_rotatedStandard (F : C(Circle,Circle)) (η : Circle) :
    circleWinding (F.comp (rotatedStandard η)) (congrArg F (rotatedStandard_loop η)) =
    circleWinding (F.comp standardCircle) (congrArg F (turn_one.trans turn_zero.symm)) := by
  obtain ⟨θ, read⟩ := Circle.exp_surjective η
  let family : C(I × I,Circle) := ⟨fun st => F (Circle.exp ((st.1 : ℝ) * θ) * turn st.2),
    F.continuous.comp ((Circle.exp.continuous.comp ((continuous_subtypeVal.comp
      continuous_fst).mul continuous_const)).mul (standardCircle.continuous.comp continuous_snd))⟩
  symm
  apply circleWinding_eq_of_family _ _ _ _ family
  · intro t
    change F (Circle.exp ((0 : ℝ) * θ) * turn t) = F (turn t)
    rw [zero_mul,Circle.exp_zero,one_mul]
  · intro t
    change F (Circle.exp ((1 : ℝ) * θ) * turn t) = F (η * turn t)
    rw [one_mul,read]
  · intro s
    change F (Circle.exp ((s : ℝ) * θ) * turn 1) = F (Circle.exp ((s : ℝ) * θ) * turn 0)
    rw [turn_one,turn_zero]

private theorem circleWinding_map (F : C(Circle,Circle)) (p : C(I,Circle)) (loops : p 1 = p 0) :
    circleWinding (F.comp p) (congrArg F loops) =
      circleWinding p loops *
        circleWinding (F.comp standardCircle) (congrArg F (turn_one.trans turn_zero.symm)) := by
  let η := p 0
  let w := AddCircle.windingNumberIso (0 : Angle)
  let shift := FundamentalGroup.mapOfEq (circlePointMap F η) (circlePointMap_zero F η)
  let T : Multiplicative ℤ →* Multiplicative ℤ := w.toMonoidHom.comp (shift.comp w.symm.toMonoidHom)
  have scalar (z : ℤ) : (T (Multiplicative.ofAdd z)).toAdd = z * (T (Multiplicative.ofAdd 1)).toAdd := by
    have power : Multiplicative.ofAdd z = (Multiplicative.ofAdd (1 : ℤ)) ^ z := by
      change Multiplicative.ofAdd z = Multiplicative.ofAdd (z • (1 : ℤ))
      simp
    rw [power,map_zpow]
    exact zsmul_eq_mul ((T (Multiplicative.ofAdd 1)).toAdd) z
  have evaluation (q : C(I,Circle)) (loop : q 1 = q 0) (start : q 0 = η) :
      (T (Multiplicative.ofAdd (circleWinding q loop))).toAdd =
      circleWinding (F.comp q) (congrArg F loop) := by
    unfold T
    change (w (shift (w.symm (w (.of (.mk (basing q loop))))))).toAdd = _
    rw [w.symm_apply_apply]
    dsimp only [shift]
    rw [← start,circlePointMap_loop]
    rfl
  have basisImage := evaluation (rotatedStandard η) (rotatedStandard_loop η) (rotatedStandard_start η)
  rw [rotatedStandard_winding,circleWinding_rotatedStandard] at basisImage
  rw [← evaluation p loops rfl,scalar,basisImage]

private def directionMap (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r) : C(Circle,Circle) :=
  unitDirection ⟨fun z : Circle => f (x + (r : ℂ) * (z : ℂ)) - f x,
    by fun_prop⟩ (fun z hit => mul_ne_zero (Complex.ofReal_ne_zero.mpr positive.ne') z.coe_ne_zero
      (add_eq_left.mp (f.injective (sub_eq_zero.mp hit))))

private theorem windingAt_eq_directionMap (f : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (positive : 0 < r) :
    windingAt f x r positive =
    circleWinding ((directionMap f x r positive).comp standardCircle) (congrArg (directionMap f x r positive) (turn_one.trans turn_zero.symm)) := by
  unfold windingAt
  rfl

/-- Winding multiplies under composition of plane homeomorphisms.
The image of a small source circle can be radially shortened
around the first image centre before applying the second map. -/
theorem windingAt_trans (f g : ℂ ≃ₜ ℂ) (x : ℂ) {r s : ℝ} (pr : 0 < r) (ps : 0 < s) :
    windingAt (f.trans g) x r pr = windingAt f x r pr * windingAt g (f x) s ps := by
  let p := mappedCircle f x r pr
  let ends := mappedCircle_ends f x r pr
  let P := directionMap g (f x) s ps
  let u := orbit f x r
  let a (t : I) := ‖u t‖
  have pos (t : I) : 0 < a t := norm_pos_iff.mpr (orbit_ne f x pr t)
  let radius (st : I × I) := (1-(st.1 : ℝ)) * a st.2 + (st.1 : ℝ) * s
  have radiusPos (st : I × I) : 0 < radius st := by
    by_cases zero : (st.1 : ℝ) = 0
    · simpa [radius,zero] using pos st.2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (le_one st.1)) (pos st.2).le)
        (mul_pos (lt_of_le_of_ne (nonneg st.1) (Ne.symm zero)) ps)
  let v : C(I × I,ℂ) := ⟨fun st => g (f x + (radius st : ℂ) * (p st.2 : ℂ)) - g (f x), by
    have R : Continuous radius := by unfold radius a; fun_prop
    exact (g.continuous.comp (continuous_const.add ((Complex.continuous_ofReal.comp R).mul
      (continuous_subtypeVal.comp (p.continuous.comp continuous_snd))))).sub continuous_const⟩
  let family := unitDirection v (fun st hit => mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (radiusPos st).ne') (p st.2).coe_ne_zero
    (add_eq_left.mp (g.injective (sub_eq_zero.mp hit))))
  have radial (t : I) : (a t : ℂ) * (p t : ℂ) = u t := by
    change (a t : ℂ) * (u t / (a t : ℂ)) = u t
    field_simp [Complex.ofReal_ne_zero.mpr (pos t).ne']
  have compare : windingAt (f.trans g) x r pr = circleWinding (P.comp p) (congrArg P ends) := by
    unfold windingAt
    apply circleWinding_eq_of_family _ _ _ _ family
    · intro t
      apply unitDirection_congr
      show g (f x + (radius (0,t) : ℂ) * (p t : ℂ)) - g (f x) = orbit (f.trans g) x r t
      have read : radius (0,t) = a t := by simp [radius]
      rw [read,radial]
      change g (f x + (f (x + (r : ℂ) * (turn t : ℂ)) - f x)) - g (f x) = _
      rw [add_sub_cancel]
      rfl
    · intro t
      apply Circle.ext
      let w := g (f x + (s : ℂ) * (p t : ℂ)) - g (f x)
      have read : radius (1,t) = s := by simp [radius]
      have value : v (1,t) = w := by
        change g (f x + (radius (1,t) : ℂ) * (p t : ℂ)) - g (f x) = w
        rw [read]
      change v (1,t) / (‖v (1,t)‖ : ℂ) = w / (‖w‖ : ℂ)
      rw [value]
    · intro t
      apply unitDirection_congr
      have same : u 1 = u 0 := by
        change f (x + (r : ℂ) * (turn 1 : ℂ)) - f x = f (x + (r : ℂ) * (turn 0 : ℂ)) - f x
        rw [turn_one,turn_zero]
      have sameRad : radius (t,1) = radius (t,0) := by
        dsimp only [radius,a]
        rw [same]
      show g (f x + (radius (t,1) : ℂ) * (p 1 : ℂ)) - g (f x) =
        g (f x + (radius (t,0) : ℂ) * (p 0 : ℂ)) - g (f x)
      have sameDir : p 1 = p 0 := ends
      rw [sameRad,sameDir]
  rw [compare,circleWinding_map,← windingAt_eq_directionMap g (f x) ps]
  rfl

/-- A plane homeomorphism has positive or negative winding.
The winding of its inverse has the same sign. -/
theorem windingAt_eq_one_or_neg_one (f : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (pr : 0 < r) :
    windingAt f x r pr = 1 ∨ windingAt f x r pr = -1 := by
  have inverse := windingAt_trans f f.symm x pr pr
  have exactId : f.trans f.symm = Homeomorph.refl ℂ := Homeomorph.self_trans_symm f
  have idOne : windingAt (Homeomorph.refl ℂ) x r pr = 1 :=
    windingAt_eq_one_of_fixed_ball _ _ x pr pr (fun _ _ => rfl)
  rw [exactId,idOne] at inverse
  exact Int.eq_one_or_neg_one_of_mul_eq_one inverse.symm

private def reverseCircle : C(I,Circle) :=
  ⟨fun t => (turn t)⁻¹, standardCircle.continuous.inv⟩

private theorem reverseCircle_loop : reverseCircle 1 = reverseCircle 0 :=
  congrArg Inv.inv (turn_one.trans turn_zero.symm)

private theorem reverseCircle_winding : circleWinding reverseCircle reverseCircle_loop = -1 := by
  have path : basing reverseCircle reverseCircle_loop = AddCircle.zsmulLoop (2 * Real.pi) 0 (-1) := by
    ext t
    change angleOfCircle ((turn t)⁻¹ / (turn 0)⁻¹) = _
    rw [turn_zero,inv_one,div_one]
    apply AddCircle.homeomorphCircle'.injective
    change AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm ((turn t)⁻¹)) = _
    rw [Homeomorph.apply_symm_apply,AddCircle.zsmulLoop_apply,neg_one_zsmul,
      show ((0 : ℝ) : Angle) = 0 from rfl,add_zero,← AddCircle.coe_neg,AddCircle.homeomorphCircle'_apply_mk]
    unfold turn
    rw [← Circle.exp_neg,mul_comm (2 * Real.pi)]
  unfold circleWinding
  rw [path]
  exact AddCircle.windingNumber_zsmulLoop 0 (-1)

/-- Reflection across the real axis has negative winding. -/
theorem windingAt_conj (x : ℂ) {r : ℝ} (pr : 0 < r) :
    windingAt Complex.conjCLE.toHomeomorph x r pr = -1 := by
  rw [windingAt_eq _ x 0 pr (zero_lt_one : (0 : ℝ) < 1)]
  have loop : mappedCircle Complex.conjCLE.toHomeomorph 0 1 zero_lt_one = reverseCircle := by
    apply ContinuousMap.ext
    intro t
    apply Circle.ext
    rw [mappedCircle_coe]
    change (Complex.conjCLE ((0 : ℂ) + ((1 : ℝ) : ℂ) * (turn t : ℂ)) - Complex.conjCLE 0) /
      (‖Complex.conjCLE ((0 : ℂ) + ((1 : ℝ) : ℂ) * (turn t : ℂ)) - Complex.conjCLE 0‖ : ℂ) =
      ((turn t)⁻¹ : Circle)
    simp only [Complex.ofReal_one,one_mul,zero_add,map_zero,sub_zero,Complex.conjCLE_apply,
      Complex.norm_conj,Circle.norm_coe,div_one]
    exact (Circle.coe_inv_eq_conj (turn t)).symm
  unfold windingAt
  have exactWinding (p : C(I,Circle)) (ends : p 1 = p 0) (same : p = reverseCircle) :
      circleWinding p ends = -1 := by
    subst p
    exact reverseCircle_winding
  exact exactWinding _ _ loop

private theorem unitDirection_of_scaled {X : Type*} [TopologicalSpace X] (z : C(X,ℂ))
    (away : ∀ x, z x ≠ 0) (t : X) (d : Circle) {a : ℝ} (pos : 0 < a)
    (read : z t = (a : ℂ) * (d : ℂ)) : unitDirection z away t = d := by
  apply Circle.ext
  change z t / (‖z t‖ : ℂ) = (d : ℂ)
  rw [read,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  field_simp [Complex.ofReal_ne_zero.mpr pos.ne']

/-- When a homeomorphism's centred image of one circle keeps
each source ray, it has positive winding. The radius may vary
around the image. -/
theorem windingAt_eq_one_of_radial (F : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (pos : 0 < r)
    (read : ∀ t : I, ∃ a : ℝ, 0 < a ∧
      F (x + (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)) - F x =
        (a : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)) :
    windingAt F x r pos = 1 := by
  have imageCircle : mappedCircle F x r pos = standardCircle := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨a,positive,whereT⟩ := read t
    exact unitDirection_of_scaled (orbit F x r) (orbit_ne F x pos) t (turn t) positive whereT
  unfold windingAt
  have one (p : C(I,Circle)) (loop : p 1 = p 0) (same : p = standardCircle) :
      circleWinding p loop = 1 := by
    subst p
    exact standardCircle_winding
  exact one _ _ imageCircle

/-- Complex translation, nonzero scaling and rotation have
positive orientation, using the ordinary angular starting ray. -/
theorem windingAt_eq_one_of_complexAffine (F : ℂ ≃ₜ ℂ) {a b : ℂ} (aLive : a ≠ 0)
    (read : ∀ z, F z = a*z+b) (x : ℂ) {r : ℝ} (pos : 0 < r) : windingAt F x r pos = 1 := by
  let η := unitDirection (ContinuousMap.const Unit a) (fun _ => aLive) ()
  have direction : (η : ℂ) = a / (‖a‖ : ℂ) := rfl
  have out : mappedCircle F x r pos = rotatedStandard η := by
    apply ContinuousMap.ext
    intro t
    have aPos : 0 < ‖a‖ := norm_pos_iff.mpr aLive
    apply unitDirection_of_scaled (orbit F x r) (orbit_ne F x pos) t (η * turn t) (mul_pos aPos pos)
    change F (x + (r : ℂ) * (turn t : ℂ)) - F x = ((‖a‖*r : ℝ) : ℂ) * (↑(η * turn t) : ℂ)
    rw [read,read,Circle.coe_mul,direction,Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr aPos.ne']
    ring
  unfold windingAt
  have one (p : C(I,Circle)) (loop : p 1 = p 0) (same : p = rotatedStandard η) :
      circleWinding p loop = 1 := by
    subst p
    exact rotatedStandard_winding η
  exact one _ _ out

end PlanarHom.PlaneOrientation
