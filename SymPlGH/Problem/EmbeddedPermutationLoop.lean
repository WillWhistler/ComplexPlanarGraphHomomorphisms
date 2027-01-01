module

public import PlanarHom.FinitePermutationCycleWords
public import PlanarHom.PlanarEmbedding
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.ContinuousMap.Interval

/-!
# Trace a literal permutation cycle in a plane drawing

Use one unit interval per directed occurrence and paste consecutive
arcs at their shared vertex. The drawing's interior axioms and the
minimal orbit period give injectivity before the return to the root.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Function unitInterval

variable {A : Type} [Finite A] (P : Equiv.Perm A)

/-- The root of each directed occurrence is its initial vertex. -/
def permutationArrows : MultiGraph A A := ⟨id,P⟩

variable (D : PlaneDrawing (permutationArrows P)) (root : A)

private abbrev period := Function.minimalPeriod P root
private abbrev orbit (i : ℕ) := P^[i] root

private theorem period_pos : 0 < period P root :=
  Function.minimalPeriod_pos_of_mem_periodicPts (P.injective.mem_periodicPts root)

omit [Finite A] in
private theorem orbit_period : orbit P root (period P root) = root :=
  Function.isPeriodicPt_minimalPeriod P root

omit [Finite A] in
private theorem orbit_next (i : ℕ) : P (orbit P root i) = orbit P root (i+1) :=
  (Function.iterate_succ_apply' P i root).symm

private abbrev clip := projIcc (0 : ℝ) 1 zero_le_one

private def trace (t : ℝ) : Plane :=
  if ⌊t⌋₊ < period P root then
    D.curve (orbit P root ⌊t⌋₊) (clip (t-⌊t⌋₊))
  else D.point root

private theorem trace_zero : trace P D root 0 = D.point root := by
  simp only [trace,Nat.floor_zero,period_pos,ite_true,Function.iterate_zero_apply,Nat.cast_zero,sub_zero]
  have zero : clip 0 = 0 := projIcc_eq_zero.mpr le_rfl
  rw [zero]
  exact D.curve_zero root

omit [Finite A] in
private theorem trace_period : trace P D root (period P root : ℝ) = D.point root := by
  simp only [trace,Nat.floor_natCast,lt_irrefl,ite_false]

omit [Finite A] in
private theorem trace_onCell (j : Fin (period P root)) {t : ℝ}
    (inCell : t ∈ Icc (j.val : ℝ) (j.val+1 : ℝ)) :
    trace P D root t = D.curve (orbit P root j.val) (clip (t-j.val)) := by
  have nonnegative : 0 ≤ t := (Nat.cast_nonneg j.val).trans inCell.1
  by_cases early : t < (j.val+1 : ℝ)
  · have atJ : ⌊t⌋₊ = j.val := (Nat.floor_eq_iff nonnegative).mpr ⟨inCell.1,early⟩
    simp only [trace,atJ,j.isLt,ite_true]
  · have endJ : t = (j.val+1 : ℝ) := le_antisymm inCell.2 (le_of_not_gt early)
    have last : clip (t-j.val) = 1 := projIcc_eq_one.mpr (by rw [endJ]; linarith)
    have after : ⌊t⌋₊ = j.val+1 := by
      rw [endJ,← Nat.cast_succ,Nat.floor_natCast]
    rw [last,D.curve_one]
    change trace P D root t = D.point (P (orbit P root j.val))
    rw [orbit_next]
    by_cases more : j.val+1 < period P root
    · have first : clip (t-(j.val+1 : ℕ)) = 0 := projIcc_eq_zero.mpr
        (by rw [endJ,Nat.cast_add,Nat.cast_one]; linarith)
      simp only [trace,after,more,ite_true,first,D.curve_zero]
      rfl
    · have final : j.val+1 = period P root := by have lt := j.isLt; omega
      simp only [trace,after,final,orbit_period,lt_irrefl,ite_false]

private theorem trace_continuous : ContinuousOn (trace P D root) (Icc 0 (period P root : ℝ)) := by
  let cell (j : Fin (period P root)) : Set ℝ := Icc j.val (j.val+1)
  have offLast : ∀ t ∈ Ico 0 (period P root : ℝ), ∃ j, t ∈ cell j := by
    intro t before
    refine ⟨⟨⌊t⌋₊,(Nat.floor_lt before.1).mpr before.2⟩,?_⟩
    exact ⟨Nat.floor_le before.1,(Nat.lt_floor_add_one t).le⟩
  have cover : Icc 0 (period P root : ℝ) ⊆ ⋃ j, cell j := by
    intro t within
    rcases lt_or_eq_of_le within.2 with early | last
    · obtain ⟨j,inCell⟩ := offLast t ⟨within.1,early⟩
      exact Set.mem_iUnion.mpr ⟨j,inCell⟩
    · let j : Fin (period P root) := ⟨period P root-1,by have pos := period_pos P root; omega⟩
      have ends : j.val+1 = period P root := by have pos := period_pos P root; dsimp [j]; omega
      apply Set.mem_iUnion.mpr
      refine ⟨j,?_⟩
      rw [last]
      exact ⟨by exact_mod_cast j.isLt.le,by exact_mod_cast ends.ge⟩
  apply ContinuousOn.mono _ cover
  apply (locallyFinite_of_finite cell).continuousOn_iUnion (fun _ => isClosed_Icc)
  intro j
  have piece : Continuous (fun t : ℝ => D.curve (orbit P root j.val) (clip (t-j.val))) := by
    fun_prop
  exact piece.continuousOn.congr (fun t inCell => trace_onCell P D root j inCell)

omit [Finite A] in
private theorem trace_injOn : InjOn (trace P D root) (Ico 0 (period P root : ℝ)) := by
  intro t ht u hu same
  let j := ⌊t⌋₊
  let k := ⌊u⌋₊
  have hj : j < period P root := (Nat.floor_lt ht.1).mpr ht.2
  have hk : k < period P root := (Nat.floor_lt hu.1).mpr hu.2
  let s : I := ⟨t-j,by exact ⟨sub_nonneg.mpr (Nat.floor_le ht.1),by linarith [Nat.lt_floor_add_one t]⟩⟩
  let v : I := ⟨u-k,by exact ⟨sub_nonneg.mpr (Nat.floor_le hu.1),by linarith [Nat.lt_floor_add_one u]⟩⟩
  have ends : (s : ℝ) < 1 ∧ (v : ℝ) < 1 := by
    change t-(j:ℝ) < 1 ∧ u-(k:ℝ) < 1
    exact ⟨by linarith [Nat.lt_floor_add_one t],by linarith [Nat.lt_floor_add_one u]⟩
  have coeS : clip (t-j) = s := projIcc_of_mem zero_le_one s.property
  have coeV : clip (u-k) = v := projIcc_of_mem zero_le_one v.property
  change trace P D root t = trace P D root u at same
  rw [show trace P D root t = D.curve (orbit P root j) s from by
    rw [trace,ite_eq_left hj,coeS],
    show trace P D root u = D.curve (orbit P root k) v from by
    rw [trace,ite_eq_left hk,coeV]] at same
  have indexes : orbit P root j = orbit P root k → j = k :=
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj hk).mp
  have params : j = k ∧ s = v := by
    by_cases atStart : s = 0
    · rw [atStart,D.curve_zero] at same
      by_cases atOther : v = 0
      · rw [atOther,D.curve_zero] at same
        exact ⟨indexes (D.point_injective same),atStart.trans atOther.symm⟩
      · exact (D.interior_avoids _ _ ⟨lt_of_le_of_ne v.property.1
          (fun h => atOther (Subtype.ext h.symm)),ends.2⟩ _ same.symm).elim
    · have sInside : Inside s := ⟨lt_of_le_of_ne s.property.1 (fun h => atStart (Subtype.ext h.symm)),ends.1⟩
      by_cases atOther : v = 0
      · rw [atOther,D.curve_zero] at same
        exact (D.interior_avoids _ _ sInside _ same).elim
      · have vInside : Inside v := ⟨lt_of_le_of_ne v.property.1 (fun h => atOther (Subtype.ext h.symm)),ends.2⟩
        obtain ⟨eq,equal⟩ := D.interior_injective _ _ _ _ sInside vInside same
        exact ⟨indexes eq,equal⟩
  have equal : t-(j:ℝ) = u-(k:ℝ) := congrArg Subtype.val params.2
  rw [params.1] at equal
  linarith

/-- The actual loop traverses every original occurrence on its own
interval. Its parameter gives the literal old step and within-step time. -/
theorem exists_permutationOrbitLoop_withTimes :
    ∃ f : ℝ → Plane, ContinuousOn f unitInterval ∧ f 0 = f 1 ∧
      InjOn f (Ico 0 1) ∧
      (f '' unitInterval = ⋃ a : {a // P.SameCycle root a}, Set.range (D.curve a.val)) ∧
      ∀ (i : Fin (Function.minimalPeriod P root)) (s : I),
        f (((i.val : ℝ)+(s : ℝ))/(Function.minimalPeriod P root : ℝ)) = D.curve ((P^[i.val]) root) s := by
  let n : ℝ := (period P root : ℕ)
  have positive : 0 < n := Nat.cast_pos.mpr (period_pos P root)
  let f := fun t : ℝ => trace P D root (n*t)
  have bounded (t : ℝ) (ht : t ∈ unitInterval) : n*t ∈ Icc 0 n :=
    ⟨mul_nonneg positive.le ht.1,mul_le_of_le_one_right positive.le ht.2⟩
  have atTime (i : Fin (period P root)) (s : I) :
      f (((i.val : ℝ)+(s : ℝ))/n) = D.curve (orbit P root i.val) s := by
    have time : n * (((i.val : ℝ)+(s : ℝ))/n) = (i.val : ℝ)+(s : ℝ) := by field_simp
    change trace P D root (n * (((i.val : ℝ)+(s : ℝ))/n)) = _
    rw [time,trace_onCell P D root i
      (show (i.val : ℝ)+s ∈ Icc (i.val : ℝ) (i.val+1 : ℝ) from
        ⟨by linarith [s.property.1],by linarith [s.property.2]⟩)]
    have retime : clip ((i.val : ℝ)+s-i.val) = s := by
      rw [add_sub_cancel_left]
      exact projIcc_val zero_le_one s
    rw [retime]
  refine ⟨f,(trace_continuous P D root).comp (continuous_const.mul continuous_id).continuousOn bounded,?_,?_,?_,atTime⟩
  · simp only [f,mul_zero,mul_one,trace_zero,trace_period,n]
  · intro x hx y hy equal
    have inside (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : n*t ∈ Ico 0 n :=
      ⟨mul_nonneg positive.le ht.1,by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 positive⟩
    exact mul_left_cancel₀ positive.ne' (trace_injOn P D root (inside x hx) (inside y hy) equal)
  · ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' := bounded t ht
      rcases lt_or_eq_of_le ht'.2 with early | last
      · let j := ⌊n*t⌋₊
        have h : j < period P root := (Nat.floor_lt ht'.1).mpr early
        have seen : P.SameCycle root (orbit P root j) :=
          ⟨(j:ℤ),by simp only [zpow_natCast,Equiv.Perm.iterate_eq_pow,orbit]⟩
        refine Set.mem_iUnion.mpr ⟨⟨_,seen⟩,clip (n*t-j),?_⟩
        change _ = trace P D root (n*t)
        rw [trace,ite_eq_left h]
      · refine Set.mem_iUnion.mpr ⟨⟨root,Equiv.Perm.SameCycle.rfl⟩,0,?_⟩
        change D.curve root 0 = trace P D root (n*t)
        rw [last,trace_period]
        exact D.curve_zero root
    · intro mem
      obtain ⟨⟨a,seen⟩,s,rfl⟩ := Set.mem_iUnion.mp mem
      have here := (PlanarHom.FinitePermutationCycles.mem_cycleWord P root a).mpr seen
      obtain ⟨j,small,address⟩ := (PlanarHom.FinitePermutationReturnWords.mem_orbitPrefix P (period P root) root a).mp here
      let t : ℝ := ((j : ℝ)+s)/n
      have jBound : (j : ℝ)+1 ≤ n := by
        simpa only [Nat.cast_succ] using
          (Nat.cast_le.mpr (Nat.succ_le_of_lt small) : ((j+1 : ℕ) : ℝ) ≤ n)
      have tRange : t ∈ unitInterval := ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) s.property.1) positive.le,
        (div_le_one₀ positive).mpr ((add_le_add_right s.property.2 _).trans jBound)⟩
      exact ⟨t,tRange,(atTime ⟨j,small⟩ s).trans (congrArg (fun e => D.curve e s) address)⟩

/-- The actual union of the curves in one orbit is the image of a
closed simple loop, with all original occurrences traversed once. -/
theorem exists_permutationOrbitLoop :
    ∃ f : ℝ → Plane, ContinuousOn f unitInterval ∧ f 0 = f 1 ∧
      InjOn f (Ico 0 1) ∧
      f '' unitInterval = ⋃ a : {a // P.SameCycle root a}, Set.range (D.curve a.val) := by
  obtain ⟨f,continuous,closed,simple,range,_⟩ := exists_permutationOrbitLoop_withTimes P D root
  exact ⟨f,continuous,closed,simple,range⟩

end PlanarHom.MultiGraph
