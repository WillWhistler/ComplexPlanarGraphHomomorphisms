module

public import SymPlGH.Problem.Arc.ArcSweepHalfWindow
public import SymPlGH.Problem.ClosedDiskFirstExit
public import PlanarHom.RadialPottsAssemblyRibbonMiddle

/-!
# Match one measured cap branch to a vertical initial segment

A cap branch in one open half-plane has an original first
exit from a smaller square. Its prefix can be matched to a
path with the same endpoint and an exactly vertical start.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric unitInterval RibbonDrawing

private def bentPoint (e : Plane) (t : I) : Plane :=
  (max (2*(t : ℝ)-1) 0 * e.1, (t : ℝ)*e.2)

private theorem bentPoint_source (e : Plane) : bentPoint e 0 = 0 := by
  norm_num [bentPoint]

private theorem bentPoint_target (e : Plane) : bentPoint e 1 = e := by
  norm_num [bentPoint]

private theorem bentPoint_simple {e : Plane} (live : e.2 ≠ 0) :
    Function.Injective (bentPoint e) := by
  intro t u same
  exact Subtype.ext (mul_right_cancel₀ live (congrArg Prod.snd same))

private theorem bentPoint_norm_lt {e : Plane} (exit : ‖e‖ = 1) (t : I) (inside : Inside t) :
    ‖bentPoint e t‖ < 1 := by
  have xBound : |e.1| ≤ 1 := (le_max_left _ _).trans_eq
    (by simpa only [Prod.norm_def,Real.norm_eq_abs] using exit)
  have yBound : |e.2| ≤ 1 := (le_max_right _ _).trans_eq
    (by simpa only [Prod.norm_def,Real.norm_eq_abs] using exit)
  have wNonneg : 0 ≤ max (2*(t : ℝ)-1) 0 := le_max_right _ _
  have tLt : (t : ℝ) < 1 := inside.2
  have wLt : max (2*(t : ℝ)-1) 0 < 1 := max_lt (by linarith) zero_lt_one
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  change |max (2*(t : ℝ)-1) 0 * e.1| < 1 ∧ |(t : ℝ)*e.2| < 1
  rw [abs_mul,abs_mul,abs_of_nonneg wNonneg,abs_of_nonneg t.prop.1]
  exact ⟨(mul_le_of_le_one_right wNonneg xBound).trans_lt wLt,
    (mul_le_of_le_one_right t.prop.1 yBound).trans_lt tLt⟩

private theorem half_interior_of_norm {H : Plane ≃ₜ Plane} {b : Bool} {z : Plane}
    (within : ‖z‖ < 1) (sign : if b then 0 < z.2 else z.2 < 0) :
    H z ∈ interior (homeomorphicClosedDisk (halfChart H b)) := by
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at within
  apply (mem_halfChart_interior H b z).mpr
  refine ⟨within.1,?_⟩
  have bound := abs_lt.mp within.2
  cases b
  · exact ⟨bound.1,sign⟩
  · exact ⟨sign,bound.2⟩

private theorem half_not_interior_of_norm {H : Plane ≃ₜ Plane} {b : Bool} {z : Plane}
    (exit : ‖z‖ = 1) : H z ∉ interior (homeomorphicClosedDisk (halfChart H b)) := by
  intro live
  obtain ⟨across,up⟩ := (mem_halfChart_interior H b z).mp live
  have high : |z.2| < 1 := by
    apply abs_lt.mpr
    cases b
    · exact ⟨up.1,up.2.trans zero_lt_one⟩
    · exact ⟨(neg_lt_zero.mpr zero_lt_one).trans up.1,up.2⟩
  have room : max |z.1| |z.2| < 1 := max_lt across high
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at exit
  linarith

private theorem last_mem_closedHalf {H : Plane ≃ₜ Plane} {b : Bool} {q : Plane}
    (F : I → Plane) (cont : Continuous F)
    (target : F 1 = q) (within : ∀ t : I, Inside t → F t ∈ interior (homeomorphicClosedDisk (halfChart H b))) :
    q ∈ homeomorphicClosedDisk (halfChart H b) := by
  have closed := (homeomorphicClosedDisk_isCompact (halfChart H b)).isClosed
  have closedPre := closed.preimage cont
  have interval : Ioo (0 : I) 1 ⊆ F ⁻¹' homeomorphicClosedDisk (halfChart H b) :=
    fun t on => show F t ∈ _ from interior_subset (within t on)
  have memClosure : (1 : I) ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  exact target ▸ closure_minimal interval closedPre memClosure

/-- An original branch prefix runs from the marked point to a
literal first exit from the square. The replacement runs to
that same exit, with a vertical germ along its original side. -/
structure HalfWindowBranch (H : Plane ≃ₜ Plane) (b : Bool) (P : C(I,Plane)) where
  time : I
  timeInside : Inside time
  original : Path (H 0) (P time)
  replacement : Path (H 0) (P time)
  originalRange : range original = P '' Icc 0 time
  startOn : H 0 ∈ frontier (homeomorphicClosedDisk (halfChart H b))
  endOn : P time ∈ frontier (homeomorphicClosedDisk (halfChart H b))
  originalSimple : Function.Injective original
  replacementSimple : Function.Injective replacement
  originalProper : ∀ t : I, Inside t → original t ∈ interior (homeomorphicClosedDisk (halfChart H b))
  replacementProper : ∀ t : I, Inside t → replacement t ∈ interior (homeomorphicClosedDisk (halfChart H b))
  verticalRadius : ℝ
  verticalRadius_pos : 0 < verticalRadius
  verticalRead : ∀ z : Plane, |z.2| ≤ verticalRadius → (H z ∈ range replacement ↔
    z.1 = 0 ∧ if b then 0 ≤ z.2 else z.2 ≤ 0)

/-- Construct the matched prefix by cutting the original branch
at its first contact with the square. -/
theorem exists_halfWindowBranch (H : Plane ≃ₜ Plane) (b : Bool) (P : C(I,Plane))
    (start : P 0 = H 0) (simple : Function.Injective P)
    (signed : ∀ t : I, 0 < t → if b then 0 < (H.symm (P t)).2 else (H.symm (P t)).2 < 0)
    (out : P 1 ∉ H '' closedBall (0 : Plane) 1) : Nonempty (HalfWindowBranch H b P) := by
  have first : P 0 ∈ H '' ball (0 : Plane) 1 := ⟨0,mem_ball_self zero_lt_one,start.symm⟩
  obtain ⟨u,live,uOn,before⟩ := exists_closedDisk_firstExit H 1 P first out
  let v := H.symm (P u)
  have rim : ‖v‖ = 1 := by
    obtain ⟨z,hz,eq⟩ := uOn
    have same : v = z := (congrArg H.symm eq).symm.trans (H.symm_apply_apply z)
    rw [same]
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using hz
  have vSign := signed u live.1
  have nonzero : v.2 ≠ 0 := by
    cases b
    · exact vSign.ne
    · exact vSign.ne'
  let param := middleParameter 0 u bot_le
  have strong : StrictMono param := middleParameter_strictMono _ _ live.1
  let old : Path (H 0) (P u) := {
    toContinuousMap := P.comp param
    source' := by change P (param 0) = H 0; rw [show param 0 = 0 from middleParameter_zero _ _ _, start]
    target' := by change P (param 1) = P u; rw [show param 1 = u from middleParameter_one _ _ _] }
  let new : Path (H 0) (P u) := {
    toFun := fun t => H (bentPoint v t)
    continuous_toFun := H.continuous.comp (by unfold bentPoint; fun_prop)
    source' := by rw [bentPoint_source]
    target' := by rw [bentPoint_target,H.apply_symm_apply] }
  have oldProper (t : I) (inside : Inside t) :
      old t ∈ interior (homeomorphicClosedDisk (halfChart H b)) := by
    have left := strong (show (0 : I) < t from inside.1)
    have right := strong (show t < (1 : I) from inside.2)
    rw [show param 0 = 0 from middleParameter_zero _ _ _] at left
    rw [show param 1 = u from middleParameter_one _ _ _] at right
    obtain ⟨z,hz,equal⟩ := before _ right
    have bound : ‖z‖ < 1 := by simpa only [mem_ball,dist_eq_norm,sub_zero] using hz
    have sgn := signed _ left
    rw [← equal,H.symm_apply_apply] at sgn
    exact equal ▸ half_interior_of_norm (H := H) (b := b) bound sgn
  have newProper (t : I) (inside : Inside t) :
      new t ∈ interior (homeomorphicClosedDisk (halfChart H b)) := by
    apply half_interior_of_norm (b := b) (bentPoint_norm_lt rim t inside)
    have timePos : (0 : ℝ) < t := inside.1
    cases b
    · exact mul_neg_of_pos_of_neg timePos vSign
    · exact mul_pos timePos vSign
  have lastClosed := last_mem_closedHalf old old.continuous old.target oldProper
  have lastOn : P u ∈ frontier (homeomorphicClosedDisk (halfChart H b)) :=
    ⟨subset_closure lastClosed,fun there => half_not_interior_of_norm (b := b) rim ((H.apply_symm_apply (P u)).symm ▸ there)⟩
  have rangeOld : range old = P '' Icc 0 u := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨param t,middleParameter_bounds _ _ bot_le t,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨s,read⟩ := middleParameter_surjective_Icc 0 u live.1 ht.1 ht.2
      exact ⟨s,congrArg P read⟩
  have vertical (z : Plane) (near : |z.2| ≤ |v.2|/2) :
      H z ∈ range new ↔ z.1 = 0 ∧ if b then 0 ≤ z.2 else z.2 ≤ 0 := by
    constructor
    · rintro ⟨t,seen⟩
      have read : bentPoint v t = z := H.injective seen
      have second : (t : ℝ)*v.2 = z.2 := congrArg Prod.snd read
      have bound : (t : ℝ) ≤ 1/2 := by
        rw [← second,abs_mul,abs_of_nonneg t.prop.1] at near
        exact le_of_mul_le_mul_right (by linarith) (abs_pos.mpr nonzero)
      refine ⟨?_,?_⟩
      · rw [← read]
        change max (2*(t : ℝ)-1) 0 * v.1 = 0
        rw [max_eq_right (by linarith),zero_mul]
      · rw [← second]
        cases b
        · exact mul_nonpos_of_nonneg_of_nonpos t.prop.1 vSign.le
        · exact mul_nonneg t.prop.1 vSign.le
    · rintro ⟨setX,setSign⟩
      have nonneg : 0 ≤ z.2/v.2 := by
        cases b
        · exact div_nonneg_of_nonpos setSign vSign.le
        · exact div_nonneg setSign vSign.le
      have leHalf : z.2/v.2 ≤ 1/2 := by
        have bound : |z.2/v.2| ≤ 1/2 := by
          rw [abs_div,div_le_iff₀ (abs_pos.mpr nonzero)]
          linarith
        rwa [abs_of_nonneg nonneg] at bound
      let t : I := ⟨z.2/v.2,nonneg,leHalf.trans (by norm_num)⟩
      refine ⟨t,congrArg H (Prod.ext ?_ ?_)⟩
      · change max (2*(z.2/v.2)-1) 0 * v.1 = z.1
        rw [max_eq_right (by linarith),zero_mul,setX]
      · change z.2/v.2*v.2 = z.2
        field_simp
  exact ⟨⟨u,live,old,new,rangeOld,halfChart_wire_on_rim H b (by norm_num),lastOn,
    simple.comp strong.injective,H.injective.comp (bentPoint_simple nonzero),
    oldProper,newProper,|v.2|/2,half_pos (abs_pos.mpr nonzero),vertical⟩⟩

end PlanarHom.MultiGraph.ArcSweepFinger
