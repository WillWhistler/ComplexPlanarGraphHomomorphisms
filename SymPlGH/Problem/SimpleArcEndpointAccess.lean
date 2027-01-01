module

public import SymPlGH.Problem.AntipodalCrosscutAccess
public import SymPlGH.Problem.ClosedDiskFirstExit
public import SymPlGH.Problem.ProperVertexStar
public import SymPlGH.Problem.SimpleArcSquareLift
public import PlanarHom.RadialPottsAssemblyRibbonMiddle

/-!
# Continuous endpoint access to an arbitrary simple arc

The two signs of its square-root lift give a proper crosscut.
An access arc on one of the cut's sides projects injectively back
to the original plane. Its initial part can be chosen arbitrarily
close to the named endpoint.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval RibbonDrawing

/-- An endpoint of a simple arc has a simple complementary access arc
contained in any prescribed open neighbourhood of that endpoint. -/
theorem exists_simpleArc_endpointAccess {p q : Plane} (arc : Path p q)
    (simple : Function.Injective arc) {U : Set Plane} (openU : IsOpen U) (inU : p ∈ U) :
    ∃ access : C(I,Plane), access 0 = p ∧ Function.Injective access ∧
      range access ⊆ U ∧ ∀ t : I, 0 < t → access t ∉ range arc := by
  let coords := Complex.equivRealProdCLM
  let centred : C(I,ℂ) :=
    ⟨fun t => coords.symm (arc t - p),coords.symm.continuous.comp (arc.continuous.sub continuous_const)⟩
  have atOrigin : centred 0 = 0 := by
    change coords.symm (arc 0-p) = 0
    rw [arc.source,sub_self,map_zero]
  have off (t : I) (live : 0 < t) : centred t ≠ 0 := by
    intro hit
    change coords.symm (arc t-p) = 0 at hit
    have zero : coords.symm (arc t-p) = coords.symm 0 := hit.trans (coords.symm.map_zero).symm
    exact (ne_of_gt live) (simple ((sub_eq_zero.mp (coords.symm.injective zero)).trans arc.source.symm))
  obtain ⟨lift,start,squared⟩ := exists_pathSquareRoot centred atOrigin off
  let β : C(I,Plane) := ⟨fun t => coords (lift t),coords.continuous.comp lift.continuous⟩
  let project (x : Plane) := p + coords ((coords.symm x)^2)
  have projectCont : Continuous project := by dsimp [project]; fun_prop
  have projectZero : project 0 = p := by simp [project]
  have projectNeg (x : Plane) : project (-x) = project x := by simp [project]
  have projectKey {x y : Plane} (h : project x = project y) : x = y ∨ x = -y := by
    have same : (coords.symm x)^2 = (coords.symm y)^2 := coords.injective (add_left_cancel h)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp same).imp (fun eq => coords.symm.injective eq)
      (fun read => coords.symm.injective (read.trans (coords.symm.map_neg _).symm))
  have projectRead (t : I) : project (β t) = arc t := by
    change p + coords ((coords.symm (coords (lift t)))^2) = arc t
    rw [coords.symm_apply_apply,squared]
    change p + coords (coords.symm (arc t-p)) = arc t
    rw [coords.apply_symm_apply,add_sub_cancel]
  have βzero : β 0 = 0 := by
    change coords (lift 0) = 0
    rw [start,map_zero]
  have βsimple : Function.Injective β := by
    intro s t read
    apply simple
    rw [← projectRead s,← projectRead t,read]
  have βlive (t : I) (live : 0 < t) : β t ≠ 0 :=
    fun zero => (ne_of_gt live) (βsimple (zero.trans βzero.symm))
  have βOpposite {s t : I} (read : β s = -β t) : s = 0 ∧ t = 0 := by
    have same : s = t := simple (by rw [← projectRead s,← projectRead t,read,projectNeg])
    have double : (2 : ℝ) • β t = 0 := by
      calc
        (2 : ℝ) • β t = β t + β t := two_smul ℝ _
        _ = -β t + β t := congrArg (fun x => x+β t) (same ▸ read)
        _ = 0 := neg_add_cancel _
    have atZero : t = 0 := βsimple (((smul_eq_zero.mp double).resolve_left (by norm_num)).trans βzero.symm)
    exact ⟨same.trans atZero,atZero⟩
  let r := ‖β 1‖/2
  have rPos : 0 < r := half_pos (norm_pos_iff.mpr (βlive 1 zero_lt_one))
  have startIn : β 0 ∈ (Homeomorph.refl Plane) '' ball (0 : Plane) r := by
    exact ⟨0,mem_ball_self rPos,βzero.symm⟩
  have endOut : β 1 ∉ (Homeomorph.refl Plane) '' closedBall (0 : Plane) r := by
    rintro ⟨x,hx,equal⟩
    change x = β 1 at equal
    have near := mem_closedBall_zero_iff.mp (equal ▸ hx)
    change ‖β 1‖ ≤ ‖β 1‖/2 at near
    exact (half_lt_self (norm_pos_iff.mpr (βlive 1 zero_lt_one))).not_ge near
  obtain ⟨c,cIn,cOn,cBefore⟩ := exists_closedDisk_firstExit (Homeomorph.refl Plane) r β startIn endOut
  let H : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero r rPos.ne'
  have disk : homeomorphicClosedDisk H = closedBall 0 r := by
    change (r • · : Plane → Plane) '' closedBall 0 1 = _
    rw [smul_image_closedBall rPos.ne',smul_zero,Real.norm_of_nonneg rPos.le,mul_one]
  have inner : interior (homeomorphicClosedDisk H) = ball 0 r := by rw [disk,interior_closedBall']
  have rim : frontier (homeomorphicClosedDisk H) = sphere 0 r := by rw [disk,frontier_closedBall']
  have exitNorm : ‖β c‖ = r := by
    obtain ⟨z,zOn,equal⟩ := cOn
    change z = β c at equal
    exact mem_sphere_zero_iff_norm.mp (equal ▸ zOn)
  let time := middleParameter 0 c cIn.1.le
  let front : Path 0 (β c) := ⟨β.comp time,by
    change β (time 0) = 0
    rw [show time 0 = 0 from middleParameter_zero _ _ _,βzero],by
    change β (time 1) = β c
    rw [show time 1 = c from middleParameter_one _ _ _]⟩
  let opposite : Path 0 (-β c) :=
    (front.map continuous_neg).cast (neg_zero.symm) rfl
  let port : Bool → Plane := fun b => if b then β c else -β c
  let arms (b : Bool) : Path 0 (port b) := by
    cases b
    · exact opposite
    · exact front
  have timeMono : StrictMono time := middleParameter_strictMono _ _ cIn.1
  have frontSimple : Function.Injective front := βsimple.comp timeMono.injective
  have oppositeSimple : Function.Injective opposite := neg_injective.comp frontSimple
  have before (t : I) (tShort : t < 1) : front t ∈ ball 0 r := by
    have short := timeMono tShort
    rw [show time 1 = c from middleParameter_one _ _ _] at short
    obtain ⟨x,hx,equal⟩ := cBefore (time t) short
    change x = β (time t) at equal
    exact equal ▸ hx
  have frontMeet {x : Plane} (onFront : x ∈ range front) (onBack : x ∈ range opposite) : x = 0 := by
    obtain ⟨s,same⟩ := onFront
    obtain ⟨t,read⟩ := onBack
    have crossed : β (time s) = -β (time t) := same.trans read.symm
    exact same.symm.trans ((congrArg β (βOpposite crossed).1).trans βzero)
  let star : ProperVertexStar Bool H 0 port :=
    ⟨arms,inner.symm ▸ mem_ball_self rPos,
      fun b => by
        cases b <;> rw [rim] <;> apply mem_sphere_zero_iff_norm.mpr
        · exact (norm_neg _).trans exitNorm
        · exact exitNorm,
      fun b => by cases b <;> assumption,
      fun b t tShort => by
        rw [inner]
        cases b
        · change -front t ∈ ball 0 r
          simpa only [mem_ball_zero_iff,norm_neg] using before t tShort
        · exact before t tShort,
      fun i j distinct x ⟨first,last⟩ => by
        cases i <;> cases j
        · exact (distinct rfl).elim
        · exact mem_singleton_iff.mpr (frontMeet last first)
        · exact mem_singleton_iff.mpr (frontMeet first last)
        · exact (distinct rfl).elim⟩
  let cut := star.crosscut false true
  have centreRead : cut PlaneDrawing.half = 0 := by
    have seamTime : ProperVertexStar.lastCrosscutTime 0 = PlaneDrawing.half := by
      apply Subtype.ext
      norm_num [ProperVertexStar.lastCrosscutTime,PlaneDrawing.half]
    rw [← seamTime,show cut = star.crosscut false true from rfl,star.crosscut_lastTime]
    exact (star.arm true).source
  have cutRead : range cut = range opposite ∪ range front := star.crosscut_range false true
  have antipodal {x : Plane} (hit : x ∈ range cut) : -x ∈ range cut := by
    rw [cutRead] at hit ⊢
    rcases hit with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · exact Or.inr ⟨s,(neg_neg (front s)).symm⟩
    · exact Or.inl ⟨s,rfl⟩
  obtain ⟨access,accessZero,accessSimple,accessOff,accessKey⟩ :=
    exists_access_off_antipodalCrosscut rPos exitNorm cut (star.crosscut_injective (by decide))
      (fun t ht => inner ▸ star.crosscut_inside false true t ht) centreRead (fun _ h => antipodal h)
  let tail := β '' Icc c 1
  let negTail := (fun t : I => -β t) '' Icc c 1
  have tailClosed : IsClosed (tail ∪ negTail) := by
    exact ((isCompact_Icc.image β.continuous).union (isCompact_Icc.image β.continuous.neg)).isClosed
  have tailAvoid : (0 : Plane) ∉ tail ∪ negTail := by
    rintro (⟨t,ht,zero⟩ | ⟨t,ht,zero⟩)
    · exact βlive t (cIn.1.trans_le ht.1) zero
    · exact βlive t (cIn.1.trans_le ht.1) (neg_eq_zero.mp zero)
  let permitted := project ⁻¹' U ∩ (tail ∪ negTail)ᶜ
  have permits : IsOpen permitted := (openU.preimage projectCont).inter tailClosed.isOpen_compl
  have atStart : access 0 ∈ permitted := by
    rw [accessZero]
    exact ⟨by simpa [projectZero] using inU,tailAvoid⟩
  obtain ⟨δ,δPos,near⟩ := Metric.isOpen_iff.mp (permits.preimage access.continuous) 0 atStart
  let s : I := ⟨min (δ/2) (1/2),by
    refine ⟨le_min (half_pos δPos).le (by norm_num),(min_le_right _ _).trans (by norm_num)⟩⟩
  have sPos : 0 < s := lt_min (half_pos δPos) (by norm_num)
  let clip := middleParameter 0 s sPos.le
  have clipStrict : StrictMono clip := middleParameter_strictMono _ _ sPos
  have inScope (t : I) : access (clip t) ∈ permitted := by
    apply near
    rw [mem_ball]
    change dist (clip t : ℝ) (0 : ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (clip t).prop.1]
    have size : (clip t : ℝ) ≤ (s : ℝ) := (middleParameter_bounds _ _ _ t).2
    have close : (s : ℝ) < δ := (min_le_left _ _).trans_lt (half_lt_self δPos)
    exact size.trans_lt close
  let result : C(I,Plane) := ⟨fun t => project (access (clip t)),
    projectCont.comp (access.continuous.comp clip.continuous)⟩
  refine ⟨result,?_,?_,?_,?_⟩
  · change project (access (clip 0)) = p
    rw [show clip 0 = 0 from middleParameter_zero _ _ _,accessZero,projectZero]
  · intro t u equal
    rcases projectKey equal with same | opposite
    · exact clipStrict.injective (accessSimple same)
    · have both := accessKey (clip t) (clip u) opposite
      exact clipStrict.injective (both.1.trans both.2.symm)
  · rintro _ ⟨t,rfl⟩
    exact (inScope t).1
  · intro t live hit
    obtain ⟨u,read⟩ := hit
    have clippedPositive : 0 < clip t := by
      simpa only [clip,middleParameter_zero] using clipStrict live
    have equal : project (access (clip t)) = project (β u) := read.symm.trans (projectRead u).symm
    rcases projectKey equal with readLift | readOpp
    · by_cases early : u ≤ c
      · obtain ⟨w,wRead⟩ := middleParameter_surjective_Icc 0 c cIn.1 bot_le early
        exact accessOff _ clippedPositive (cutRead.symm ▸ Or.inr ⟨w,by
          change β (time w) = access (clip t)
          rw [show time w = u from wRead,readLift]⟩)
      · exact (inScope t).2 (Or.inl ⟨u,⟨le_of_not_ge early,le_top⟩,readLift.symm⟩)
    · by_cases early : u ≤ c
      · obtain ⟨w,wRead⟩ := middleParameter_surjective_Icc 0 c cIn.1 bot_le early
        exact accessOff _ clippedPositive (cutRead.symm ▸ Or.inl ⟨w,by
          change -β (time w) = access (clip t)
          rw [show time w = u from wRead,readOpp]⟩)
      · exact (inScope t).2 (Or.inr ⟨u,⟨le_of_not_ge early,le_top⟩,readOpp.symm⟩)

end PlanarHom.MultiGraph
