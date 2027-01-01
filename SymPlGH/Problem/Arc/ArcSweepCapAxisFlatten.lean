module

public import SymPlGH.Problem.Arc.ArcSweepCapBranchMatching
public import SymPlGH.Problem.Arc.ArcSweepFlatCapSide
public import SymPlGH.Problem.Arc.ArcSweepCapRimHalves
public import SymPlGH.Problem.Arc.ArcSweepTwoSideMatching

/-!
# Flatten a measured cap rim while fixing the shared axis

Small initial pieces of both actual rim branches are matched
in disjoint half-disks. The ambient change fixes the axis and
is confined to the prescribed neighbourhood of the contact.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric unitInterval

private theorem norm_lt_of_half_interior (F : Plane ≃ₜ Plane) (b : Bool) {z : Plane}
    (inHalf : F z ∈ interior (homeomorphicClosedDisk (halfChart F b))) : ‖z‖ < 1 := by
  obtain ⟨horizontal,vertical⟩ := (mem_halfChart_interior F b z).mp inHalf
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  refine ⟨horizontal,abs_lt.mpr ?_⟩
  cases b
  · exact ⟨vertical.1,vertical.2.trans zero_lt_one⟩
  · exact ⟨(neg_lt_zero.mpr zero_lt_one).trans vertical.1,vertical.2⟩

/-- Transverse access across a cap gives an exact half-plane
germ in a revised chart. The correcting homeomorphism fixes
the axis pointwise and is the identity outside the original
window of radius `r`. -/
theorem exists_capAxisFlattening (H K : Plane ≃ₜ Plane) {r : ℝ} (positive : 0 < r)
    (root : H 0 ∈ frontier (homeomorphicClosedDisk K))
    (left : ∀ x ∈ Ioo (-r) 0, H (x,0) ∈ interior (homeomorphicClosedDisk K))
    (right : ∀ x ∈ Ioo 0 r, H (x,0) ∉ homeomorphicClosedDisk K) :
    ∃ T : Plane ≃ₜ Plane,
      (∀ x : ℝ, T (H (x,0)) = H (x,0)) ∧
      EqOn T id ((H '' ball (0 : Plane) r)ᶜ) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
        (T.symm (H (x,y)) ∈ homeomorphicClosedDisk K ↔ x ≤ 0) := by
  obtain ⟨a,b,P,U,simple,centre,allRim,openU,rootU,readU,signs⟩ :=
    exists_transverseCapBranches H K positive root left right
  obtain ⟨R,starts,simples,side,cover⟩ := exists_signedRimHalves H P.toContinuousMap simple centre signs
  let reach (b : Bool) := ‖H.symm (R b 1)‖
  have reachPos (b : Bool) : 0 < reach b := by
    apply norm_pos_iff.mpr
    intro equal
    have off := side b (1 : I) zero_lt_one
    cases b <;> rw [equal] at off <;> exact lt_irrefl 0 off
  let ρ := min r (min (reach false) (reach true))/2
  have radiusPos : 0 < ρ := half_pos (lt_min positive (lt_min (reachPos false) (reachPos true)))
  have radiusLt : ρ < r := (half_lt_self (lt_min positive (lt_min (reachPos false) (reachPos true)))).trans_le
    (min_le_left _ _)
  have radiusShort (b : Bool) : ρ < reach b := by
    refine (half_lt_self (lt_min positive (lt_min (reachPos false) (reachPos true)))).trans_le
      ((min_le_right _ _).trans ?_)
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  let A := (Homeomorph.mulLeft₀ ρ radiusPos.ne').prodCongr (Homeomorph.mulLeft₀ ρ radiusPos.ne')
  let F := A.trans H
  have chart (z : Plane) : F z = H (ρ • z) := rfl
  have atZero : F 0 = H 0 := by rw [chart,smul_zero]
  have scaledRead (z : Plane) : H.symm (F z) = ρ • z := by rw [chart,H.symm_apply_apply]
  have normScale (z : Plane) : ‖ρ • z‖ = ρ*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos radiusPos]
  have unscale (x y : ℝ) : F (x/ρ,y/ρ) = H (x,y) := by
    rw [chart]
    congr 1
    apply Prod.ext <;> change ρ*(_/ρ) = _ <;> field_simp
  have far (b : Bool) : R b 1 ∉ F '' closedBall (0 : Plane) 1 := by
    rintro ⟨z,inside,eq⟩
    have bound : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_eq_norm,sub_zero] using inside
    have size : reach b = ρ*‖z‖ := by
      change ‖H.symm (R b 1)‖ = _
      rw [← eq,scaledRead,normScale]
    exact (radiusShort b).not_ge (size ▸ mul_le_of_le_one_right radiusPos.le bound)
  have chosen (b : Bool) : Nonempty (HalfWindowBranch F b (R b)) := by
    apply exists_halfWindowBranch F b (R b) ((starts b).trans atZero.symm) (simples b) ?_ (far b)
    intro t live
    have read : H.symm (R b t) = ρ • F.symm (R b t) := by
      rw [← scaledRead,F.apply_symm_apply]
    have sign := side b t live
    rw [read] at sign
    cases b
    · exact (smul_neg_iff_of_pos_left radiusPos).mp sign
    · exact (smul_pos_iff_of_pos_left radiusPos).mp sign
  let B (b : Bool) := Classical.choice (chosen b)
  obtain ⟨M,_,move,fix,_,_⟩ := exists_relativeDiskIsotopy_matchingTwoSideArcs
    (halfChart F) id (halfInteriors_disjoint F) (fun _ : Bool => F 0) (fun b => R b (B b).time)
    (fun b => (B b).original) (fun b => (B b).replacement)
    (fun b => (B b).originalSimple) (fun b => (B b).replacementSimple)
    (fun b => (B b).startOn) (fun b => (B b).endOn)
    (fun b => (B b).originalProper) (fun b => (B b).replacementProper)
    (fun _ _ eq ne => (ne eq).elim) (fun _ _ eq ne => (ne eq).elim)
  let T := M 1
  have fixesAxis (x : ℝ) : T (H (x,0)) = H (x,0) := by
    rw [← unscale x 0,zero_div]
    apply fix 1
    rintro (low | high)
    · exact lt_irrefl (0 : ℝ) ((mem_halfChart_interior F false _).mp low).2.2
    · exact lt_irrefl (0 : ℝ) ((mem_halfChart_interior F true _).mp high).2.1
  have within (b : Bool) : interior (homeomorphicClosedDisk (halfChart F b)) ⊆ H '' ball (0 : Plane) r := by
    intro x live
    let z := F.symm x
    have read : F z = x := F.apply_symm_apply x
    have small : ‖z‖ < 1 := norm_lt_of_half_interior F b (read.symm ▸ live)
    refine ⟨ρ • z,?_,(chart z).symm.trans read⟩
    rw [mem_ball,dist_eq_norm,sub_zero,normScale]
    exact (mul_le_of_le_one_right radiusPos.le small.le).trans_lt radiusLt
  have outside : EqOn T id ((H '' ball (0 : Plane) r)ᶜ) := by
    intro x off
    exact fix 1 (fun both => off (both.elim (fun h => within false h) (fun h => within true h)))
  let tails := R false '' Ici (B false).time ∪ R true '' Ici (B true).time
  let V := U \ tails
  have closed : IsClosed tails :=
    ((isClosed_Ici.isCompact.image (R false).continuous).union
      (isClosed_Ici.isCompact.image (R true).continuous)).isClosed
  have openV : IsOpen V := openU.sdiff closed
  have omitRoot (b : Bool) : H 0 ∉ R b '' Ici (B b).time := by
    rintro ⟨t,ht,equal⟩
    have u0 := simples b (equal.trans (starts b).symm)
    rw [u0] at ht
    exact (B b).timeInside.1.not_ge ht
  have nearRoot : H 0 ∈ V := ⟨rootU,fun h => h.elim (omitRoot false) (omitRoot true)⟩
  have prefixes (x : Plane) (near : x ∈ V) (onRim : x ∈ frontier (homeomorphicClosedDisk K)) :
      ∃ b : Bool, x ∈ range (B b).original := by
    have hit : x ∈ range (R false) ∪ range (R true) := cover ▸ readU ⟨near.1,onRim⟩
    have showPrefix (b : Bool) (used : x ∈ range (R b))
        (off : x ∉ R b '' Ici (B b).time) : x ∈ range (B b).original := by
      obtain ⟨t,eq⟩ := used
      rw [(B b).originalRange]
      exact ⟨t,⟨bot_le,le_of_not_ge (fun h => off ⟨t,h,eq⟩)⟩,eq⟩
    rcases hit with onLeft | onRight
    · exact ⟨false,showPrefix false onLeft (fun bad => near.2 (Or.inl bad))⟩
    · exact ⟨true,showPrefix true onRight (fun bad => near.2 (Or.inr bad))⟩
  have star (b : Bool) : range (B b).original ⊆ frontier (homeomorphicClosedDisk K) := by
    rw [(B b).originalRange]
    intro x hits
    apply allRim
    have on : x ∈ range (R b) := image_subset_range _ _ hits
    change x ∈ range P.toContinuousMap
    rw [cover]
    cases b
    · exact Or.inl on
    · exact Or.inr on
  have fixedInverse (x : ℝ) : T.symm (H (x,0)) = H (x,0) :=
    T.symm_apply_eq.mpr (fixesAxis x).symm
  have localOpen : IsOpen ((T.symm ∘ F) ⁻¹' V) := openV.preimage (T.symm.continuous.comp F.continuous)
  have localOrigin : (0 : Plane) ∈ (T.symm ∘ F) ⁻¹' V := by
    change T.symm (F 0) ∈ V
    rw [atZero,show T.symm (H 0) = H 0 from fixedInverse 0]
    exact nearRoot
  obtain ⟨ε,εPos,localRead⟩ := Metric.isOpen_iff.mp localOpen 0 localOrigin
  let d := min ε (min (B false).verticalRadius (B true).verticalRadius)
  have dPos : 0 < d := lt_min εPos (lt_min (B false).verticalRadius_pos (B true).verticalRadius_pos)
  have vertical (z : Plane) (small : ‖z‖ < d) :
      T.symm (F z) ∈ frontier (homeomorphicClosedDisk K) ↔ z.1 = 0 := by
    have fits (b : Bool) : |z.2| ≤ (B b).verticalRadius := by
      have yLe : |z.2| ≤ ‖z‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _
      refine (yLe.trans small.le).trans ((min_le_right _ _).trans ?_)
      cases b
      · exact min_le_left _ _
      · exact min_le_right _ _
    refine ⟨fun on => ?_,fun x0 => ?_⟩
    · have room : z ∈ ball (0 : Plane) ε := by
        rw [mem_ball,dist_eq_norm,sub_zero]; exact small.trans_le (min_le_left _ _)
      obtain ⟨b,t,read⟩ := prefixes _ (localRead room) on
      have seen : F z ∈ range (B b).replacement :=
        ⟨t,(move b t).symm.trans ((congrArg T read).trans (T.apply_symm_apply _))⟩
      exact ((B b).verticalRead z (fits b) |>.mp seen).1
    · let b : Bool := decide (0 ≤ z.2)
      have rightSide : if b then 0 ≤ z.2 else z.2 ≤ 0 := by
        by_cases h : 0 ≤ z.2
        · simp [b,h]
        · have neg : z.2 ≤ 0 := le_of_lt (lt_of_not_ge h)
          simpa [b,h] using neg
      obtain ⟨t,eq⟩ := ((B b).verticalRead z (fits b)).mpr ⟨x0,rightSide⟩
      have read : (B b).original t = T.symm (F z) :=
        T.injective ((move b t).trans (eq.trans (T.apply_symm_apply _).symm))
      exact read ▸ star b (mem_range_self t)
  let H' := F.trans T.symm
  have axisRead (x : ℝ) : H' (x,0) = H (ρ*x,0) := by
    change T.symm (F (x,0)) = _
    rw [chart]
    change T.symm (H (ρ*x,ρ*0)) = _
    rw [mul_zero,fixedInverse]
  have left' (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 0) : H' (x,0) ∈ interior (homeomorphicClosedDisk K) := by
    rw [axisRead]
    apply left
    refine ⟨?_,mul_neg_of_pos_of_neg radiusPos hx.2⟩
    have bound := mul_lt_mul_of_pos_left hx.1 radiusPos
    linarith
  have right' (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : H' (x,0) ∉ homeomorphicClosedDisk K := by
    rw [axisRead]
    apply right
    exact ⟨mul_pos radiusPos hx.1,(mul_le_of_le_one_right radiusPos.le hx.2.le).trans_lt radiusLt⟩
  obtain ⟨w,wPos,localFlat⟩ := mem_cap_iff_of_verticalRim H' K dPos zero_lt_one vertical left' right'
  refine ⟨T,fixesAxis,outside,ρ*w,mul_pos radiusPos wPos,fun x y hx hy => ?_⟩
  have ratio (z : ℝ) (near : |z| ≤ ρ*w) : |z/ρ| ≤ w := by
    rw [abs_div,abs_of_pos radiusPos,div_le_iff₀ radiusPos]
    simpa only [mul_comm ρ w] using near
  have read := localFlat (x/ρ) (y/ρ) (ratio x hx) (ratio y hy)
  change T.symm (F (x/ρ,y/ρ)) ∈ homeomorphicClosedDisk K ↔ x/ρ ≤ 0 at read
  rw [unscale] at read
  exact read.trans (by rw [div_le_iff₀ radiusPos,zero_mul])

end PlanarHom.MultiGraph.ArcSweepFinger
