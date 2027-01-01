module

public import SymPlGH.Problem.Arc.ArcSweepCapAxisChart
public import SymPlGH.Problem.Arc.ArcSweepCapAxisFlatten

/-!
# Use one fixed axis chart for both original cap seams

The correction at each end has disjoint support. Their
composition keeps the literal route and reads the two
original cap inequalities with opposite signs.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric unitInterval

private theorem inverse_eqOn_compl {A : Set Plane} {T : Plane ≃ₜ Plane}
    (off : EqOn T id Aᶜ) : EqOn T.symm id Aᶜ :=
  fun _ outside => T.symm_apply_eq.mpr (off outside).symm

/-- Flatten the named cap contacts of a literal extended axis.
The two local correction windows are separated by their axis
coordinates, including when both contacts lie on the same disk. -/
theorem exists_commonFlatCapChart_of_axis (K L H : Plane ≃ₜ Plane) {p q : Plane} (route : Path p q)
    (axis : ∀ t : I, H (t,0) = route t)
    (pOn : p ∈ frontier (homeomorphicClosedDisk K)) (qOn : q ∈ frontier (homeomorphicClosedDisk L))
    (clear : ∀ t : I, Inside t →
      route t ∉ homeomorphicClosedDisk K ∧ route t ∉ homeomorphicClosedDisk L)
    {η κ : ℝ} (ηPos : 0 < η) (κPos : 0 < κ)
    (leftIn : ∀ x ∈ Ioo (-η) 0, H (x,0) ∈ interior (homeomorphicClosedDisk K))
    (rightIn : ∀ x ∈ Ioo 1 (1+κ), H (x,0) ∈ interior (homeomorphicClosedDisk L)) :
    ∃ F : Plane ≃ₜ Plane, (∀ t : I, F (t,0) = route t) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
        (F (x,y) ∈ homeomorphicClosedDisk K ↔ x ≤ 0)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |1-x| ≤ δ → |y| ≤ δ →
        (F (x,y) ∈ homeomorphicClosedDisk L ↔ 1 ≤ x)) := by
  let flip := (affineHomeomorph (-1 : ℝ) 1 (by norm_num)).prodCongr (Homeomorph.refl ℝ)
  let R := flip.trans H
  have reflected (x y : ℝ) : R (x,y) = H (1-x,y) := by
    change H (-1*x+1,y) = H (1-x,y)
    congr 1
    apply Prod.ext
    · change -1*x+1 = 1-x
      ring
    · rfl
  let r := min (1/4 : ℝ) (min η κ)
  have pos : 0 < r := lt_min (by norm_num) (lt_min ηPos κPos)
  have quarter : r ≤ 1/4 := min_le_left _ _
  have leftRoom : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have rightRoom : r ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  have subOne : r < 1 := quarter.trans_lt (by norm_num)
  have leftRoot : H 0 ∈ frontier (homeomorphicClosedDisk K) := by
    change H (0,0) ∈ _
    rw [show H (0,0) = p from (axis 0).trans route.source]
    exact pOn
  have rightRoot : R 0 ∈ frontier (homeomorphicClosedDisk L) := by
    change R (0,0) ∈ _
    rw [reflected,sub_zero]
    rw [show H (1,0) = q from (axis 1).trans route.target]
    exact qOn
  have offOnRoute (x : ℝ) (xPos : 0 < x) (xLt : x < 1) :
      H (x,0) ∉ homeomorphicClosedDisk K ∧ H (x,0) ∉ homeomorphicClosedDisk L := by
    let t : I := ⟨x,xPos.le,xLt.le⟩
    exact (axis t).symm ▸ clear t ⟨xPos,xLt⟩
  have leftNear (x : ℝ) (hx : x ∈ Ioo (-r) 0) : H (x,0) ∈ interior (homeomorphicClosedDisk K) := by
    apply leftIn
    exact ⟨(neg_le_neg leftRoom).trans_lt hx.1,hx.2⟩
  have leftOff (x : ℝ) (hx : x ∈ Ioo 0 r) : H (x,0) ∉ homeomorphicClosedDisk K :=
    (offOnRoute x hx.1 (hx.2.trans subOne)).1
  have rightNear (x : ℝ) (hx : x ∈ Ioo (-r) 0) : R (x,0) ∈ interior (homeomorphicClosedDisk L) := by
    rw [reflected]
    apply rightIn
    exact ⟨by linarith [hx.2],by linarith [hx.1,rightRoom]⟩
  have rightOff (x : ℝ) (hx : x ∈ Ioo 0 r) : R (x,0) ∉ homeomorphicClosedDisk L := by
    rw [reflected]
    exact (offOnRoute (1-x) (by linarith [hx.2,subOne]) (by linarith [hx.1])).2
  obtain ⟨T,tAxis,tOff,ε,εPos,tRead⟩ := exists_capAxisFlattening H K pos leftRoot leftNear leftOff
  obtain ⟨S,sAxis,sOff,η,ηPos,sRead⟩ := exists_capAxisFlattening R L pos rightRoot rightNear rightOff
  let leftWindow := H '' ball (0 : Plane) r
  let rightWindow := R '' ball (0 : Plane) r
  have windowsApart : Disjoint leftWindow rightWindow := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x,y⟩,hx,rfl⟩ ⟨⟨x',y'⟩,hx',eq⟩
    rw [reflected] at eq
    have same : 1-x' = x := congrArg Prod.fst (H.injective eq)
    have abs1 : |x| < r := by
      rw [mem_ball,dist_eq_norm,sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hx
      exact hx.1
    have abs2 : |x'| < r := by
      rw [mem_ball,dist_eq_norm,sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hx'
      exact hx'.1
    have bound := (abs_lt.mp abs1).2
    have bound' := (abs_lt.mp abs2).2
    linarith
  have sInverse := inverse_eqOn_compl sOff
  have tInverse := inverse_eqOn_compl tOff
  have sKeepsWindow {z : Plane} (inS : z ∈ rightWindow) : S.symm z ∈ rightWindow := by
    by_contra outside
    have unchanged := sOff outside
    change S (S.symm z) = S.symm z at unchanged
    rw [S.apply_symm_apply] at unchanged
    exact outside (unchanged ▸ inS)
  let F := (H.trans S.symm).trans T.symm
  have axisS (x : ℝ) : S (H (x,0)) = H (x,0) := by
    rw [← sub_sub_cancel (1 : ℝ) x,← reflected]
    exact sAxis (1-x)
  refine ⟨F,fun t => ?_,⟨min ε (r/2),lt_min εPos (half_pos pos),?_⟩,⟨min η (r/2),lt_min ηPos (half_pos pos),?_⟩⟩
  · change T.symm (S.symm (H ((t : ℝ),0))) = route t
    rw [show S.symm (H ((t : ℝ),0)) = H (t,0) from S.symm_apply_eq.mpr (axisS t).symm,
      show T.symm (H ((t : ℝ),0)) = H (t,0) from T.symm_apply_eq.mpr (tAxis t).symm,axis]
  · intro x y hx hy
    have near : (x,y) ∈ ball (0 : Plane) r := by
      rw [mem_ball,dist_eq_norm,sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
      exact ⟨(hx.trans (min_le_right _ _)).trans_lt (half_lt_self pos),
        (hy.trans (min_le_right _ _)).trans_lt (half_lt_self pos)⟩
    have unchanged : S.symm (H (x,y)) = H (x,y) :=
      sInverse (fun on => Set.disjoint_left.mp windowsApart ⟨(x,y),near,rfl⟩ on)
    change T.symm (S.symm (H (x,y))) ∈ _ ↔ _
    rw [unchanged]
    exact tRead x y (hx.trans (min_le_left _ _)) (hy.trans (min_le_left _ _))
  · intro x y hx hy
    have near : (1-x,y) ∈ ball (0 : Plane) r := by
      rw [mem_ball,dist_eq_norm,sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
      exact ⟨(hx.trans (min_le_right _ _)).trans_lt (half_lt_self pos),
        (hy.trans (min_le_right _ _)).trans_lt (half_lt_self pos)⟩
    have equal : R (1-x,y) = H (x,y) := by rw [reflected,sub_sub_cancel]
    have inside : H (x,y) ∈ rightWindow := ⟨(1-x,y),near,equal⟩
    have unchanged : T.symm (S.symm (H (x,y))) = S.symm (H (x,y)) :=
      tInverse (fun on => Set.disjoint_left.mp windowsApart on (sKeepsWindow inside))
    change T.symm (S.symm (H (x,y))) ∈ _ ↔ _
    rw [unchanged,← equal]
    exact (sRead (1-x) y (hx.trans (min_le_left _ _)) (hy.trans (min_le_left _ _))).trans
      (by constructor <;> intro h <;> linarith)

end PlanarHom.MultiGraph.ArcSweepFinger
