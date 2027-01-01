module

public import SymPlGH.Problem.RelativeEvacuationPayload

/-!
# Alexander isotopy relative to a closed disk boundary

A homeomorphism fixed off the open disk shrinks to the identity.
The family and its inverse are jointly continuous at the
shrinking centre as well as at positive times.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric Filter unitInterval

private def squareSlice (h : Plane ≃ₜ Plane) (t : I) : Plane ≃ₜ Plane :=
  if positive : 0 < (t : ℝ) then
    let scale := Homeomorph.smulOfNeZero (t : ℝ) positive.ne'
    (scale.symm.trans h).trans scale
  else Homeomorph.refl Plane

private theorem squareSlice_apply {h : Plane ≃ₜ Plane} {t : I} (positive : 0 < (t : ℝ)) (x : Plane) :
    squareSlice h t x = (t : ℝ) • h ((t : ℝ)⁻¹ • x) := by
  simp only [squareSlice,dite_eq_left positive,Homeomorph.trans_apply,Homeomorph.smulOfNeZero_symm_apply]
  rfl

private theorem squareSlice_zero (h : Plane ≃ₜ Plane) : squareSlice h 0 = Homeomorph.refl Plane := by
  simp [squareSlice]

private theorem squareSlice_one (h : Plane ≃ₜ Plane) : squareSlice h 1 = h := by
  apply Homeomorph.ext
  intro p
  rw [squareSlice_apply (t := 1) (by norm_num : (0 : ℝ) < 1)]
  simp

private theorem squareSlice_inverse (h : Plane ≃ₜ Plane) (t : I) :
    (squareSlice h t).symm = squareSlice h.symm t := by
  by_cases live : 0 < (t : ℝ)
  · simp only [squareSlice,dite_eq_left live]
    rfl
  · simp [squareSlice,live]

private theorem inverse_fixed_off {h : Plane ≃ₜ Plane} {K : Set Plane}
    (fixed : EqOn h id K) : EqOn h.symm id K := by
  intro x there
  exact (congrArg h.symm (fixed there)).symm.trans (h.symm_apply_apply x)

private theorem squareSlice_fixed_off {h : Plane ≃ₜ Plane}
    (fixed : EqOn h id (ball (0 : Plane) 1)ᶜ) (t : I)
    {x : Plane} (far : x ∉ ball (0 : Plane) (t : ℝ)) :
    squareSlice h t x = x := by
  by_cases positive : 0 < (t : ℝ)
  · have xNorm : (t : ℝ) ≤ ‖x‖ := by
      simpa only [mem_ball,dist_zero_right,not_lt] using far
    have off : (t : ℝ)⁻¹ • x ∈ (ball (0 : Plane) 1)ᶜ := by
      change ¬dist ((t : ℝ)⁻¹ • x) 0 < 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),not_lt]
      exact (mul_le_mul_of_nonneg_left xNorm (inv_nonneg.mpr positive.le)).trans_eq'
        (inv_mul_cancel₀ positive.ne')
    rw [squareSlice_apply positive,fixed off]
    change (t : ℝ) • ((t : ℝ)⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ positive.ne',one_smul]
  · simp [squareSlice,positive]

private theorem squareSlice_displacement {h : Plane ≃ₜ Plane}
    (fixed : EqOn h id (ball (0 : Plane) 1)ᶜ) (t : I) (x : Plane) :
    dist (squareSlice h t x) x ≤ 2*(t : ℝ) := by
  by_cases inside : x ∈ ball (0 : Plane) (t : ℝ)
  · have small : ‖x‖ < (t : ℝ) := by simpa only [mem_ball,dist_zero_right] using inside
    have positive : 0 < (t : ℝ) := (norm_nonneg x).trans_lt small
    have normalized : (t : ℝ)⁻¹ • x ∈ ball (0 : Plane) 1 := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive)]
      exact (mul_lt_mul_of_pos_left small (inv_pos.mpr positive)).trans_eq (inv_mul_cancel₀ positive.ne')
    have kept : h ((t : ℝ)⁻¹ • x) ∈ ball (0 : Plane) 1 := by
      by_contra off
      have same := inverse_fixed_off fixed (show h ((t : ℝ)⁻¹ • x) ∈ (ball (0 : Plane) 1)ᶜ from off)
      change h.symm (h ((t : ℝ)⁻¹ • x)) = h ((t : ℝ)⁻¹ • x) at same
      rw [h.symm_apply_apply] at same
      exact off (same ▸ normalized)
    have hn : ‖h ((t : ℝ)⁻¹ • x)‖ < 1 := by simpa only [mem_ball,dist_zero_right] using kept
    rw [squareSlice_apply positive,dist_eq_norm]
    calc
      ‖(t : ℝ) • h ((t : ℝ)⁻¹ • x) - x‖ ≤ ‖(t : ℝ) • h ((t : ℝ)⁻¹ • x)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ (t : ℝ)+(t : ℝ) := add_le_add (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos positive]
        exact (mul_le_mul_of_nonneg_left hn.le positive.le).trans_eq (mul_one _)) small.le
      _ = 2*(t : ℝ) := by ring
  · rw [squareSlice_fixed_off fixed t inside,dist_self]
    exact mul_nonneg (by norm_num) t.2.1

private theorem continuous_squareSlice {h : Plane ≃ₜ Plane}
    (fixed : EqOn h id (ball (0 : Plane) 1)ᶜ) :
    Continuous (fun p : I × Plane => squareSlice h p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,p⟩
  by_cases live : 0 < (t : ℝ)
  · let u (a : I × Plane) := (a.1 : ℝ)
    have reads : Continuous u := continuous_subtypeVal.comp continuous_fst
    have vector : ContinuousAt (fun a : I × Plane => (u a)⁻¹ • a.2) (t,p) :=
      (reads.continuousAt.inv₀ live.ne').smul continuous_snd.continuousAt
    have formula : ContinuousAt (fun a : I × Plane => (u a) • h ((u a)⁻¹ • a.2)) (t,p) :=
      reads.continuousAt.smul (h.continuous.continuousAt.comp vector)
    apply formula.congr
    have near : ∀ᶠ a in nhds (t,p), 0 < u a :=
      (isOpen_lt (f := fun _ : I × Plane => (0 : ℝ)) continuous_const reads).mem_nhds
        (show (t,p) ∈ {a | 0 < u a} from live)
    filter_upwards [near] with a positive
    exact (squareSlice_apply positive a.2).symm
  · have tZero : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt live) t.2.1)
    subst t
    apply Metric.continuousAt_iff.mpr
    intro ε positive
    refine ⟨ε/4,by linarith,fun x near => ?_⟩
    have distT : dist x.1 (0 : I) < ε/4 := (le_max_left _ _).trans_lt near
    have distP : dist x.2 p < ε/4 := (le_max_right _ _).trans_lt near
    have radius : (x.1 : ℝ) < ε/4 := by
      change dist (x.1 : ℝ) 0 < ε/4 at distT
      simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg x.1.2.1] using distT
    change dist (squareSlice h x.1 x.2) (squareSlice h 0 p) < ε
    rw [squareSlice_zero]
    change dist (squareSlice h x.1 x.2) p < ε
    have path := dist_triangle (squareSlice h x.1 x.2) x.2 p
    have step := squareSlice_displacement fixed x.1 x.2
    linarith

/-- A homeomorphism of the plane fixed off the open unit disk
has a jointly continuous boundary-fixed isotopy from the identity.
The inverse family is jointly continuous as well. -/
theorem exists_squareAlexanderIsotopy (h : Plane ≃ₜ Plane)
    (fixed : EqOn h id (ball (0 : Plane) 1)ᶜ) :
    ∃ slice : I → (Plane ≃ₜ Plane),
      slice 0 = Homeomorph.refl Plane ∧ slice 1 = h ∧
      (∀ t, EqOn (slice t) id (ball (0 : Plane) 1)ᶜ) ∧
      Continuous (fun p : I × Plane => slice p.1 p.2) ∧
      Continuous (fun p : I × Plane => (slice p.1).symm p.2) := by
  refine ⟨squareSlice h,squareSlice_zero h,squareSlice_one h,?_,continuous_squareSlice fixed,?_⟩
  · intro t x off
    exact squareSlice_fixed_off fixed t (fun small => off (ball_subset_ball t.2.2 small))
  · simpa only [squareSlice_inverse] using continuous_squareSlice (inverse_fixed_off fixed)

/-- Conjugating the Alexander isotopy by the actual disk chart
keeps its original boundary and every exterior point fixed. -/
theorem exists_relativeDiskAlexanderIsotopy (H h : Plane ≃ₜ Plane)
    (fixed : EqOn h id (interior (homeomorphicClosedDisk H))ᶜ) :
    ∃ slice : I → (Plane ≃ₜ Plane),
      slice 0 = Homeomorph.refl Plane ∧ slice 1 = h ∧
      (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk H))ᶜ) ∧
      Continuous (fun p : I × Plane => slice p.1 p.2) ∧
      Continuous (fun p : I × Plane => (slice p.1).symm p.2) := by
  let base := (H.trans h).trans H.symm
  have inModel {x : Plane} : H x ∈ interior (homeomorphicClosedDisk H) ↔ x ∈ ball (0 : Plane) 1 := by
    rw [homeomorphicClosedDisk_interior_eq]
    constructor
    · rintro ⟨y,atY,same⟩
      exact H.injective same ▸ atY
    · exact fun h => ⟨x,h,rfl⟩
  have modelFixed : EqOn base id (ball (0 : Plane) 1)ᶜ := by
    intro x off
    have stays := fixed (show H x ∈ (interior (homeomorphicClosedDisk H))ᶜ from fun hit => off (inModel.mp hit))
    change H.symm (h (H x)) = x
    simpa only [id_eq,H.symm_apply_apply] using congrArg H.symm stays
  obtain ⟨model,start,finish,keeps,move,undo⟩ := exists_squareAlexanderIsotopy base modelFixed
  let slice (t : I) := (H.symm.trans (model t)).trans H
  have startRead : slice 0 = Homeomorph.refl Plane := by
    apply Homeomorph.ext
    intro x
    change H (model 0 (H.symm x)) = x
    rw [start]
    exact H.apply_symm_apply x
  have finishRead : slice 1 = h := by
    apply Homeomorph.ext
    intro x
    change H (model 1 (H.symm x)) = h x
    rw [finish]
    change H (H.symm (h (H (H.symm x)))) = h x
    simp
  have pin : ∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk H))ᶜ := by
    intro t x off
    have insideModel : H.symm x ∈ (ball (0 : Plane) 1)ᶜ :=
      fun hit => off (H.apply_symm_apply x ▸ inModel.mpr hit)
    change H (model t (H.symm x)) = x
    rw [keeps t insideModel,id_eq]
    exact H.apply_symm_apply x
  have pre : Continuous (fun p : I × Plane => (p.1,H.symm p.2)) :=
    continuous_fst.prodMk (H.symm.continuous.comp continuous_snd)
  refine ⟨slice,startRead,finishRead,pin,?_ ,?_⟩
  · exact H.continuous.comp (move.comp pre)
  · exact H.continuous.comp (undo.comp pre)

end PlanarHom.MultiGraph
