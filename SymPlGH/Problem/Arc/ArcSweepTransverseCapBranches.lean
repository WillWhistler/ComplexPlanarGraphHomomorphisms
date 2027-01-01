module

public import SymPlGH.Problem.Arc.ArcSweepCapFrontierSides
public import SymPlGH.Problem.Local.LocalJordanRimPath

/-!
# Identify the two actual cap branches at an axis crossing

A local rim path covers the cap frontier near the named
contact. Its two halves avoid the centre axis. Each therefore
stays on one vertical side, and the actual frontier meets
both sides in every sufficiently small window.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric unitInterval

private theorem sign_of_path_side {f : I → ℝ} (cont : Continuous f) {U : Set I}
    (connected : IsPreconnected U) (nonzero : ∀ t ∈ U, f t ≠ 0) :
    (∀ t ∈ U, f t < 0) ∨ (∀ t ∈ U, 0 < f t) := by
  have fits : f '' U ⊆ Iio 0 ∪ Ioi 0 := by
    rintro _ ⟨t,on,rfl⟩
    exact ne_iff_lt_or_gt.mp (nonzero t on)
  have apart : Disjoint (Iio (0 : ℝ)) (Ioi 0) := Set.disjoint_left.mpr
    (fun x low high => (show x < 0 from low).not_ge (show 0 < x from high).le)
  rcases (connected.image _ cont.continuousOn).subset_or_subset isOpen_Iio isOpen_Ioi apart fits with left | right
  · exact Or.inl (fun t on => left ⟨t,on,rfl⟩)
  · exact Or.inr (fun t on => right ⟨t,on,rfl⟩)

/-- A literal cap frontier at the marked crossing has one
simple branch strictly on each side of the fixed route.
The two branches exhaust the cap rim near the contact. -/
theorem exists_transverseCapBranches (H K : Plane ≃ₜ Plane) {r : ℝ} (positive : 0 < r)
    (root : H (0,0) ∈ frontier (homeomorphicClosedDisk K))
    (left : ∀ x ∈ Ioo (-r) 0, H (x,0) ∈ interior (homeomorphicClosedDisk K))
    (right : ∀ x ∈ Ioo 0 r, H (x,0) ∉ homeomorphicClosedDisk K) :
    ∃ (a b : Plane) (P : Path a b) (U : Set Plane),
      Function.Injective P ∧ P PlaneDrawing.half = H (0,0) ∧
      range P ⊆ frontier (homeomorphicClosedDisk K) ∧
      IsOpen U ∧ H (0,0) ∈ U ∧ U ∩ frontier (homeomorphicClosedDisk K) ⊆ range P ∧
      (((∀ t < PlaneDrawing.half, (H.symm (P t)).2 < 0) ∧
          (∀ t, PlaneDrawing.half < t → 0 < (H.symm (P t)).2)) ∨
        ((∀ t < PlaneDrawing.half, 0 < (H.symm (P t)).2) ∧
          (∀ t, PlaneDrawing.half < t → (H.symm (P t)).2 < 0))) := by
  let box : Set Plane := Ioo (-r) r ×ˢ Ioo (-r) r
  let W := H '' box
  have openW : IsOpen W := H.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have rootW : H (0,0) ∈ W := ⟨(0,0),⟨⟨neg_lt_zero.mpr positive,positive⟩,⟨neg_lt_zero.mpr positive,positive⟩⟩,rfl⟩
  obtain ⟨a,b,P,U,simple,centre,pathFits,openU,rootU,rimRead⟩ := exists_localClosedDiskRimPath K root openW rootW
  let f (t : I) := (H.symm (P t)).2
  have cont : Continuous f := continuous_snd.comp (H.symm.continuous.comp P.continuous)
  have atMid : f PlaneDrawing.half = 0 := by dsimp only [f]; rw [centre,H.symm_apply_apply]
  have membership (t : I) : H.symm (P t) ∈ box := by
    obtain ⟨v,hv,read⟩ := (pathFits (mem_range_self t)).2
    exact ((congrArg H.symm read).symm.trans (H.symm_apply_apply v)) ▸ hv
  have nonzero (t : I) (other : t ≠ PlaneDrawing.half) : f t ≠ 0 := by
    intro zero
    let x := (H.symm (P t)).1
    have fits : x ∈ Ioo (-r) r := (membership t).1
    have same : H (x,0) = P t := by
      have equal : (x,0) = H.symm (P t) := Prod.ext rfl zero.symm
      rw [equal,H.apply_symm_apply]
    have on := (pathFits (mem_range_self t)).1
    rcases lt_trichotomy x 0 with lt | eq | gt
    · exact on.2 (same ▸ left x ⟨fits.1,lt⟩)
    · have equal : P t = H (0,0) := same.symm.trans (congrArg (fun z : ℝ => H (z,0)) eq)
      exact other (simple (equal.trans centre.symm))
    · have onDisk := (homeomorphicClosedDisk_isCompact K).isClosed.closure_subset on.1
      exact right x ⟨gt,fits.2⟩ (same.symm ▸ onDisk)
  have leftSign := sign_of_path_side cont (U := Iio PlaneDrawing.half) isPreconnected_Iio
    (fun t here => nonzero t (ne_of_lt (show t < PlaneDrawing.half from here)))
  have rightSign := sign_of_path_side cont (U := Ioi PlaneDrawing.half) isPreconnected_Ioi
    (fun t here => nonzero t (ne_of_gt (show PlaneDrawing.half < t from here)))
  have openSource : IsOpen (H ⁻¹' U) := openU.preimage H.continuous
  have atZero : (0 : Plane) ∈ H ⁻¹' U := rootU
  obtain ⟨δ,live,localRoom⟩ := Metric.isOpen_iff.mp openSource 0 atZero
  let ρ := min r δ/2
  have ρPos : 0 < ρ := half_pos (lt_min positive live)
  have ρFits : ρ < r := (half_lt_self (lt_min positive live)).trans_le (min_le_left _ _)
  have ρSmall : ρ < δ := (half_lt_self (lt_min positive live)).trans_le (min_le_right _ _)
  have localInside : H (-ρ/2,0) ∈ interior (homeomorphicClosedDisk K) :=
    left _ ⟨by linarith,by linarith⟩
  have localOutside : H (ρ/2,0) ∉ homeomorphicClosedDisk K :=
    right _ ⟨half_pos ρPos,by linarith⟩
  have nearRead {x y : ℝ} (hx : x ∈ Ioo (-ρ) ρ) (hy : y ∈ Ioo (-ρ) ρ)
      (on : H (x,y) ∈ frontier (homeomorphicClosedDisk K)) :
      ∃ t : I, P t = H (x,y) := by
    have ball : (x,y) ∈ Metric.ball (0 : Plane) δ := by
      rw [mem_ball,dist_eq_norm,sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
      exact ⟨(abs_lt.mpr hx).trans ρSmall,(abs_lt.mpr hy).trans ρSmall⟩
    exact rimRead ⟨localRoom ball,on⟩
  have posSite : ∃ t : I, 0 < f t := by
    obtain ⟨x,hx,y,scope,on⟩ := exists_capFrontier_in_axisSide H K
      (a := -ρ) (b := ρ) (h := ρ) (by constructor <;> linarith) (by constructor <;> linarith)
      localInside localOutside ρPos true
    have above : 0 < y ∧ y < ρ := scope
    obtain ⟨t,read⟩ := nearRead hx ⟨(neg_lt_zero.mpr ρPos).trans above.1,above.2⟩ on
    exact ⟨t,by dsimp only [f]; rw [read,H.symm_apply_apply]; exact above.1⟩
  have negSite : ∃ t : I, f t < 0 := by
    obtain ⟨x,hx,y,scope,on⟩ := exists_capFrontier_in_axisSide H K
      (a := -ρ) (b := ρ) (h := ρ) (by constructor <;> linarith) (by constructor <;> linarith)
      localInside localOutside ρPos false
    have below : -ρ < y ∧ y < 0 := scope
    obtain ⟨t,read⟩ := nearRead hx ⟨below.1,below.2.trans ρPos⟩ on
    exact ⟨t,by dsimp only [f]; rw [read,H.symm_apply_apply]; exact below.2⟩
  refine ⟨a,b,P,U,simple,centre,pathFits.trans inter_subset_left,openU,rootU,rimRead,?_⟩
  rcases leftSign with low | high <;> rcases rightSign with lower | higher
  · obtain ⟨t,found⟩ := posSite
    refine (lt_trichotomy t PlaneDrawing.half).elim (fun earlier => ?_) (fun atOr => ?_)
    · exact ((low t earlier).not_ge found.le).elim
    · rcases atOr with same | later
      · exact (found.ne' (same ▸ atMid)).elim
      · exact ((lower t later).not_ge found.le).elim
  · exact Or.inl ⟨low,higher⟩
  · exact Or.inr ⟨high,lower⟩
  · obtain ⟨t,found⟩ := negSite
    refine (lt_trichotomy t PlaneDrawing.half).elim (fun earlier => ?_) (fun atOr => ?_)
    · exact (found.not_ge (high t earlier).le).elim
    · rcases atOr with same | later
      · exact (found.ne (same ▸ atMid)).elim
      · exact (found.not_ge (higher t later).le).elim

end PlanarHom.MultiGraph.ArcSweepFinger
