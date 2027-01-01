module

public import SymPlGH.Problem.Original.OriginalEdgeCore
public import SymPlGH.Problem.SimpleArcAmbientAxis
public import SymPlGH.Problem.Arc.ArcSweepCommonCapChart

/-!
# An exact edge-core chart with its two original cap contacts

Both continuations are literal subintervals of one old edge.
The two end windows can be flattened even when their cap disk
is the same vertex disk of a loop.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval RibbonDrawing ArcSweepFinger

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} (C : ∀ v : V, ExactDrawingVertexDisk D v (U v))

/-- The core axis extends through the two named cap points into the
interiors of the correct vertex disks along the same old edge. -/
theorem exists_edgeCore_extendedAxis (e : E) :
    ∃ H : Plane ≃ₜ Plane, (∀ t : I, H (t,0) = edgeCorePath C e t) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ x ∈ Ioo (-η) 0, H (x,0) ∈ interior (C (G.src e)).disk) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Ioo 1 (1+κ), H (x,0) ∈ interior (C (G.dst e)).disk := by
  let a := edgeCoreSourceTime C e
  let b := edgeCoreTargetTime C e
  let lo : I := ⟨(a : ℝ)/2,div_nonneg a.prop.1 (by norm_num),(half_le_self a.prop.1).trans a.prop.2⟩
  let hi : I := ⟨((b : ℝ)+1)/2,by linarith [b.prop.1],by linarith [b.prop.2]⟩
  have loPos : 0 < (lo : ℝ) := half_pos (edgeCoreSourceTime_pos C e)
  have loLt : (lo : ℝ) < (a : ℝ) := half_lt_self (edgeCoreSourceTime_pos C e)
  have ab : (a : ℝ) < (b : ℝ) := edgeCoreTime_lt C e
  have hiGt : (b : ℝ) < (hi : ℝ) := by
    have short : (b : ℝ) < 1 := edgeCoreTargetTime_lt_one C e
    change (b : ℝ) < ((b : ℝ)+1)/2
    linarith
  have hiLt : (hi : ℝ) < 1 := by
    have short : (b : ℝ) < 1 := edgeCoreTargetTime_lt_one C e
    change ((b : ℝ)+1)/2 < 1
    linarith
  have lohi : lo < hi := loLt.trans (ab.trans hiGt)
  let time := middleParameter lo hi lohi.le
  let extended : Path (D.curve e lo) (D.curve e hi) :=
    ⟨(D.curve e).comp time,congrArg (D.curve e) (middleParameter_zero _ _ _),
      congrArg (D.curve e) (middleParameter_one _ _ _)⟩
  have extendedSimple : Function.Injective extended := by
    intro s t same
    have inside (u : I) : Inside (time u) :=
      middleParameter_inside _ _ _ ⟨loPos,loLt.trans_le a.prop.2⟩
        ⟨lt_of_le_of_lt b.prop.1 hiGt,hiLt⟩ u
    exact (middleParameter_strictMono _ _ lohi).injective
      (D.interior_injective _ _ _ _ (inside s) (inside t) same).2
  obtain ⟨chart,chartRead⟩ := exists_parametrizedSimpleArcChart extended extendedSimple
  let length := (hi : ℝ)-lo
  let d := (b : ℝ)-a
  have lengthPos : 0 < length := sub_pos.mpr lohi
  have dPos : 0 < d := sub_pos.mpr ab
  let reparam := (affineHomeomorph (d/length) (((a : ℝ)-lo)/length)
    (div_ne_zero dPos.ne' lengthPos.ne')).prodCongr (Homeomorph.refl ℝ)
  let H := reparam.trans chart
  let measure (x : ℝ) := (a : ℝ)+d*x
  have read (x : ℝ) (contained : measure x ∈ Icc (lo : ℝ) (hi : ℝ)) :
      H (x,0) = D.curve e ⟨measure x,lo.prop.1.trans contained.1,contained.2.trans hi.prop.2⟩ := by
    let t : I := ⟨(measure x - (lo : ℝ))/length,
      div_nonneg (sub_nonneg.mpr contained.1) lengthPos.le,
      (div_le_one lengthPos).mpr (sub_le_sub_right contained.2 _)⟩
    have reparamRead : reparam (x,0) = ((t : ℝ),0) := by
      apply Prod.ext
      · change d/length*x+(((a : ℝ)-lo)/length) = (measure x-(lo : ℝ))/length
        dsimp only [measure]
        ring
      · rfl
    change chart (reparam (x,0)) = _
    rw [reparamRead,chartRead t]
    apply congrArg (D.curve e)
    apply Subtype.ext
    change (lo : ℝ) + length * ((measure x - (lo : ℝ))/length) = measure x
    field_simp
    ring
  let η := ((a : ℝ)-lo)/d
  let κ := ((hi : ℝ)-b)/d
  have ηPos : 0 < η := div_pos (sub_pos.mpr loLt) dPos
  have κPos : 0 < κ := div_pos (sub_pos.mpr hiGt) dPos
  have leftRead : d*η = (a : ℝ)-lo := by dsimp only [η]; field_simp
  have rightRead : d*κ = (hi : ℝ)-b := by dsimp only [κ]; field_simp
  refine ⟨H,?_,⟨η,ηPos,?_⟩,⟨κ,κPos,?_⟩⟩
  · intro t
    have lower : (a : ℝ) ≤ measure (t : ℝ) :=
      le_add_of_nonneg_right (mul_nonneg dPos.le t.prop.1)
    have upper : measure (t : ℝ) ≤ (b : ℝ) := by
      dsimp only [measure]
      have bound := mul_le_of_le_one_right dPos.le t.prop.2
      dsimp only [d] at bound
      linarith
    exact read (t : ℝ) ⟨loLt.le.trans lower,upper.trans hiGt.le⟩
  · intro x inside
    have low : (lo : ℝ) ≤ measure x := by
      have scaled := mul_lt_mul_of_pos_left inside.1 dPos
      rw [mul_neg,leftRead] at scaled
      dsimp only [measure]
      linarith
    have high : measure x < (a : ℝ) := by
      dsimp only [measure]
      linarith [mul_neg_of_pos_of_neg dPos inside.2]
    have contained : measure x ∈ Icc (lo : ℝ) (hi : ℝ) :=
      ⟨low,(high.trans (ab.trans hiGt)).le⟩
    rw [read x contained]
    exact (C (G.src e)).arm_before ⟨(e,true),rfl⟩ _ high
  · intro x inside
    have low : (b : ℝ) < measure x := by
      have scaled := mul_lt_mul_of_pos_left inside.1 dPos
      dsimp only [measure,d] at *
      linarith
    have high : measure x ≤ (hi : ℝ) := by
      have scaled := mul_lt_mul_of_pos_left inside.2 dPos
      rw [mul_add,mul_one,rightRead] at scaled
      dsimp only [measure,d] at *
      linarith
    have contained : measure x ∈ Icc (lo : ℝ) (hi : ℝ) :=
      ⟨(loLt.trans (ab.trans low)).le,high⟩
    let t : I := ⟨measure x,lo.prop.1.trans contained.1,contained.2.trans hi.prop.2⟩
    have before : σ t < (C (G.dst e)).cut ⟨(e,false),rfl⟩ := by
      apply unitInterval.symm_lt_symm.mp
      rw [symm_symm]
      exact low
    have h := (C (G.dst e)).arm_before ⟨(e,false),rfl⟩ (σ t) before
    rw [dartPath_read_orientedTime] at h
    change D.curve e (σ (σ t)) ∈ _ at h
    rw [symm_symm] at h
    exact (read x contained).symm ▸ h

/-- The original edge core has a single exact axis chart with
both cap disks flat at their named contact points. -/
theorem exists_edgeCore_flatCapAxis (e : E) :
    ∃ H : Plane ≃ₜ Plane, (∀ t : I, H (t,0) = edgeCorePath C e t) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
        (H (x,y) ∈ (C (G.src e)).disk ↔ x ≤ 0)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |1-x| ≤ δ → |y| ≤ δ →
        (H (x,y) ∈ (C (G.dst e)).disk ↔ 1 ≤ x)) := by
  obtain ⟨H,axis,⟨l,lPos,left⟩,⟨r,rPos,right⟩⟩ := exists_edgeCore_extendedAxis C e
  exact exists_commonFlatCapChart_of_axis (C (G.src e)).chart (C (G.dst e)).chart H
    (edgeCorePath C e) axis (edgeCoreSource_on_frontier C e) (edgeCoreTarget_on_frontier C e)
    (fun t inside => ⟨edgeCorePath_open_avoids_disks C e t inside _,
      edgeCorePath_open_avoids_disks C e t inside _⟩) lPos rPos left right

end PlanarHom.MultiGraph.PlaneDrawing
