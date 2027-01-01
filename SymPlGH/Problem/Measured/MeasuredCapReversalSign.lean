module

public import SymPlGH.Problem.StripCapLocalSide
public import SymPlGH.Problem.CapRoundCoordinates
public import SymPlGH.Problem.FlattenUnitRim

/-!
# Recover the measured cap direction from the strip sign

The longitudinal outside side points right at the source and
left at the target. In the positive round vertex coordinates
the cap is straightened with outside to the right. The vertical
read is exactly the measured cap's reversal bit.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set Metric unitInterval Kasteleyn PlaneOrientation RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : E → Set Plane}
variable (S : ∀ f, ExactDrawingEdgeStrip C f (R f))

/-- The cap model chart has the orientation sign of the strip chart. -/
theorem capModelChart_sign (atSource : Bool) :
    planeSign ((S e).capModelChart atSource) = planeSign (S e).chart := by
  rw [capModelChart,planeSign_trans]
  let p : Plane := (capPosition atSource,0)
  have translation : planeSign (Homeomorph.addLeft p) = 1 := by
    unfold planeSign
    apply windingAt_eq_one_of_complexAffine (complexRead (Homeomorph.addLeft p)) (a := 1) (b := complexPlane.symm p) one_ne_zero
    intro z
    change Complex.equivRealProdCLM.symm (p + Complex.equivRealProdCLM z) = _
    rw [map_add,Complex.equivRealProdCLM.symm_apply_apply,one_mul,add_comm]
    rfl
  change planeSign (Homeomorph.addLeft p) * _ = _
  rw [translation,one_mul]

/-- Read the cap direction from a local half-square at the actual
measured cap. The model records which side is inside the region. -/
theorem measuredCap_sign_of_localSides {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
    (atSource insideOnLeft : Bool) (row : NumberedRimCapMeasure H cap) (a : J)
    (capRead : cap a = (S e).capArc atSource)
    (capOnRim : ∀ t, cap a t ∈ frontier (homeomorphicClosedDisk H))
    (sides : ∃ δ > (0 : ℝ), δ ≤ (S e).width ∧
      ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
        ((S e).capModelChart atSource (x,y) ∈ homeomorphicClosedDisk H ↔
          if insideOnLeft then x ≤ 0 else 0 ≤ x) ∧
        ((S e).capModelChart atSource (x,y) ∈ interior (homeomorphicClosedDisk H) ↔
          if insideOnLeft then x < 0 else 0 < x)) :
    planeSign (S e).chart * planeSign (roundDiskChart H) =
      coordinateSign (!insideOnLeft) * coordinateSign (row.reverseCap a) := by
  have rawSimple : Function.Injective (cap a) := capRead.symm ▸ (S e).capArc_injective atSource
  let M := (S e).capModelChart atSource
  let P := row.capRoundCoordinates a
  let N := M.trans P
  let F := N.trans flattenUnitRim
  have mid : N 0 = (1,0) := by
    change P ((S e).capModelChart atSource 0) = (1,0)
    rw [(S e).capModelChart_zero,← capRead]
    exact row.capRoundCoordinates_centre a
  have root : F 0 = 0 := by
    change flattenUnitRim (N 0) = 0
    rw [mid,flattenUnitRim_centre]
  obtain ⟨δModel,δModelPos,δModelWidth,modelSide⟩ := sides
  obtain ⟨δRound,δRoundPos,roundNear⟩ :=
    Metric.continuousAt_iff.mp N.continuous.continuousAt (1/2 : ℝ) (by norm_num)
  obtain ⟨δCap,δCapPos,capNear⟩ := row.exists_capRoundCoordinates_height_sign a
    rawSimple capOnRim
  let transverse := 2 * (S e).width
  have transversePos : 0 < transverse := mul_pos (by norm_num) (S e).width_pos
  let δ := min δModel (min δRound (transverse*δCap))
  have pos : 0 < δ := lt_min δModelPos (lt_min δRoundPos (mul_pos transversePos δCapPos))
  have smallModel : δ ≤ δModel := min_le_left _ _
  have smallRound : δ ≤ δRound := (min_le_right _ _).trans (min_le_left _ _)
  have smallCap : δ ≤ transverse*δCap := (min_le_right _ _).trans (min_le_right _ _)
  have first (q : Plane) (hx : |q.1| < δ) (hy : |q.2| < δ) (notAxis : q.1 ≠ 0) :
      0 < (F q).1 * signedCoordinate (!insideOnLeft) q.1 := by
    have sourceNear : dist q 0 < δRound := by
      rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
      exact ⟨hx.trans_le smallRound,hy.trans_le smallRound⟩
    have mapped := roundNear sourceNear
    rw [mid,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at mapped
    change |(N q).1-1| < 1/2 ∧ |(N q).2-0| < 1/2 at mapped
    have right : 0 < (N q).1 := by linarith [(abs_lt.mp mapped.1).1]
    have small : |(N q).2| < 1 := by
      rw [sub_zero] at mapped
      exact mapped.2.trans (by norm_num)
    have old := modelSide q.1 q.2 (hx.le.trans smallModel) (hy.le.trans smallModel)
    have closed : (F q).1 ≤ 0 ↔ signedCoordinate (!insideOnLeft) q.1 ≤ 0 := by
      change (flattenUnitRim (N q)).1 ≤ 0 ↔ _
      rw [flattenUnitRim_nonpos_iff (N q) right small]
      change rayLength (P (M q)) ≤ 1 ↔ _
      rw [← row.capRoundCoordinates_closed]
      have read : M q ∈ homeomorphicClosedDisk H ↔ if insideOnLeft then q.1 ≤ 0 else 0 ≤ q.1 := old.1
      rw [read]
      cases insideOnLeft <;> simp [signedCoordinate]
    have openDisk : (F q).1 < 0 ↔ signedCoordinate (!insideOnLeft) q.1 < 0 := by
      change (flattenUnitRim (N q)).1 < 0 ↔ _
      rw [flattenUnitRim_neg_iff (N q) right small]
      change rayLength (P (M q)) < 1 ↔ _
      rw [← row.capRoundCoordinates_interior]
      have read : M q ∈ interior (homeomorphicClosedDisk H) ↔ if insideOnLeft then q.1 < 0 else 0 < q.1 := old.2
      rw [read]
      cases insideOnLeft <;> simp [signedCoordinate]
    have signedLive : signedCoordinate (!insideOnLeft) q.1 ≠ 0 := by
      cases insideOnLeft <;> simpa [signedCoordinate] using notAxis
    rcases lt_or_gt_of_ne signedLive with negative | positive
    · exact mul_pos_of_neg_of_neg (openDisk.mpr negative) negative
    · exact mul_pos (lt_of_not_ge (fun nonpos => positive.not_ge (closed.mp nonpos))) positive
  have second (q : Plane) (hy : |q.2| < δ) (atAxis : q.1 = 0) (notCentre : q.2 ≠ 0) :
      0 < (F q).2 * signedCoordinate (row.reverseCap a) q.2 := by
    have heightFits : |q.2| ≤ (S e).width := hy.le.trans (smallModel.trans δModelWidth)
    have low : -(1/2 : ℝ) ≤ q.2/transverse := (le_div_iff₀ transversePos).mpr (by
      dsimp [transverse]
      linarith [(abs_le.mp heightFits).1])
    have high : q.2/transverse ≤ 1/2 := (div_le_iff₀ transversePos).mpr (by
      dsimp [transverse]
      linarith [(abs_le.mp heightFits).2])
    let t : I := ⟨q.2/transverse+1/2,by constructor <;> linarith⟩
    have delta : (t : ℝ)-1/2 = q.2/transverse := by
      change q.2/transverse+1/2-1/2 = _
      ring
    have near : |(t : ℝ)-1/2| < δCap := by
      rw [delta,abs_div,abs_of_pos transversePos]
      exact (div_lt_iff₀ transversePos).mpr ((hy.trans_le smallCap).trans_eq (mul_comm _ _))
    have notMid : t ≠ half := by
      intro same
      rw [same] at delta
      change (1/2 : ℝ)-1/2 = q.2/transverse at delta
      rw [sub_self] at delta
      exact notCentre ((div_eq_zero_iff.mp delta.symm).resolve_right transversePos.ne')
    have axisRead : M q = (S e).capArc atSource t := by
      have coordinates : q = (0,q.2) := Prod.ext atAxis rfl
      rw [coordinates]
      change (S e).capModelChart atSource (0,q.2) = _
      rw [(S e).capModelChart_apply,add_zero,(S e).capArc_coordinates]
      congr 2
      change q.2 = (S e).width*(2*(q.2/(2*(S e).width)+1/2)-1)
      field_simp [(S e).width_pos.ne']
      ring
    have signs := capNear t near notMid
    have moved : (F q).2 = (P ((S e).capArc atSource t)).2 := by
      change (flattenUnitRim (P (M q))).2 = _
      rw [flattenUnitRim_height,axisRead]
    rw [moved,← capRead]
    have rescale : signedCoordinate (row.reverseCap a) q.2 =
        transverse * signedCoordinate (row.reverseCap a) ((t : ℝ)-1/2) := by
      rw [delta]
      have scale : transverse * (q.2/transverse) = q.2 := by
        rw [mul_comm,div_mul_cancel₀ _ transversePos.ne']
      cases row.reverseCap a
      · exact scale.symm
      · change -q.2 = transverse * -(q.2/transverse)
        rw [mul_neg,scale]
    rw [rescale,mul_left_comm _ transverse]
    exact mul_pos transversePos signs
  have sign := planeSign_of_localSides F root (!insideOnLeft) (row.reverseCap a) pos first second
  change planeSign (((S e).capModelChart atSource).trans (row.capRoundCoordinates a) |>.trans flattenUnitRim) = _ at sign
  rw [planeSign_trans,planeSign_trans,capModelChart_sign,row.capRoundCoordinates_sign,flattenUnitRim_sign,mul_one] at sign
  exact sign

/-- Read the cap direction from a chart of any region with the
same local original half-square at the measured cap. -/
theorem measuredCap_sign_of_modelSides {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
    (atSource : Bool) (row : NumberedRimCapMeasure H cap) (a : J)
    (capRead : cap a = (S e).capArc atSource)
    (capOnRim : ∀ t, cap a t ∈ frontier (homeomorphicClosedDisk H))
    (sides : ∃ δ > (0 : ℝ), δ ≤ (S e).width ∧
      ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
        ((S e).capModelChart atSource (x,y) ∈ homeomorphicClosedDisk H ↔
          if atSource then x ≤ 0 else 0 ≤ x) ∧
        ((S e).capModelChart atSource (x,y) ∈ interior (homeomorphicClosedDisk H) ↔
          if atSource then x < 0 else 0 < x)) :
    planeSign (S e).chart * planeSign (roundDiskChart H) =
      coordinateSign (!atSource) * coordinateSign (row.reverseCap a) :=
  measuredCap_sign_of_localSides S atSource atSource row a capRead capOnRim sides

/-- At both original ends, the strip sign determines the measured
raw cap orientation, with the opposite longitudinal convention
at the target. The statement also applies to the two caps of a loop. -/
theorem measuredCap_sign (atSource : Bool)
    (row : NumberedRimCapMeasure (C (G.dartPair (e,atSource)).1).chart
      (outgoingRibbonCap S (G.dartPair (e,atSource)).1)) :
    let a : {a : Dart E // (G.dartPair a).1 = (G.dartPair (e,atSource)).1} := ⟨(e,atSource),rfl⟩
    planeSign (S e).chart * planeSign (roundDiskChart (C (G.dartPair (e,atSource)).1).chart) =
      coordinateSign (!atSource) * coordinateSign (row.reverseCap a) := by
  intro a
  let v := (G.dartPair (e,atSource)).1
  apply measuredCap_sign_of_modelSides S (e := e) atSource row a rfl
  · exact (S e).capArc_on_frontier atSource
  · obtain ⟨δ,positive,width,_,read⟩ := (S e).exists_capModelSides atSource
    refine ⟨δ/2,half_pos positive,(by linarith : δ/2 ≤ δ).trans width,?_⟩
    exact fun x y hx hy => read x y (hx.trans_lt (by linarith)) (hy.trans_lt (by linarith))

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
