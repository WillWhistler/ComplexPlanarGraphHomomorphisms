module

public import SymPlGH.Problem.Arc.ArcSweepTransverseCapBranches
public import PlanarHom.FisherTrianglePermutation

/-!
# Signed orientations of a measured rim path

Both halves of the rim start at the actual marked point
and run away from it on their respective sides of the
centre axis.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set unitInterval RibbonDrawing

private theorem half_start : (0 : I) < PlaneDrawing.half := by
  change (0 : ℝ) < 1/2
  norm_num

private theorem half_end : PlaneDrawing.half < (1 : I) := by
  change (1/2 : ℝ) < 1
  norm_num

/-- Orient the two literal halves of a transverse path away
from its middle, indexing them by their geometric side. -/
theorem exists_signedRimHalves (H : Plane ≃ₜ Plane) (P : C(I,Plane))
    (simple : Function.Injective P) (centre : P PlaneDrawing.half = H 0)
    (signs :
      (((∀ t < PlaneDrawing.half, (H.symm (P t)).2 < 0) ∧
        (∀ t, PlaneDrawing.half < t → 0 < (H.symm (P t)).2)) ∨
      ((∀ t < PlaneDrawing.half, 0 < (H.symm (P t)).2) ∧
        (∀ t, PlaneDrawing.half < t → (H.symm (P t)).2 < 0)))) :
    ∃ R : Bool → C(I,Plane),
      (∀ b, R b 0 = H 0) ∧ (∀ b, Function.Injective (R b)) ∧
      (∀ (b : Bool) (t : I), 0 < t → if b then 0 < (H.symm (R b t)).2 else (H.symm (R b t)).2 < 0) ∧
      range P = range (R false) ∪ range (R true) := by
  let left := middleParameter 0 PlaneDrawing.half half_start.le
  let right := middleParameter PlaneDrawing.half 1 half_end.le
  let rev := PlaneDrawing.reverseTime
  let L := P.comp (left.comp rev)
  let R := P.comp right
  have leftMono : StrictMono left := middleParameter_strictMono _ _ half_start
  have rightMono : StrictMono right := middleParameter_strictMono _ _ half_end
  have rev1 : rev 0 = 1 := by apply Subtype.ext; norm_num [rev,PlaneDrawing.reverseTime]
  have revInv (u : I) : rev (rev u) = u := by
    apply Subtype.ext
    change (1 : ℝ)-(1-(u : ℝ)) = (u : ℝ)
    ring
  have lstart : L 0 = H 0 := by
    change P (left (rev 0)) = H 0
    rw [rev1,show left 1 = _ from middleParameter_one _ _ _,centre]
  have rstart : R 0 = H 0 := by
    change P (right 0) = H 0
    rw [show right 0 = _ from middleParameter_zero _ _ _,centre]
  have lSimple : Function.Injective L :=
    simple.comp (leftMono.injective.comp (fun s t same => by
      rw [← revInv s,← revInv t,same]))
  have rSimple : Function.Injective R := simple.comp rightMono.injective
  have goesLeft {t : I} (live : 0 < t) : left (rev t) < PlaneDrawing.half := by
    have earlier : rev t < 1 := by
      change 1-(t : ℝ) < 1
      have pos : 0 < (t : ℝ) := live
      linarith
    have read := leftMono earlier
    rwa [show left 1 = _ from middleParameter_one _ _ _] at read
  have goesRight {t : I} (live : 0 < t) : PlaneDrawing.half < right t := by
    have read := rightMono live
    rwa [show right 0 = _ from middleParameter_zero _ _ _] at read
  have cover : range P = range L ∪ range R := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      rcases le_total t PlaneDrawing.half with earlier | later
      · obtain ⟨u,h⟩ := middleParameter_surjective_Icc 0 PlaneDrawing.half half_start bot_le earlier
        exact Or.inl ⟨rev u,by change P (left (rev (rev u))) = P t; rw [revInv]; exact congrArg P h⟩
      · obtain ⟨u,h⟩ := middleParameter_surjective_Icc PlaneDrawing.half 1 half_end later le_top
        exact Or.inr ⟨u,congrArg P h⟩
    · rintro (⟨u,rfl⟩ | ⟨u,rfl⟩)
      · exact ⟨left (rev u),rfl⟩
      · exact ⟨right u,rfl⟩
  rcases signs with ⟨lNeg,rPos⟩ | ⟨lPos,rNeg⟩
  · let paths (b : Bool) := if b then R else L
    refine ⟨paths,fun b => ?_,fun b => ?_,fun b t live => ?_,cover⟩
    · cases b
      · exact lstart
      · exact rstart
    · cases b
      · exact lSimple
      · exact rSimple
    · cases b
      · exact lNeg _ (goesLeft live)
      · exact rPos _ (goesRight live)
  · let paths (b : Bool) := if b then L else R
    refine ⟨paths,fun b => ?_,fun b => ?_,fun b t live => ?_,cover.trans (union_comm _ _)⟩
    · cases b
      · exact rstart
      · exact lstart
    · cases b
      · exact rSimple
      · exact lSimple
    · cases b
      · exact rNeg _ (goesRight live)
      · exact lPos _ (goesLeft live)

end PlanarHom.MultiGraph.ArcSweepFinger
