module

public import SymPlGH.Problem.RotationWheelOriginalCut
public import SymPlGH.Problem.CircleReorderChart
public import SymPlGH.Source.OrientedCyclePairing

/-!
# Measured cuts in the literal stored rotation order

Each cut is rooted at the first stored dart. The underlying plane
drawing and the common trim meet the original graph and retain its ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] (R : RotationRows G)

/-- Name the actual cut ports by the stored positions of the input row. -/
def storedRotationRowCutOrder {D : PlaneDrawing G} {r : ℝ} (T : D.Trimming r) (v : V) :
    Fin (R.row v).length ≃ T.PortAt v := (rowPort R v).trans (T.originalDart v).symm

/-- The original dart at the `i`-th cut of the stored rotation row is the `i`-th dart of the row. -/
@[simp] theorem originalDart_storedRotationRowCutOrder {D : PlaneDrawing G} {r : ℝ}
    (T : D.Trimming r) (v : V) (i : Fin (R.row v).length) :
    (T.originalDart v (storedRotationRowCutOrder R T v i)).val = (R.row v).get i := by
  rw [storedRotationRowCutOrder, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

variable [Fintype V] [Fintype E]

/-- Realize the prescribed rotation and recut the same drawing at each
literal first port. Empty rows impose no chart condition. -/
theorem exists_storedRotationRowCuts (plane : (rotationSystem R).planarEulerMeasure = 0) :
    ∃ D : PlaneDrawing G, ∃ r : ℝ, ∃ T : D.Trimming r, 0 < r ∧
      (∀ v p, p ∈ D.forbidden v → 4*r < dist p (D.point v)) ∧
      ∀ v : V, 0 < (R.row v).length → ∃ pole : Plane, rayLength pole = 1 ∧
        (∀ p, T.squarePortDirection v p ≠ pole) ∧
        let read := fun i => height pole (T.squarePortDirection v (storedRotationRowCutOrder R T v i))
        StrictMono read ∨ StrictAnti read := by
  obtain ⟨D,r,T,positive,room,measured⟩ := exists_originalDrawing_rotationCuts R plane
  refine ⟨D,r,T,positive,room,fun v live => ?_⟩
  obtain ⟨pole,order,unit,away,sorted,orientation⟩ := measured v
  let n := (R.row v).length
  let exactOrder := storedRotationRowCutOrder R T v
  let number := fun p => (T.originalDart v p).val
  let direction := T.squarePortDirection v
  have injective : Function.Injective number := Subtype.val_injective.comp (T.originalDart v).injective
  have circle := T.squarePortDirection_circle v positive
  have step (i : Fin n) : number (exactOrder (finRotate n i)) = R.rotation (number (exactOrder i)) := by
    simpa only [number, exactOrder, storedRotationRowCutOrder, Equiv.trans_apply, Equiv.apply_symm_apply,
      nextCentrePort] using
      congrArg Subtype.val (rowPort_succ R v i)
  rcases orientation with forward | backward
  · obtain ⟨p,pUnit,pAway,read⟩ := exists_chart_for_order live direction number injective order exactOrder
      R.rotation unit circle away sorted forward step
    exact ⟨p,pUnit,pAway,Or.inl read⟩
  · have reversed (i : Fin n) : number (exactOrder (finRotate n i).rev) = R.rotation.symm (number (exactOrder i.rev)) := by
      rw [← finRotate_symm_apply_rev]
      apply R.rotation.injective
      rw [Equiv.apply_symm_apply, ← step, Equiv.apply_symm_apply]
    obtain ⟨p,pUnit,pAway,read⟩ := exists_chart_for_order live direction number injective order
      (Fin.revPerm.trans exactOrder) R.rotation.symm unit circle away sorted backward reversed
    refine ⟨p,pUnit,pAway,Or.inr ?_⟩
    intro i j before
    have opposite : j.rev < i.rev := Fin.rev_lt_rev.mpr before
    simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, exactOrder, direction] using read opposite

end SymPlGH.Bridge.RotationWheel
