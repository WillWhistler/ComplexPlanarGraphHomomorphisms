module

public import SymPlGH.Problem.Native.NativeTwinQuotientTensor

/-!
# Finite raw rays of a powered twin quotient

Fix one representative of each twin class. The exposed degree
residue specifies a linear restriction of the actual large
tensor, with the boundary phase removed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH
open scoped Classical

variable {F : ExactFieldPresentation} {l r c d n : ℕ}
variable (D : TwinPhaseCompletionData F l r c d) {word : Fin n → Bool}

private def readQuotientTensor (leftRep : Fin c → Fin l) (rightRep : Fin d → Fin r)
    (phase : Fin n → Fin D.period) :
    ((Fin n → Fin l ⊕ Fin r) → F.K) →ₗ[F.K] ((Fin n → Fin c ⊕ Fin d) → F.K) where
  toFun T colour :=
    (D.boundaryPhaseGauge phase (Sum.map leftRep rightRep ∘ colour))⁻¹ *
      T (Sum.map leftRep rightRep ∘ colour)
  map_add' T U := by
    funext colour
    exact mul_add _ _ _
  map_smul' a T := by
    funext colour
    change (D.boundaryPhaseGauge phase (Sum.map leftRep rightRep ∘ colour))⁻¹ *
      (a * T (Sum.map leftRep rightRep ∘ colour)) =
      a * ((D.boundaryPhaseGauge phase (Sum.map leftRep rightRep ∘ colour))⁻¹ *
        T (Sum.map leftRep rightRep ∘ colour))
    exact mul_left_comm _ _ _

/-- Every native quotient ray is one of the images of a physical
ray under a finite collection of boundary-phase projections. -/
theorem unmarkedQuotient_rays_finite (R : ResiduePalette D.originalPresentation)
    (left : R.leftOrder ∣ D.period) (right : R.rightOrder ∣ D.period)
    (leftCount rightCount : ℕ) (leftPositive : 0 < leftCount) (rightPositive : 0 < rightCount)
    (leftSizes : ∀ x, Nat.card {a // D.leftClass a = x} = leftCount)
    (rightSizes : ∀ y, Nat.card {b // D.rightClass b = y} = rightCount)
    (finite : (ResidueBoundaryGadget.rays R word).Finite) :
    (ResidueBoundaryGadget.rays D.unmarkedQuotientPalette word).Finite := by
  have leftOnto (x : Fin c) : ∃ a, D.leftClass a = x := by
    have positive : 0 < Nat.card {a // D.leftClass a = x} := (leftSizes x) ▸ leftPositive
    obtain ⟨a⟩ := (Nat.card_pos_iff.mp positive).1
    exact ⟨a.val, a.property⟩
  have rightOnto (y : Fin d) : ∃ b, D.rightClass b = y := by
    have positive : 0 < Nat.card {b // D.rightClass b = y} := (rightSizes y) ▸ rightPositive
    obtain ⟨b⟩ := (Nat.card_pos_iff.mp positive).1
    exact ⟨b.val, b.property⟩
  choose leftRep leftRead using leftOnto
  choose rightRep rightRead using rightOnto
  let project := D.readQuotientTensor (n := n) leftRep rightRep
  let family (phase : Fin n → Fin D.period) :=
    (fun ray : Submodule F.K ((Fin n → Fin l ⊕ Fin r) → F.K) => ray.map (project phase)) '' ResidueBoundaryGadget.rays R word
  have finiteUnion : (⋃ phase, family phase).Finite :=
    Set.finite_iUnion (fun _ => finite.image _)
  refine finiteUnion.subset ?_
  rintro _ ⟨G, live, rfl⟩
  let H := D.liftUnmarkedQuotient R left right G
  let phase := D.fullBoundaryResidues (D.bareLiftUnmarkedQuotient G)
  let scale := D.quotientTwinScalar G leftCount rightCount
  have scaleLive : scale ≠ 0 := D.quotientTwinScalar_ne_zero G leftPositive rightPositive
  let large : (Fin n → Fin l ⊕ Fin r) → F.K := H.tensor
  let small : (Fin n → Fin c ⊕ Fin d) → F.K := G.tensor
  have exactValue : project phase large = scale • small := by
    funext colour
    change (D.boundaryPhaseGauge phase (Sum.map leftRep rightRep ∘ colour))⁻¹ *
      large (Sum.map leftRep rightRep ∘ colour) = scale * small colour
    have exactAt := D.liftUnmarkedQuotient_tensor R left right G leftRep rightRep leftRead rightRead
      leftCount rightCount leftSizes rightSizes colour
    change large (Sum.map leftRep rightRep ∘ colour) =
      D.boundaryPhaseGauge phase (Sum.map leftRep rightRep ∘ colour) * (scale * small colour) at exactAt
    rw [exactAt, inv_mul_cancel_left₀ (D.boundaryPhaseGauge_ne_zero _ _)]
  have smallLive : small ≠ 0 := live
  have Hlive : large ≠ 0 := by
    intro zero
    rw [zero, map_zero] at exactValue
    exact smul_ne_zero scaleLive smallLive exactValue.symm
  have largeRay : projectiveRay F.K large ∈ ResidueBoundaryGadget.rays R word := ⟨H, Hlive, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨phase, ?_⟩
  let largeLine := projectiveRay F.K (V := (Fin n → Fin l ⊕ Fin r) → F.K) large
  refine ⟨largeLine, largeRay, ?_⟩
  change largeLine.map (project phase) = projectiveRay F.K small
  change (projectiveRay F.K large).map (project phase) = projectiveRay F.K small
  rw [projectiveRay_map, exactValue, projectiveRay_smul_nonzero F.K scale scaleLive]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
