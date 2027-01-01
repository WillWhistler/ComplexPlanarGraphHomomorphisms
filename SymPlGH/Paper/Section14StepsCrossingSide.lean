module

public import SymPlGH.Paper.Section14StepsTransportRight
public import SymPlGH.Paper.Section14StepsBothLegs
public import SymPlGH.Paper.Section14StepsDisplacementFrame

/-!
# A crossing commutes with the passages of the labels: the algebra of a side (Lemma 14.42)

By Step bothlegs the passage `P` of the algebra `𝒜` of a side through a wire `𝕏` is the restriction of the passage
`T^𝕏` of the colour applied to both legs: `T^𝕏 (ι ⊗ 1) = (1 ⊗ ι) P`, `ι` the isometry of `𝒜` into the matrices.
The transport `π` of "Carrying a base vector past a wire" is `(T^𝕏)^*` (`pastMap_eq_bothLegs_adj`); so for
`𝕄 = 𝒜` the displacement wire `𝕹` is `𝒜` itself (`maps_algebra`), and the transport is `P^{-1} = P^*`
(`transR_algebra`). Hence (`crossing_algebra`) the inverse of the passage of `𝒜` through `𝕏` commutes with the
passages of the colour of the side through `𝕏 𝒜` and `𝒜 𝕏`, `𝒜` passed by (14.chart), and, when `𝕏` runs from `1`
to `1` and `κ^{(1,1)}` carries `𝒜` into itself, with those of the other colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.Paper.StepsChannelBridge SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsBaseVector
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsDisplacementFrame
  SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
  {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **The algebra of the side as a displacement wire**, `W = I`. -/
def algWire (A : SideAlgebra ι r d) : DisplacementWire A where
  W := 1
  unitary := by simp
  fixOne := by simp
  τ := Equiv.refl _
  parts := fun x a h => by
    rw [Matrix.one_apply, if_neg]
    rintro rfl; exact h rfl
  π := Equiv.refl _
  conjE := fun g => by simp

/-- **The transport is the adjoint of the passage of the colour applied to both legs.** -/
theorem pastMap_eq_bothLegs_adj {f : Matrix (X × ι) (ι × X) ℂ} (hL : PassageBlocks (passageBlock f)) :
    pastMap (passageBlock f) = (bothLegs f)ᴴ := by
  ext ⟨⟨z, z'⟩, μ⟩ ⟨ν, x, x'⟩
  simp only [pastMap, Matrix.of_apply, conjTranspose_apply, bothLegs_apply]
  rw [← conjTranspose_apply, conjTranspose_mul, hL.herm, hL.herm]

variable {f : Matrix (X × ι) (ι × X) ℂ} {M : DisplacementWire A} {P : Matrix (X × Fin r) (Fin r × X) ℂ}

/-- **The transport restricted to a wire that `T^𝕏` keeps is the inverse of the restricted passage**:
from `T^𝕏 (ι ⊗ 1) = (1 ⊗ ι) P` and `P P^* = 1`, `π (1 ⊗ ι) = (ι ⊗ 1) P^*`. -/
theorem pastMap_restrict (hL : PassageBlocks (passageBlock f))
    (hP : bothLegs f * (dispBasis M ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ dispBasis M) * P)
    (hPu : P * Pᴴ = 1) :
    pastMap (passageBlock f) * ((1 : Matrix X X ℂ) ⊗ₖ dispBasis M) = (dispBasis M ⊗ₖ (1 : Matrix X X ℂ)) * Pᴴ := by
  have hu := (pastMap_unitary hL).2
  rw [pastMap_eq_bothLegs_adj hL, conjTranspose_conjTranspose] at hu
  rw [pastMap_eq_bothLegs_adj hL]
  have e := congrArg (fun Y => (bothLegs f)ᴴ * Y * Pᴴ) hP
  simp only at e
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPu, Matrix.mul_one] at e
  exact e.symm

/-- **For a wire that `T^𝕏` keeps, `𝕹 = 𝕄` and the transport is `P^*`.** -/
theorem transR_algebra [Nonempty ι] (hL : PassageBlocks (passageBlock f))
    (hP : bothLegs f * (dispBasis M ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ dispBasis M) * P)
    (hPu : P * Pᴴ = 1) : Maps (passageBlock f) M M ∧ transR (passageBlock f) M M = Pᴴ := by
  have hr := pastMap_restrict hL hP hPu
  have key : ∀ g ν μ, ymat (passageBlock f) (basis M g) ν μ = ∑ h, Pᴴ (h, μ) (ν, g) • basis M h := by
    intro g ν μ
    ext z z'
    have e := congrFun (congrFun hr ((z, z'), μ)) (ν, g)
    have lhs : (pastMap (passageBlock f) * ((1 : Matrix X X ℂ) ⊗ₖ dispBasis M)) ((z, z'), μ) (ν, g) =
        pastC (passageBlock f) (basis M g) z z' μ ν := by
      rw [← pastMap_tvec]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, tvec, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, dispBasis, Matrix.of_apply]
      refine Finset.sum_congr rfl fun ν' _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : ν' = ν <;> simp [h]
    have rhs : ((dispBasis M ⊗ₖ (1 : Matrix X X ℂ)) * Pᴴ) ((z, z'), μ) (ν, g) =
        ∑ h, Pᴴ (h, μ) (ν, g) * basis M h z z' := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single μ (fun b _ hb => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb])
        (by simp)]
      simp [kroneckerMap_apply, dispBasis, mul_comm]
    simp only [ymat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← lhs, e, rhs]
  refine ⟨fun g ν μ => ?_, ?_⟩
  · rw [key]
    exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  · ext ⟨h, μ⟩ ⟨ν, g⟩
    simp only [transR, Matrix.of_apply, key]
    have := tf_basis_elt M h (fun h' => Pᴴ (h', μ) (ν, g))
    rw [elt] at this
    exact this

/-- **Lemma 14.42, the algebra of a side**: the inverse `P^*` of the passage of the algebra through `𝕏`
(the transport for `𝕄 = 𝒜`) commutes with the passages of the colour of the side through `𝕏 𝒜` and `𝒜 𝕏`; and, if
`𝕏` runs from `1` to `1` and `κ^{(1,1)}` carries `𝒜` into itself, with those of the other colour. -/
theorem crossing_algebra [Nonempty ι] (hL : PassageBlocks (passageBlock f))
    (hP : bothLegs f * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * P)
    (hPu : P * Pᴴ = 1) :
    (∀ z x, (∑ x', StepsDisplacement.pass (algWire A) x' x ⊗ₖ passageBlock f z x') * Pᴴ =
      Pᴴ * ∑ x', passageBlock f x' x ⊗ₖ StepsDisplacement.pass (algWire A) z x') ∧
    ∀ (C : Matrix ι ι ℂ) (R : ι → ι → Matrix X X ℂ), PassageBlocks R → StepsRuns.RunsFrom C (passageBlock f) R 1 1 →
      (∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis (algWire A) g) ∈
        Submodule.span ℂ (Set.range (basis (algWire A)))) →
      ∀ y yh, (∑ y', compression (algWire A) C 1 1 y' y ⊗ₖ R yh y') * Pᴴ =
        Pᴴ * ∑ y', R y' y ⊗ₖ compression (algWire A) C 1 1 yh y' := by
  obtain ⟨hmaps, ht⟩ := transR_algebra hL hP hPu
  refine ⟨fun z x => ?_, fun C R hR runs hk y yh => ?_⟩
  · have := transR_left hL hmaps z x
    rwa [ht] at this
  · have := transR_right hL hR runs hmaps hk hk y yh
    rwa [ht] at this

end SymPlGH.Paper.StepsTransport
