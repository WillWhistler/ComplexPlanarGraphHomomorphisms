module

public import SymPlGH.Evaluation.Odd.Chains.BimDual
public import SymPlGH.Evaluation.Odd.Chains.EndLaws

/-!
# The endomorphism algebra of a cut wire in the bimodule category (Lemma 15.16)

See Lemma 15.16 (with `a := q / h_R`, `d := a^(-1/2) ev_M : Mᵛ M → K`, and the constant rank `m`
gives `d d^* = 1_A`; and the special
normalizations of the cut endomorphism algebras).

For a bimodule `M` over the reference whose right trace is a constant multiple of the trace of the
reference, `Tr_M r_M(k) = a τ(k)`, and a square root `c` of `a` (`c̄ c = a`):

* `BimCat.dualEnd M c`: `E = M Mᵛ` with `d = c⁻¹ ev` and unit `c coev`;
* `dualEnd_snake`, `dualEnd_snakeDual`, `dualEnd_evNorm`, `dualEnd_laws`: its two snakes,
  `d d^* = 1` and the laws of a special dagger Frobenius algebra;
* `dual_snake_cup`, `dual_snake_cupD`: the snakes of the adjoint pair `cup = ev^*`, `cap = coev^*`,
  the genuine-dual cup and cap of a wire (Lemma 13.19).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

variable (M : BimCat F)

/-- **The cut endomorphism algebra** `E = M Mᵛ` with `d = c⁻¹ ev_M` and unit `c coev_M`. -/
def dualEnd (c : ℂ) : EndAlgebra (bimMonoidalDagger (F := F)) where
  M := M
  Md := dualObj M
  ev := c⁻¹ • M.dualEv
  unit := c • M.dualCoev

variable {M}

/-- The duality data on `M` scaled by a nonzero `c` satisfies the snake identity. -/
theorem dualEnd_snake {c : ℂ} (hc : c ≠ 0) : (M.dualEnd c).Snake := by
  unfold EndAlgebra.Snake dualEnd
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [M.dual_snake]; simp [hc]

/-- The duality data on `M` scaled by a nonzero `c` satisfies the dual snake identity. -/
theorem dualEnd_snakeDual {c : ℂ} (hc : c ≠ 0) : (M.dualEnd c).SnakeDual := by
  unfold EndAlgebra.SnakeDual dualEnd
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [M.dual_snakeD]; simp [hc]

/-- When the right trace of `M` is `a` times the reference trace and `|c|² = a`, the scaled
    evaluation is normalized. -/
theorem dualEnd_evNorm {a c : ℂ} (htr : ∀ k : K, (M.bim.right (op k)).trace = a * F.τ k)
    (hca : star c * c = a) (hc : c ≠ 0) : (M.dualEnd c).EvNorm := by
  unfold EndAlgebra.EvNorm dualEnd
  simp only [LinearMap.map_smulₛₗ, starRingEnd_apply, Linear.smul_comp, Linear.comp_smul,
    smul_smul]
  rw [M.dualEv_gram htr, smul_smul, ← hca, star_inv₀]
  have hs : star c ≠ 0 := star_ne_zero.mpr hc
  rw [show c⁻¹ * (star c)⁻¹ * (star c * c) = 1 by field_simp, one_smul]

/-- **The laws of `E = M Mᵛ`** (Lemma 15.16). -/
theorem dualEnd_laws {a c : ℂ} (htr : ∀ k : K, (M.bim.right (op k)).trace = a * F.τ k)
    (hca : star c * c = a) (hc : c ≠ 0) : (M.dualEnd c).Laws :=
  EndAlgebra.laws_of_snakes _ (dualEnd_snake hc) (dualEnd_snakeDual hc)
    (dualEnd_evNorm htr hca hc)

variable (M)

/-- **The snake of the genuine-dual cup and cap on `M`**: with `cup = ev^*` and `cap = coev^*`,
`(1 ⊗ cup)(cap ⊗ 1) = 1_M`. -/
theorem dual_snake_cup : (ρ_ M).inv ≫ (M ◁ bimMonoidalDagger.adjoint M.dualEv) ≫
    (α_ M (dualObj M) M).inv ≫ (bimMonoidalDagger.adjoint M.dualCoev ▷ M) ≫ (λ_ M).hom =
      𝟙 M := by
  have h := congrArg bimMonoidalDagger.adjoint M.dual_snake
  simp only [ComplexDagger.adjoint_comp, MonoidalDagger.adjoint_whiskerLeft,
    MonoidalDagger.adjoint_whiskerRight, MonoidalDagger.adjoint_rightUnitor,
    MonoidalDagger.adjoint_associator, ComplexDagger.adjoint_id, Category.assoc] at h
  rw [← h]
  have l : bimMonoidalDagger.adjoint (λ_ M).inv = (λ_ M).hom := by
    rw [← MonoidalDagger.adjoint_leftUnitor, ComplexDagger.adjoint_adjoint]
  rw [l]

/-- **The snake of the genuine-dual cup and cap on `Mᵛ`**: `(cup ⊗ 1)(1 ⊗ cap) = 1_(Mᵛ)`. -/
theorem dual_snake_cupD : (λ_ (dualObj M)).inv ≫ (bimMonoidalDagger.adjoint M.dualEv ▷ dualObj M) ≫
    (α_ (dualObj M) M (dualObj M)).hom ≫ (dualObj M ◁ bimMonoidalDagger.adjoint M.dualCoev) ≫
      (ρ_ (dualObj M)).hom = 𝟙 (dualObj M) := by
  have h := congrArg bimMonoidalDagger.adjoint M.dual_snakeD
  simp only [ComplexDagger.adjoint_comp, MonoidalDagger.adjoint_whiskerLeft,
    MonoidalDagger.adjoint_whiskerRight, MonoidalDagger.adjoint_leftUnitor,
    ComplexDagger.adjoint_id, Category.assoc] at h
  rw [← h]
  have r : bimMonoidalDagger.adjoint (ρ_ (dualObj M)).inv = (ρ_ (dualObj M)).hom := by
    rw [← MonoidalDagger.adjoint_rightUnitor, ComplexDagger.adjoint_adjoint]
  have a : bimMonoidalDagger.adjoint (α_ (dualObj M) M (dualObj M)).inv =
      (α_ (dualObj M) M (dualObj M)).hom := by
    rw [← MonoidalDagger.adjoint_associator, ComplexDagger.adjoint_adjoint]
  rw [r, a]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
