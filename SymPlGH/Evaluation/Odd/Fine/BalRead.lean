module

public import SymPlGH.Decision.Spaces.Pair.BalFlat
public import SymPlGH.Evaluation.Structural.FusionTableCore

/-!
# The trace state of the reference as a positive read of the closed arrows (Section 14)

See Section 14. In the balanced word category
`BalObj A` over a reference with its special Frobenius normalization `F`, a closed arrow is a map of
bimodules of the reference into itself; its normalized matrix trace `Tr(mat f) / k` is a positive
read (`balPositiveRead`): linear, one at the identity, and `Tr(mat(f f^*)) = Tr((mat f)ᴴ mat f)`
is nonnegative and vanishes only at `f = 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric
open scoped ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  (A : L → BimCat F)

/-- **The normalized trace of the closed arrows** of the balanced word category: a positive read
when the reference is nonzero. -/
def balPositiveRead (hk : 0 < F.k) : PositiveRead (BalObj.monoidalDagger A) where
  read :=
    { toFun := fun f => (F.k : ℂ)⁻¹ * (mat (BalObj.hom f)).trace
      map_add' := fun f g => by
        change (F.k : ℂ)⁻¹ * (mat (BalObj.hom f) + mat (BalObj.hom g)).trace = _
        rw [trace_add, mul_add]
      map_smul' := fun c f => by
        change (F.k : ℂ)⁻¹ * (c • mat (BalObj.hom f)).trace = _
        rw [trace_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  read_id := by
    change (F.k : ℂ)⁻¹ * (1 : Matrix (Fin F.k) (Fin F.k) ℂ).trace = 1
    rw [trace_one, Fintype.card_fin]
    exact inv_mul_cancel₀ (by exact_mod_cast hk.ne')
  nonneg {X} f := by
    change 0 ≤ (F.k : ℂ)⁻¹ * ((mat (BalObj.hom f))ᴴ * mat (BalObj.hom f)).trace
    have h := (posSemidef_conjTranspose_mul_self (mat (BalObj.hom f))).trace_nonneg
    have hk' : (0 : ℂ) ≤ (F.k : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)
    exact mul_nonneg hk' h
  faithful {X} f hf := by
    change (F.k : ℂ)⁻¹ * ((mat (BalObj.hom f))ᴴ * mat (BalObj.hom f)).trace = 0 at hf
    have hk' : (F.k : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hk.ne')
    have h := (mul_eq_zero.mp hf).resolve_left hk'
    exact mat_injective ((trace_conjTranspose_mul_self_eq_zero_iff).mp h)

end SymPlGH.Evaluation.Odd.Fine
