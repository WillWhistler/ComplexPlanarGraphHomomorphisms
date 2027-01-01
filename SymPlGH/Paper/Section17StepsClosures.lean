module

public import SymPlGH.Paper.Section17StepsAtNumbers
public import SymPlGH.Paper.Section13StepsClosedValue

/-!
# Lemma 17.12: closures

A string of colour wires is a carrier `Y` of the family of codes whose cup is carried across by the
passage of the algebra of numberings `𝒩` (`StepsNumbering.CupPasses`). The closure of a map `X` of
`𝒩 ⊗ Y` is `clos(X) = ∑_y (1 ⊗ y^*) X (· ⊗ y)` (`StepsNumbering.closedValue`).

A **base point** is the unit `e` of a simple summand of `𝒩`: a nonzero central projection on whose
summand every central element acts by a number, its character `ρ_e` (`BasePoint`). Its dimension
`s_e² = dim e𝒩` is the trace of the multiplication by `e` on `𝒩`.

`closures`: for a map `X` that commutes with both actions, `clos(X)` is the multiplication by a
central element `ζ`; at every base point `e`, `ρ_e(ζ) s_e² = tr(X | e𝒩 ⊗ Y)`; and the closure at a
base point is a positive functional, which vanishes on `X^* X` only if `X` vanishes on `e𝒩 ⊗ Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ComplexOrder

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A base point**: the unit `e` of a simple summand of `𝒩`, a nonzero central projection on whose
summand every central element `c` acts by a number, `e c = ρ_e(c) e`. -/
def BasePoint (e : (Fin (n + 2) → F.X s) → ℂ) : Prop :=
  IsCentralProjection F s n e ∧ e ≠ 0 ∧
    ∀ c, IsCentral F s n c → ∃ r : ℂ, prod F s n e c = r • e

theorem leftMulM_smul (r : ℂ) (w : (Fin (n + 2) → F.X s) → ℂ) :
    leftMulM (F.regularMul s n) (r • w) = r • leftMulM (F.regularMul s n) w := by
  ext k' k
  simp only [leftMulM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The unit of `𝒩` lies in `𝒩`. -/
theorem inN_unit : InN F s n (F.regularUnit s n) := by
  have h : F.regularProjection s n *ᵥ (∑ δ, iota F s n 0 δ) = ∑ δ, iota F s n 0 δ := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun δ _ => regularProjection_iota F s n 0 δ
  rw [sum_iota] at h
  exact h

/-- The multiplication by `e` applied to the unit of `𝒩` is `e`. -/
theorem leftMulM_proj_unit (e : (Fin (n + 2) → F.X s) → ℂ) (heN : InN F s n e) :
    (leftMulM (F.regularMul s n) e * F.regularProjection s n) *ᵥ F.regularUnit s n = e := by
  rw [← Matrix.mulVec_mulVec, show F.regularProjection s n *ᵥ F.regularUnit s n = F.regularUnit s n
    from inN_unit F s n]
  conv_rhs => rw [← prod_unit F s n e heN]
  funext k
  simp only [leftMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, prod, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The dimension of a base point is a positive real: the trace of a nonzero orthogonal projection. -/
theorem basePoint_dim_pos (e : (Fin (n + 2) → F.X s) → ℂ) (he : BasePoint F s n e) :
    0 < (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace := by
  obtain ⟨⟨⟨heN, _⟩, hherm, hidem⟩, hne, _⟩ := he
  set Pm := leftMulM (F.regularMul s n) e * F.regularProjection s n
  have hP : Pm ≠ 0 := by
    intro h0
    apply hne
    have h1 : Pm *ᵥ F.regularUnit s n = e := leftMulM_proj_unit F s n e heN
    rw [h0, Matrix.zero_mulVec] at h1
    exact h1.symm
  have htr : Pm.trace = (Pmᴴ * Pm).trace := by rw [hherm, hidem]
  rw [htr]
  refine lt_of_le_of_ne (Matrix.PosSemidef.trace_nonneg (Matrix.posSemidef_conjTranspose_mul_self Pm)) ?_
  intro h
  exact hP (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm)

/-- **Lemma 17.12 (closures).** Let `Y` be a string of colour wires, a carrier whose cup the
passage of `𝒩` carries across, and `X` a map of `𝒩 ⊗ Y` that commutes with both actions. Then the
closure `clos(X)` commutes with both actions of `𝒩`: it is the multiplication by a central element
`ζ = clos(X) 1_𝒩`; and at every base point `e`, with dimension `s_e² = dim e𝒩`,
`ρ_e(ζ) = s_e⁻² tr(X | e𝒩 ⊗ Y)`. The closure at a base point is a positive functional on the maps
that commute with both actions, and it vanishes on `X^* X` only if `X` vanishes on `e𝒩 ⊗ Y`. -/
theorem closures (P : F.Carrier Y) (hcup : CupPasses F s n P) :
    (∀ X : Matrix ((Fin (n + 2) → F.X s) × Y) ((Fin (n + 2) → F.X s) × Y) ℂ,
      CommutesBoth F s n (P.pass s) (P.pass s) X →
      IsCentral F s n (closedValue F s n X *ᵥ F.regularUnit s n) ∧
      closedValue F s n X =
        leftMulM (F.regularMul s n) (closedValue F s n X *ᵥ F.regularUnit s n) * F.regularProjection s n ∧
      ∀ e, BasePoint F s n e →
        0 < (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace ∧
        ∃ ρ : ℂ, prod F s n e (closedValue F s n X *ᵥ F.regularUnit s n) = ρ • e ∧
          ρ = (X * leftAct F s n e).trace /
            (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace) ∧
    (∀ T : Matrix ((Fin (n + 2) → F.X s) × Y) ((Fin (n + 2) → F.X s) × Y) ℂ,
      CommutesBoth F s n (P.pass s) (P.pass s) T → T.PosSemidef →
      ∀ e, BasePoint F s n e → ∀ ρ : ℂ, prod F s n e (closedValue F s n T *ᵥ F.regularUnit s n) = ρ • e →
        0 ≤ ρ ∧ ∀ X : Matrix ((Fin (n + 2) → F.X s) × Y) ((Fin (n + 2) → F.X s) × Y) ℂ,
          T = Xᴴ * X → ρ = 0 → X * leftAct F s n e = 0) := by
  have trace_lm : ∀ (e : (Fin (n + 2) → F.X s) → ℂ) (ρ : ℂ),
      (leftMulM (F.regularMul s n) (ρ • e) * F.regularProjection s n).trace =
        ρ * (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace := by
    intro e ρ
    rw [leftMulM_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨fun X hX => ?_, fun T hT hpos e he ρ hρ => ?_⟩
  · obtain ⟨hcen, hcl, htr⟩ := closure F s n P hcup X hX
    refine ⟨hcen, hcl, fun e he => ⟨basePoint_dim_pos F s n e he, ?_⟩⟩
    obtain ⟨r, hr⟩ := he.2.2 _ hcen
    refine ⟨r, hr, ?_⟩
    have hpos := basePoint_dim_pos F s n e he
    rw [htr e he.1.1, hr, trace_lm, mul_div_assoc, div_self (ne_of_gt hpos), mul_one]
  · obtain ⟨hnn, hzero⟩ := closure_nonneg F s n P hcup T hT hpos e he.1
    have hd := basePoint_dim_pos F s n e he
    rw [hρ, trace_lm] at hnn hzero
    refine ⟨?_, fun X hTX hρ0 => ?_⟩
    · set d := (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace
      have hdre : 0 < d.re := (Complex.pos_iff.mp hd).1
      have hdim : d.im = 0 := (Complex.pos_iff.mp hd).2.symm
      have hn1 : 0 ≤ (ρ * d).re := (Complex.nonneg_iff.mp hnn).1
      have hn2 : (ρ * d).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
      rw [Complex.mul_re, hdim, mul_zero, sub_zero] at hn1
      rw [Complex.mul_im, hdim, mul_zero, zero_add] at hn2
      refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
      · exact nonneg_of_mul_nonneg_left hn1 hdre
      · exact ((mul_eq_zero.mp hn2).resolve_right (ne_of_gt hdre)).symm
    · have hT0 := hzero (by rw [hρ0, zero_mul])
      rw [hTX] at hT0
      have h2 : (X * leftAct F s n e)ᴴ * (X * leftAct F s n e) = 0 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hT0, Matrix.mul_zero]
      exact Matrix.conjTranspose_mul_self_eq_zero.mp h2

end SymPlGH.Paper.Section17Steps
