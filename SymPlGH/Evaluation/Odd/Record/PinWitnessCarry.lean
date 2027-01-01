module

public import SymPlGH.Evaluation.Odd.Record.PinCrossLineWeighted
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyKappa

/-!
# Reader factors carrying the exterior pin (Lemmas 13.19 and 15.17)

Lemma 13.19 (pins as factors of the regular algebra, interleaved with the reference factors),
Lemma 15.17.

For orthogonal pin factors `ρ_r ρ_s = δ_(r s) ρ_r` the reference factors `A_x` are refined to `A_x ρ_r`, indexed by
the pin `r` and the coordinate `x`. The pins cross the refined factors with the coefficients of the crossing of the
pins with the `A_x` at the pin `r` (`pin_cross_carry`); the host word moves the refined factors by the product of the
moves of `A_x` and of `ρ_r` (`moves_carry`); and the pinwise law weighted by the refined factors reduces to the law
at the same pin (`weighted_law_carry`): the products `A_x ρ_r ρ_(s')` vanish for `r ≠ s'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {Rg Λ T : Type} [Fintype Rg] [DecidableEq Rg] [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]

/-- The coefficients of the crossing of the pins with the factors carrying the exterior pin. -/
def carryCoeff (d : T → Λ → Λ → T → ℂ) (s : T) (rz : T × Λ) (rx : T × Λ) (s' : T) : ℂ :=
  if rx.1 = rz.1 ∧ s' = rz.1 then d s rz.2 rx.2 rz.1 else 0

/-- **The pins cross the factors carrying the exterior pin**: from `ρ_s A_z = ∑_(x, s') d_(s z x s') A_x ρ_(s')` and
orthogonal pins, `ρ_s (A_z ρ_r) = ∑_((r', x), s') c'_(s (r z) (r' x) s') (A_x ρ_(r')) ρ_(s')`. -/
theorem pin_cross_carry (A : Λ → Matrix Rg Rg ℂ) (ρ : T → Matrix Rg Rg ℂ) (d : T → Λ → Λ → T → ℂ)
    (hc : ∀ s z, ρ s * A z = ∑ x, ∑ s', d s z x s' • (A x * ρ s'))
    (horth : ∀ s r, ρ s * ρ r = if s = r then ρ r else 0) (s : T) (rz : T × Λ) :
    ρ s * (A rz.2 * ρ rz.1) =
      ∑ rx : T × Λ, ∑ s', carryCoeff d s rz rx s' • (A rx.2 * ρ rx.1 * ρ s') := by
  have L : ρ s * (A rz.2 * ρ rz.1) = ∑ x, d s rz.2 x rz.1 • (A x * ρ rz.1) := by
    rw [← Matrix.mul_assoc, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_eq_single rz.1 (fun s' _ h => by
        rw [Matrix.smul_mul, Matrix.mul_assoc, horth]; simp [h])
      (fun h => absurd (Finset.mem_univ _) h), Matrix.smul_mul, Matrix.mul_assoc, horth]
    simp
  rw [L, Fintype.sum_prod_type, Finset.sum_eq_single rz.1 (fun r' _ h => Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun s' _ => by simp [carryCoeff, h]) (fun h => absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single rz.1 (fun s' _ h => by simp [carryCoeff, h]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [carryCoeff, Matrix.mul_assoc, horth]

/-- **The host word moves the factors carrying the exterior pin by the product of the moves.** -/
theorem moves_carry {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : RefPassage Rg Y ℂ) (A : Λ → Matrix Rg Rg ℂ)
    (ρ : T → Matrix Rg Rg ℂ) (Bm : Λ → Λ → Matrix Y Y ℂ) (Pm : T → T → Matrix Y Y ℂ)
    (hA : ∀ x, RecordDatum.rightCutMat Pc (A x) = ∑ z, A z ⊗ₖ Bm z x)
    (hρ : ∀ r, RecordDatum.rightCutMat Pc (ρ r) = ∑ r', ρ r' ⊗ₖ Pm r' r) (rx : T × Λ) :
    RecordDatum.rightCutMat Pc (A rx.2 * ρ rx.1) =
      ∑ rz : T × Λ, (A rz.2 * ρ rz.1) ⊗ₖ (Bm rz.2 rx.2 * Pm rz.1 rx.1) := by
  rw [← RecordDatum.rightCutMat_mul_rightCutMat, hA, hρ, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r' _ => (Matrix.mul_kronecker_mul _ _ _ _).symm
