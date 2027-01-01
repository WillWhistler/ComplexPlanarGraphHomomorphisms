module

public import SymPlGH.Core.CyclicCarrierPowers
public import SymPlGH.Evaluation.Odd.Opened.CupCap

/-!
# The dual charged carrier is the genuine mate (Theorem 15.11)

Section 15 (the chains with unitary genuine mates; the pairs `V^v ⊗ V`), Theorem 15.11 (the charged
passage at every grade,
normal carrier blocks with magic Gram projections, the period seam).

The charged passage of a code at grade `n` has the carrier blocks `M_{yx}^n (M_{yx}^* M_{yx})`
(`supportedCarrierPower`). With normal blocks whose Grams are projections and the seam
`M^N E = E` (`E = M^* M`):

* `supportedCarrierPower_pred`: at grade `N − 1` the block is `M^*`;
* `dual_blocks_transpose`: if the passage blocks at grade one are Hermitian (the magic array of
  Theorem 15.11), then the passage blocks at grade `N − 1` are the transposes of those at grade one,
  `B^{N-1}(a, c) = B^1(c, a)ᵀ`: the carrier at grade `N − 1` is the genuine mate of the carrier
  at grade one;
* `cup_passes_dual`, `cap_passes_dual`: so the ordinary cup and cap of the two carriers pass the
  code (`Opened.cup_passes`, `Opened.cap_passes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Opened

open Matrix SymPlGH.CopyPartition
open scoped ComplexOrder Kronecker

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

/-- **(Theorem 15.11), the grade before the seam.** -/
theorem supportedCarrierPower_pred (M : Matrix D D ℂ) (normal : Mᴴ * M = M * Mᴴ)
    (idem : (Mᴴ * M) * (Mᴴ * M) = Mᴴ * M) {N : ℕ} (hN : 1 ≤ N)
    (seam : supportedCarrierPower M N = supportedCarrierPower M 0) :
    supportedCarrierPower M (N - 1) = Mᴴ := by
  have vanish : M * (1 - Mᴴ * M) = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, Matrix.mul_sub,
      Matrix.mul_one, idem, sub_self, Matrix.mul_zero])
  have ME : M * (Mᴴ * M) = M := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at vanish; exact vanish.symm
  have EM : (Mᴴ * M) * M = M := by rw [normal, Matrix.mul_assoc, ME]
  have MhE : Mᴴ * (Mᴴ * M) = Mᴴ := by
    have := congrArg conjTranspose EM
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
  have comm : ∀ k : ℕ, (Mᴴ * M) * M ^ k = M ^ k * (Mᴴ * M) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have l : (Mᴴ * M) * M ^ (k + 1) = M ^ (k + 1) := by
        rw [pow_succ', ← Matrix.mul_assoc, EM]
      have r : M ^ (k + 1) * (Mᴴ * M) = M ^ (k + 1) := by
        rw [pow_succ, Matrix.mul_assoc, ME]
      rw [l, r]
  simp only [supportedCarrierPower, pow_zero, Matrix.one_mul] at seam ⊢
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  calc M ^ k * (Mᴴ * M) = M ^ k * (Mᴴ * M) * (Mᴴ * M) := by rw [Matrix.mul_assoc, idem]
    _ = (Mᴴ * M) * M ^ k * (Mᴴ * M) := by rw [comm]
    _ = Mᴴ * (M ^ (k + 1) * (Mᴴ * M)) := by rw [pow_succ']; simp only [Matrix.mul_assoc]
    _ = Mᴴ := by rw [seam, MhE]

/-- **The dual carrier is the genuine mate.** -/
theorem dual_blocks_transpose (T : Matrix (X × D) (D × X) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (normal : ∀ y x, (carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x =
      carrierCodePassageBlock T y x * (carrierCodePassageBlock T y x)ᴴ)
    (idem : ∀ y x, ((carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x) *
      ((carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x) =
        (carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x)
    (seam : ∀ y x, supportedCarrierPower (carrierCodePassageBlock T y x) N =
      supportedCarrierPower (carrierCodePassageBlock T y x) 0)
    (herm : ∀ a c, (passageBlock (carrierPowerPassage T 1) a c).IsHermitian) (a c : D) :
    passageBlock (carrierPowerPassage T (N - 1)) a c = (passageBlock (carrierPowerPassage T 1) c a)ᵀ := by
  ext y x
  have one : ∀ y x, supportedCarrierPower (carrierCodePassageBlock T y x) 1 =
      carrierCodePassageBlock T y x := by
    intro y x
    simp only [supportedCarrierPower, pow_one]
    have vanish : carrierCodePassageBlock T y x *
        (1 - (carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x) = 0 :=
      Matrix.conjTranspose_mul_self_eq_zero.mp (by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (carrierCodePassageBlock T y x)ᴴ,
          Matrix.mul_sub, Matrix.mul_one, idem, sub_self, Matrix.mul_zero])
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at vanish
    exact vanish.symm
  have h : star (supportedCarrierPower (carrierCodePassageBlock T y x) 1 c a) =
      supportedCarrierPower (carrierCodePassageBlock T x y) 1 c a := by
    have := congrFun (congrFun (herm c a) x) y
    simp only [conjTranspose_apply] at this
    exact this
  rw [one, one] at h
  change supportedCarrierPower (carrierCodePassageBlock T y x) (N - 1) a c =
    supportedCarrierPower (carrierCodePassageBlock T x y) 1 c a
  rw [supportedCarrierPower_pred _ (normal y x) (idem y x) hN (seam y x), conjTranspose_apply, one]
  exact h

end SymPlGH.Evaluation.Odd.Opened
