module

public import SymPlGH.Hardness.Ordinary.Channel.Supports
public import SymPlGH.Problem.NonnegativeTensorTwinQuotient

/-!
# The two consequences of the theorem of Liu and Meng used by the channel

Theorem 33.4: for a nonnegative positive semidefinite matrix with constant positive
diagonal in the class of Liu and Meng (`NonnegativeClass`),

* its support is transitive (`supportTrans_of_nonnegativeClass`);
* its kernel annihilates the sums over its twin classes, the twin quotient
  being nonsingular (`kernel_of_nonnegativeClass`).

These are the fields `supportTrans` and `kernel` of a channel level.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For a nonnegative positive semidefinite matrix of the nonnegative class with constant positive
    diagonal, the support relation is transitive.
    Theorem 33.4 -/
theorem supportTrans_of_nonnegativeClass {A : Matrix ι ι ℝ} {c : ℝ} (c0 : 0 < c)
    (hd : ∀ a, A a a = c) (psd : A.PosSemidef) (nn : ∀ a b, 0 ≤ A a b)
    (NC : PlanarHom.Structures.NonnegativeClass A) (a b d : ι) (hab : A a b ≠ 0)
    (hbd : A b d ≠ 0) : A a d ≠ 0 := by
  obtain ⟨F, hF, -⟩ := nonnegativeClass_exists_support_and_invertibleTwinPullback A c c0 hd psd nn NC
  exact (hF a d).mpr (F.trans ((hF a b).mp hab) ((hF b d).mp hbd))

/-- For a nonnegative positive semidefinite matrix of the nonnegative class with constant positive
    diagonal, every kernel vector sums to zero over each class of equal rows.
    Theorem 33.4 -/
theorem kernel_of_nonnegativeClass {A : Matrix ι ι ℝ} {c : ℝ} (c0 : 0 < c)
    (hd : ∀ a, A a a = c) (psd : A.PosSemidef) (nn : ∀ a b, 0 ≤ A a b)
    (NC : PlanarHom.Structures.NonnegativeClass A) (z : ι → ℂ)
    (hz : A.map Complex.ofRealHom *ᵥ z = 0) (a : ι) :
    ∑ b, (if A a = A b then z b else 0) = 0 := by
  obtain ⟨-, -, I, _, Q, part, onto, hQ, hA⟩ :=
    nonnegativeClass_exists_support_and_invertibleTwinPullback A c c0 hd psd nn NC
  have h1 := (mulVec_eq_zero_iff_classAverage Q hQ part onto z).mp (by rw [← hA]; exact hz)
  have h2 := congrFun h1 a
  rw [classAverage_mulVec] at h2
  have card : (((matrixAverageClass (Setoid.ker part) a).card : ℝ)⁻¹ : ℂ) ≠ 0 := by
    have pos : 0 < (matrixAverageClass (Setoid.ker part) a).card :=
      Finset.card_pos.mpr ⟨a, (mem_matrixAverageClass _).mpr rfl⟩
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne'))
  have h3 := (mul_eq_zero.mp h2).resolve_left card
  simp only [fibreSum] at h3
  refine (Finset.sum_congr rfl fun b _ => ?_).trans h3
  have iff : A a = A b ↔ part b = part a := by
    constructor
    · intro h; rw [hA] at h; exact (part_eq_of_rows_eq Q hQ part onto h).symm
    · intro h; rw [hA]; funext y; simp [h]
  by_cases hb : part b = part a
  · rw [ite_eq_left (iff.mpr hb), ite_eq_left hb]
  · rw [ite_eq_right (mt iff.mp hb), ite_eq_right hb]

end SymPlGH.Hardness.Ordinary.Channel
