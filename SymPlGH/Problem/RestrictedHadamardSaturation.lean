module

public import SymPlGH.Problem.HadamardRestrictedCorrelation
public import SymPlGH.Problem.OppositeDiamondTwinPhase
public import SymPlGH.Problem.Flat.FlatPowerSums

/-!
# Equality in the support bound for a restricted Hadamard sum

A Hadamard correlation supported on exactly the inverse fraction of
the retained positions uses all of its Parseval energy. On each
nonzero position, its summands attain the full unit-phase norm.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Matrix Classical

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Diamond column phases of a Hadamard matrix have modulus one. -/
theorem norm_diamondColumnPhase (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (i j a : C) :
    ‖diamondColumnPhase H i j a‖ = 1 := by
  have squared := normSq_diamondColumnPhase H hadamard i j a
  rw [Complex.normSq_eq_norm_sq] at squared
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using squared)

/-- If the Parseval support lower bound is tight, the conjugate
column products agree on the retained set at each active entry. -/
theorem restrictedColumnPhases_eq_of_saturatedSupport
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (T F : Finset C) (i : C)
    (zeroOff : ∀ j, j ∉ F → ∑ a ∈ T, diamondColumnPhase H j i a = 0)
    (size : F.card * T.card = Fintype.card C)
    (j : C) (live : j ∈ F) (a : C) (ha : a ∈ T) (b : C) (hb : b ∈ T) :
    diamondColumnPhase H j i a = diamondColumnPhase H j i b := by
  let corr (j : C) := ∑ a ∈ T, diamondColumnPhase H j i a
  have energy : (∑ j, Complex.normSq (corr j)) = (Fintype.card C : ℝ) * T.card := by
    simpa only [corr, diamondColumnPhase, Matrix.conjTranspose_apply, star_star, mul_comm]
      using sum_normSq_restrictedHadamardRowCorrelation Hᴴ hadamard.conjTranspose T i
  have kept : (∑ j ∈ F, Complex.normSq (corr j)) = ∑ j, Complex.normSq (corr j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ outside
    simp only [corr, zeroOff j outside, Complex.normSq_zero]
  have bound (j : C) : ‖corr j‖ ≤ (T.card : ℝ) := calc
    _ ≤ ∑ a ∈ T, ‖diamondColumnPhase H j i a‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_diamondColumnPhase H hadamard, Finset.sum_const, nsmul_one]
  have upper (j : C) : Complex.normSq (corr j) ≤ (T.card : ℝ)^2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound j) 2
  have eq : (∑ j ∈ F, Complex.normSq (corr j)) = ∑ _ ∈ F, (T.card : ℝ)^2 := by
    rw [kept, energy, Finset.sum_const, nsmul_eq_mul]
    have read : (F.card : ℝ) * T.card = Fintype.card C := by exact_mod_cast size
    rw [← read]
    ring
  have squared := (Finset.sum_eq_sum_iff_of_le fun j _ => upper j).mp eq j live
  rw [Complex.normSq_eq_norm_sq] at squared
  have full := (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp squared
  let _ : Nonempty {x // x ∈ T} := ⟨⟨a,ha⟩⟩
  have read : ‖∑ x : {x // x ∈ T}, diamondColumnPhase H j i x.val‖ = Fintype.card {x // x ∈ T} := by
    simpa only [T.sum_coe_sort, Fintype.card_coe, corr] using full
  exact SymPlGH.eq_of_norm_sum_eq_card (fun x : {x // x ∈ T} => diamondColumnPhase H j i x.val)
    (fun x => norm_diamondColumnPhase H hadamard j i x.val)
    read ⟨a,ha⟩ ⟨b,hb⟩

end SymPlGH.TwoSorted
