module

public import SymPlGH.Paper.Section46WeightedCosets
public import SymPlGH.Paper.Section46WeightedBackward
public import SymPlGH.Paper.Section46WeightedRows
public import SymPlGH.Paper.Section46WeightedLattice

/-!
# The obstruction from the traces of words in reversible matrices
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {n h k : ℕ}

/-- A common trace-preserving reversal with the letter multipliers. -/
structure Reversible (A : Fin k → Matrix (Fin n) (Fin n) ℂ) where
  τ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ
  unit : τ 1 = 1
  mul : ∀ X Y, τ (X * Y) = τ Y * τ X
  tr : ∀ X, (τ X).trace = X.trace
  κ : Fin k → ℂˣ
  factor : ∀ i, τ (A i) * A i = (κ i : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

namespace Reversible
variable {A : Fin k → Matrix (Fin n) (Fin n) ℂ} (R : Reversible A)

theorem word (w : List (Fin k)) :
    R.τ (w.map A).prod * (w.map A).prod =
      ((w.map R.κ).prod : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  induction w with
  | nil => simp [R.unit]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, R.mul, Units.val_mul]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (R.τ _) (R.τ _), R.factor,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ih, smul_smul]

theorem power (S : Matrix (Fin n) (Fin n) ℂ) (p : ℕ) : R.τ (S ^ p) = R.τ S ^ p := by
  induction p with
  | zero => simp [R.unit]
  | succ p ih => rw [pow_succ, R.mul, ih, pow_succ']

/-- Reverse a word and divide by its multiplier. -/
def back (w : List (Fin k)) : Matrix (Fin n) (Fin n) ℂ :=
  (((w.map R.κ).prod)⁻¹ : ℂˣ).val • R.τ (w.map A).prod

theorem back_mul (w : List (Fin k)) : R.back w * (w.map A).prod = 1 := by
  rw [back, Matrix.smul_mul, R.word, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem trace_back (w : List (Fin k)) (p : ℕ) :
    ((R.back w) ^ p).trace = (((w.map R.κ).prod)⁻¹ : ℂˣ).val ^ p * ((w.map A).prod ^ p).trace := by
  rw [back, smul_pow, ← R.power, Matrix.trace_smul, R.tr, smul_eq_mul]

end Reversible

theorem wordPower {M : Type} [Monoid M] (w : List (Fin k)) (p : ℕ) (A : Fin k → M) :
    ((repeatWord w p).map A).prod = (w.map A).prod ^ p := by
  induction p with
  | zero => simp [repeatWord]
  | succ p ih =>
    rw [repeatWord, List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, pow_succ']
    exact congrArg ((w.map A).prod * ·) ih

/-- For sufficiently many rows the mixed word traces cannot be provided by families
with a common reversal in each summand. The multipliers in different summands need
not agree and all complex cancellations are allowed. -/
theorem no_reversible_words (hk : 2 * 8^h < k) {n : Fin h → ℕ}
    (c : Fin h → ℂ) (A : ∀ g, Fin k → Matrix (Fin (n g)) (Fin (n g)) ℂ)
    (R : ∀ g, Reversible (A g))
    (he : ∀ w : List (Fin k), w ≠ [] → ∑ g, c g * (w.map (A g)).prod.trace = rowTarget w) :
    False := by
  obtain ⟨w, hw, i, j, r, hij, hir, hjr, hc, L, hL, hu⟩ :=
    exists_lattice_word h k hk (fun g => (R g).κ)
  let S := fun g => (w.map (A g)).prod
  let T := fun g => (R g).back w
  let u := fun g => (w.map (R g).κ).prod⁻¹
  let f := fun p => rowTarget (repeatWord w p)
  have hfor (p : ℕ) (hp : 0 < p) : ∑ g, c g * (S g ^ p).trace = f p := by
    simpa only [S, wordPower, f] using he _ (repeatWord_ne_nil w p hw hp)
  have hper : ∀ p, f (p + 8) = f p := rowTarget_period w
  have hper' (p : ℕ) : f (7 * (p + 8)) = f (7 * p) := by
    rw [show 7 * (p + 8) = 7 * p + 8 + 8 + 8 + 8 + 8 + 8 + 8 by omega]
    simp only [hper]
  have hback := trace_backward c S T (fun g => (R g).back_mul w) f hper hfor
  have hfirst : f 1 = f (7 * 1) := by
    apply first_moment_eq_of_orbits c (fun g => nonzeroSpectrum (S g))
      (fun g _ hx => mem_nonzeroSpectrum_ne_zero (S g) hx) u hL
      (fun g => L.inv_mem (hu g)) f (fun p => f (7 * p)) hper hper'
    · intro p hp
      exact (spectralTest_pow c S hp).trans (hfor p hp)
    · intro p hp
      rw [← hback p hp]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← trace_pow_eq_sum_nonzeroSpectrum (S g) hp.ne']
      exact congrArg (c g * ·) ((R g).trace_back w p).symm
  exact rowTarget_asymmetry w i j r hij hir hjr hc hfirst

end SymPlGH.Paper.MatchgateCycles.Weighted

