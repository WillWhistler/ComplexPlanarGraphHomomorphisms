module

public import SymPlGH.Paper.DiamondDiagonalEntries

/-!
# Annihilators read on the diamond of a nonnegative matrix

Lemma 32.1(b) of the paper without positive semidefiniteness. Let `X` be a partition of the
indices and `Y` a real matrix with nonnegative entries such that `Y(y, y') ≠ 0` exactly when `y`
and `y'` lie in one part of `X`. Then:

* `realOppositeDiamond_eq_diagonal_iff_dual_of_nonneg`: `◇(Y)(a, a')` equals the diagonal entry
  of `◇(Y)` if and only if `a` and `a'` lie in one part of the annihilator `ann(X)`
  (`hadamardColumnDual`);
* `realOppositeDiamond_sameRow_iff_dual_of_nonneg`: two rows of `◇(Y)` are equal if and only if
  their indices lie in one part of `ann(X)`.

The diagonal entry of `◇(Y)` is the sum of the entries of `Y`, and `◇(Y)(a, a')` is
`∑ Y(y, y') r(y) conj r(y')` for the ratio vector `r` of the rows `a` and `a'`, whose entries
have absolute value one. Its real part is at most the sum of the entries of `Y`, with equality
exactly when `r` is constant on the parts of `X`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AnnihilatorsNonneg

open SymPlGH.TwoSorted SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The ratio vector of the rows `j` and `l`. -/
def ratioVec (H : Matrix C C ℂ) (j l : C) (a : C) : ℂ := H a j * star (H a l)

theorem ratioVec_unit (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (j l a : C) :
    star (ratioVec H j l a) * ratioVec H j l a = 1 := by
  have h1 := Unitary.star_mul_self_of_mem (hadamard.apply_mem a j)
  have h2 := Unitary.mul_star_self_of_mem (hadamard.apply_mem a l)
  simp only [ratioVec, star_mul', star_star]
  linear_combination (H a l * star (H a l)) * h1 + h2

omit [DecidableEq C] in
theorem oppositeDiamond_eq_ratio (H : Matrix C C ℂ) (Y : Matrix C C ℝ) (j l : C) :
    oppositeDiamond H Y j l =
      ∑ a, ∑ b, (Y a b : ℂ) * (ratioVec H j l a * star (ratioVec H j l b)) := by
  rw [oppositeDiamond_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [ratioVec, star_mul', star_star]
  ring

/-- For two numbers of absolute value one, the real part of `u conj v` is at most `1`, with
equality exactly when `u = v`. -/
theorem re_mul_conj_le {u v : ℂ} (hu : star u * u = 1) (hv : star v * v = 1) :
    (u * star v).re ≤ 1 ∧ ((u * star v).re = 1 ↔ u = v) := by
  have hnu : Complex.normSq u = 1 := by
    have : ((Complex.normSq u : ℝ) : ℂ) = 1 := by rw [← Complex.mul_conj, mul_comm]; exact hu
    exact_mod_cast this
  have hnv : Complex.normSq v = 1 := by
    have : ((Complex.normSq v : ℝ) : ℂ) = 1 := by rw [← Complex.mul_conj, mul_comm]; exact hv
    exact_mod_cast this
  -- `|u - v|² = 2 - 2 Re(u conj v)`
  have key : Complex.normSq (u - v) = 2 - 2 * (u * star v).re := by
    rw [Complex.normSq_sub, hnu, hnv]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨by nlinarith [Complex.normSq_nonneg (u - v)], ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : Complex.normSq (u - v) = 0 := by rw [key, h]; ring
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)
  · subst h
    have : Complex.normSq (u - u) = 0 := by simp
    rw [key] at this
    linarith

/-- **Entries equal to the diagonal, for a nonnegative `Y`** (Lemma 32.1(b), second
assertion). -/
theorem realOppositeDiamond_eq_diagonal_iff_dual_of_nonneg (H : Matrix C C ℂ)
    (hadamard : H.IsHadamard) (Y : Matrix C C ℝ) (nonneg : ∀ y y', 0 ≤ Y y y')
    (X : Setoid C) (support : ∀ y y', Y y y' ≠ 0 ↔ X.r y y') (a a' : C) :
    realOppositeDiamond H Y a a' = realOppositeDiamond H Y a a ↔
      (hadamardColumnDual H hadamard X).r a a' := by
  rw [realOppositeDiamond_diagonal H Y hadamard a]
  have hre : realOppositeDiamond H Y a a' =
      ∑ y, ∑ y', Y y y' * (ratioVec H a a' y * star (ratioVec H a a' y')).re := by
    unfold realOppositeDiamond
    rw [oppositeDiamond_eq_ratio, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Complex.re_ofReal_mul]
  have hle : ∀ y y', Y y y' * (ratioVec H a a' y * star (ratioVec H a a' y')).re ≤ Y y y' :=
    fun y y' => by
      have := (re_mul_conj_le (ratioVec_unit H hadamard a a' y)
        (ratioVec_unit H hadamard a a' y')).1
      nlinarith [nonneg y y']
  -- the dual relation as equality of the ratio vector on the parts
  have hdual : (hadamardColumnDual H hadamard X).r a a' ↔
      ∀ y y', X.r y y' → ratioVec H a a' y = ratioVec H a a' y' := by
    change (∀ y y', X.r y y' → diamondColumnPhase H a' a y = diamondColumnPhase H a' a y') ↔ _
    refine forall_congr' fun y => forall_congr' fun y' => imp_congr_right fun _ => ?_
    simp only [diamondColumnPhase, ratioVec]
    constructor
    · intro h
      have := congrArg star h
      simpa only [star_mul', star_star, mul_comm] using this
    · intro h
      have := congrArg star h
      simpa only [star_mul', star_star, mul_comm] using this
  rw [hre, hdual]
  constructor
  · intro heq y y' hyy'
    -- every term attains its bound
    have hsum : ∑ y, ∑ y', (Y y y' - Y y y' *
        (ratioVec H a a' y * star (ratioVec H a a' y')).re) = 0 := by
      simp only [Finset.sum_sub_distrib, heq, sub_self]
    have hnn : ∀ y y', 0 ≤ Y y y' - Y y y' *
        (ratioVec H a a' y * star (ratioVec H a a' y')).re := fun y y' => by
      linarith [hle y y']
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      Finset.sum_nonneg fun y' _ => hnn y y')).mp hsum y (Finset.mem_univ y)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hnn y y')).mp h1 y'
      (Finset.mem_univ y')
    have hY : Y y y' ≠ 0 := (support y y').mpr hyy'
    have hre1 : (ratioVec H a a' y * star (ratioVec H a a' y')).re = 1 := by
      have : Y y y' * (1 - (ratioVec H a a' y * star (ratioVec H a a' y')).re) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hY
      · linarith
    exact ((re_mul_conj_le (ratioVec_unit H hadamard a a' y)
      (ratioVec_unit H hadamard a a' y')).2).mp hre1
  · intro hconst
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    by_cases hyy' : X.r y y'
    · rw [hconst y y' hyy', ((re_mul_conj_le (ratioVec_unit H hadamard a a' y')
        (ratioVec_unit H hadamard a a' y')).2).mpr rfl, mul_one]
    · have : Y y y' = 0 := by
        by_contra h
        exact hyy' ((support y y').mp h)
      rw [this, zero_mul]

/-- **Equal rows of the diamond of a nonnegative `Y`** (Lemma 32.1(b), first assertion): two
rows of `◇(Y)` are equal if and only if their indices lie in one part of `ann(X)`. -/
theorem realOppositeDiamond_sameRow_iff_dual_of_nonneg (H : Matrix C C ℂ)
    (hadamard : H.IsHadamard) (Y : Matrix C C ℝ) (nonneg : ∀ y y', 0 ≤ Y y y')
    (X : Setoid C) (support : ∀ y y', Y y y' ≠ 0 ↔ X.r y y') (a a' : C) :
    realOppositeDiamond H Y a = realOppositeDiamond H Y a' ↔
      (hadamardColumnDual H hadamard X).r a a' := by
  have hdiag := realOppositeDiamond_eq_diagonal_iff_dual_of_nonneg H hadamard Y nonneg X support
  constructor
  · intro hrow
    refine (hdiag a a').mp ?_
    rw [congrFun hrow a', SymPlGH.Paper.DiamondDiagonal.realOppositeDiamond_diagonal_eq H hadamard
      Y a' a]
  · intro hd
    -- the ratio vector of `a, a'` is constant on the parts of `X`
    have hconst : ∀ y y', X.r y y' → ratioVec H a a' y = ratioVec H a a' y' := by
      have h := ((hdiag a a').mpr hd)
      intro y y' hyy'
      have := ((hdiag a a').mp h)
      change ∀ y y', X.r y y' → diamondColumnPhase H a' a y = diamondColumnPhase H a' a y' at this
      have e := congrArg star (this y y' hyy')
      simpa only [diamondColumnPhase, ratioVec, star_mul', star_star, mul_comm] using e
    funext k
    unfold realOppositeDiamond
    congr 1
    rw [oppositeDiamond_eq_ratio, oppositeDiamond_eq_ratio]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    by_cases hyy' : X.r y y'
    · -- `r_{a k} = r_{a a'} r_{a' k}` entrywise
      have split : ∀ x, ratioVec H a k x = ratioVec H a a' x * ratioVec H a' k x := by
        intro x
        have hu := Unitary.star_mul_self_of_mem (hadamard.apply_mem x a')
        simp only [ratioVec]
        linear_combination (-(H x a * star (H x k))) * hu
      rw [split y, split y', star_mul', hconst y y' hyy']
      have hu := ratioVec_unit H hadamard a a' y'
      linear_combination (↑(Y y y') * ratioVec H a' k y * star (ratioVec H a' k y')) * hu
    · have : Y y y' = 0 := by
        by_contra h
        exact hyy' ((support y y').mp h)
      simp [this]

end SymPlGH.Paper.AnnihilatorsNonneg
