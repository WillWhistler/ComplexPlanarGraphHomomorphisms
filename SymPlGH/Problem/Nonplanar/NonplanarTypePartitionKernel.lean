module

public import SymPlGH.Problem.Nonplanar.NonplanarTwoRowPrefix
public import SymPlGH.Problem.Nonplanar.NonplanarPhaseRows

/-!
# The actual Type Partition prefix kernel

The phase Gram kernel is actual. A fixed Hadamard power is a common
nonzero scalar times its support indicator. Summing the two suffix
blocks therefore realizes, up to that same scalar, the integer matrix
that counts pairs of extensions with nonzero phase Gram entry.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

variable {d front suffix : ℕ}

/-- The first Gram kernel associated to a realizable function whose
row consists of `front + suffix` domain variables. -/
noncomputable def nonplanarPhaseGram
    (P : Statement.Presentation d)
    (f : (Fin ((front + suffix) + 1) → Fin d) → P.K) :
    (Fin ((front + suffix) + (front + suffix)) → Fin d) → P.K :=
  nonplanarCrossGramKernel f
    (fun assignment =>
      f assignment ^ (rootExponentOfPresentation P - 1))

/-- Number of pairs of suffix assignments for which the phase Gram
entry of the corresponding two complete rows is nonzero. -/
noncomputable def nonplanarPhasePairCount
    (P : Statement.Presentation d)
    (f : (Fin ((front + suffix) + 1) → Fin d) → P.K)
    (a b : Fin front → Fin d) : ℕ :=
  ∑ u : Fin suffix → Fin d,
    ∑ v : Fin suffix → Fin d,
      if nonplanarPhaseGram P f
          (Fin.append (Fin.append a u) (Fin.append b v)) = 0
      then 0 else 1

/-- A nonzero row supplies a nonzero diagonal phase Gram entry. -/
theorem NonplanarRealizable.phaseGram_diagonal_nonzero
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f)
    (row : Fin (front + suffix) → Fin d)
    (colour : Fin d)
    (hentry : f (Fin.snoc row colour) ≠ 0) :
    nonplanarPhaseGram P f (Fin.append row row) ≠ 0 := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  have hsupport :
      (nonplanarRowSupport f row).Nonempty :=
    ⟨colour, (mem_nonplanarRowSupport f row colour).mpr hentry⟩
  have hdiag := hf.phaseGramKernel_diagonal P L hfinite
    (Fin.snoc row colour) hentry row
  change nonplanarPhaseGram P f (Fin.append row row) = _ at hdiag
  rw [hdiag]
  exact mul_ne_zero
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hsupport).ne')
    (pow_ne_zero _ hentry)

/-- The powered phase Gram after summing two suffixes is an actual
nonplanar function on the two front blocks. -/
theorem NonplanarRealizable.phase_prefix_kernel
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f) :
    NonplanarRealizable L (front + front)
      (nonplanarTwoRowPrefixSum
        (fun assignment =>
          nonplanarPhaseGram P f assignment ^
            rootExponentOfPresentation P)) := by
  have hphase : NonplanarRealizable L
      ((front + suffix) + (front + suffix))
      (nonplanarPhaseGram P f) :=
    hf.phase_gram_kernel P L
  exact (hphase.pointwisePow L
    (rootExponentOfPresentation P)).two_row_prefix_sum L

/-- The actual prefix kernel is the nonzero scalar from one diagonal
entry times the integer pair count, at every pair of front assignments. -/
theorem NonplanarRealizable.phasePrefixKernel_eq_count
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f)
    (row : Fin (front + suffix) → Fin d)
    (colour : Fin d)
    (hentry : f (Fin.snoc row colour) ≠ 0)
    (a b : Fin front → Fin d) :
    nonplanarTwoRowPrefixSum
        (fun assignment =>
          nonplanarPhaseGram P f assignment ^
            rootExponentOfPresentation P)
        (Fin.append a b) =
      (nonplanarPhasePairCount P f a b : P.K) *
        (nonplanarPhaseGram P f (Fin.append row row) ^
          rootExponentOfPresentation P) := by
  classical
  let phase := nonplanarPhaseGram P f
  let scalar := phase (Fin.append row row) ^
    rootExponentOfPresentation P
  have hphase : NonplanarRealizable L
      ((front + suffix) + (front + suffix)) phase :=
    hf.phase_gram_kernel P L
  have hdiag : phase (Fin.append row row) ≠ 0 :=
    hf.phaseGram_diagonal_nonzero P L hfinite row colour hentry
  have hpower :=
    (hphase.power_eq_scalar_support P L hfinite
      (Fin.append row row) hdiag).2.2
  rw [nonplanarTwoRowPrefixSum_append]
  have hterm (u v : Fin suffix → Fin d) :
      phase (Fin.append (Fin.append a u)
        (Fin.append b v)) ^ rootExponentOfPresentation P =
      (if phase (Fin.append (Fin.append a u)
          (Fin.append b v)) = 0
        then (0 : P.K) else 1) * scalar := by
    rw [hpower]
    split_ifs <;> simp [scalar]
  calc
    (∑ u : Fin suffix → Fin d,
        ∑ v : Fin suffix → Fin d,
          phase (Fin.append (Fin.append a u)
            (Fin.append b v)) ^ rootExponentOfPresentation P) =
      ∑ u : Fin suffix → Fin d,
        ∑ v : Fin suffix → Fin d,
          (if phase (Fin.append (Fin.append a u)
              (Fin.append b v)) = 0
            then (0 : P.K) else 1) * scalar := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact hterm u v
    _ = (nonplanarPhasePairCount P f a b : P.K) * scalar := by
      simp only [nonplanarPhasePairCount, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
        Finset.sum_mul]
      rfl

/-- Finite type forces all positive entries of the actual
Type Partition pair-count matrix to be equal. The count itself is
realized up to the same explicit nonzero scalar at every entry. -/
theorem NonplanarRealizable.phasePairCount_flat_on_positive
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin ((front + suffix) + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L ((front + suffix) + 1) f)
    (row : Fin (front + suffix) → Fin d)
    (colour : Fin d)
    (hentry : f (Fin.snoc row colour) ≠ 0)
    (a b c e : Fin front → Fin d)
    (hab : 0 < nonplanarPhasePairCount P f a b)
    (hce : 0 < nonplanarPhasePairCount P f c e) :
    nonplanarPhasePairCount P f a b =
      nonplanarPhasePairCount P f c e := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  let raw := nonplanarTwoRowPrefixSum
    (fun assignment =>
      nonplanarPhaseGram P f assignment ^
        rootExponentOfPresentation P)
  let scalar := nonplanarPhaseGram P f (Fin.append row row) ^
    rootExponentOfPresentation P
  have hscalar : scalar ≠ 0 :=
    pow_ne_zero _
      (hf.phaseGram_diagonal_nonzero
        P L hfinite row colour hentry)
  have hraw : NonplanarRealizable L (front + front) raw :=
    hf.phase_prefix_kernel P L
  have habValue : raw (Fin.append a b) =
      (nonplanarPhasePairCount P f a b : P.K) * scalar :=
    hf.phasePrefixKernel_eq_count P L hfinite
      row colour hentry a b
  have hceValue : raw (Fin.append c e) =
      (nonplanarPhasePairCount P f c e : P.K) * scalar :=
    hf.phasePrefixKernel_eq_count P L hfinite
      row colour hentry c e
  have habNonzero : raw (Fin.append a b) ≠ 0 := by
    rw [habValue]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hab.ne') hscalar
  have hceNonzero : raw (Fin.append c e) ≠ 0 := by
    rw [hceValue]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hce.ne') hscalar
  obtain ⟨k, hk, hroot⟩ :=
    NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
      L hfinite hraw habNonzero hceNonzero
  apply naturalScaledRatio_rootOfUnity_eq
    (K := P.K) scalar hscalar hce.ne'
  exact ⟨k, hk, by
    simpa only [habValue, hceValue, mul_comm] using hroot⟩

end SymPlGH.Problem
