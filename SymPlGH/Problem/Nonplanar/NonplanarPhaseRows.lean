module

public import SymPlGH.Problem.Nonplanar.NonplanarGram
public import SymPlGH.Core.ComplexGramEquality

/-!
# Unit-magnitude rows under nonplanar finite type

A nonzero actual function is normalized at one nonzero pivot entry.
Every other nonzero normalized entry is a root of unity under the
square-arity finite-frame hypothesis, so its image under any complex
embedding has magnitude one. This supplies the exact squared-norm
calculation used with the phase Gram kernel.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

/-- A normalized nonzero entry has complex magnitude one. Zero entries
remain zero. No choice of a complex embedding is built into a
`Presentation`; the caller supplies one. -/
theorem NonplanarRealizable.normalizedEntry_complexNorm
    {d arity : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin arity → Fin d) → P.K}
    (hf : NonplanarRealizable L arity f)
    (pivot : Fin arity → Fin d) (hpivot : f pivot ≠ 0)
    (assignment : Fin arity → Fin d) :
    ‖embedding (f assignment / f pivot)‖ =
      if f assignment = 0 then 0 else 1 := by
  by_cases hzero : f assignment = 0
  · simp [hzero]
  · have hroot :=
      NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
        L hfinite hf hzero hpivot
    obtain ⟨k, hk, hpow⟩ := hroot
    have hmapped :
        (embedding (f assignment / f pivot)) ^ k = 1 := by
      have h := congrArg embedding hpow
      simpa using h
    simp only [ite_eq_right hzero]
    exact Complex.norm_eq_one_of_pow_eq_one hmapped hk.ne'

/-- The squared norm of a normalized row equals the cardinality of its
support, after any complex field embedding. -/
theorem NonplanarRealizable.normalizedRow_normSquare
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (pivot : Fin (n + 1) → Fin d) (hpivot : f pivot ≠ 0)
    (row : Fin n → Fin d) :
    (∑ colour : Fin d,
        ‖embedding (f (Fin.snoc row colour) / f pivot)‖ ^ 2) =
      ((nonplanarRowSupport f row).card : ℝ) := by
  classical
  have hterm (colour : Fin d) :
      ‖embedding (f (Fin.snoc row colour) / f pivot)‖ ^ 2 =
      if colour ∈ nonplanarRowSupport f row
      then (1 : ℝ) else 0 := by
    rw [hf.normalizedEntry_complexNorm P L hfinite
      embedding pivot hpivot (Fin.snoc row colour)]
    simp [nonplanarRowSupport]
  calc
    (∑ colour : Fin d,
        ‖embedding (f (Fin.snoc row colour) / f pivot)‖ ^ 2) =
      ∑ colour : Fin d,
        if colour ∈ nonplanarRowSupport f row
        then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro colour _
      exact hterm colour
    _ = ((nonplanarRowSupport f row).card : ℝ) := by
      have hfilter :
          (Finset.univ.filter (fun colour : Fin d =>
            colour ∈ nonplanarRowSupport f row)) =
              nonplanarRowSupport f row := by
        ext colour
        simp
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        hfilter, Finset.sum_const]
      simp

/-- The penultimate power in the phase Gram kernel becomes a complex
conjugate after normalizing by one common nonzero field entry. -/
theorem embeddedPhaseProduct_eq_innerTerm
    {K : Type*} [Field K]
    (embedding : K →+* ℂ)
    (pivot first second : K) (hpivot : pivot ≠ 0)
    (M : ℕ) (hM : 2 ≤ M)
    (hsecond : second = 0 ∨ (second / pivot) ^ M = 1) :
    embedding (first * second ^ (M - 1)) =
      embedding (pivot ^ M) *
        (embedding (first / pivot) *
          star (embedding (second / pivot))) := by
  have hMpos : 0 < M := by omega
  have hMpred : 0 < M - 1 := by omega
  have hfirst : embedding first =
      embedding pivot * embedding (first / pivot) := by
    rw [← map_mul]
    field_simp
  have hsecondEq : embedding second =
      embedding pivot * embedding (second / pivot) := by
    rw [← map_mul]
    field_simp
  rcases hsecond with hzero | hroot
  · subst second
    simp [hMpred.ne']
  have hmappedRoot : (embedding (second / pivot)) ^ M = 1 := by
    have h := congrArg embedding hroot
    simpa using h
  have hstar :
      (embedding (second / pivot)) ^ (M - 1) =
        star (embedding (second / pivot)) :=
    SymPlGH.complex_pow_pred_eq_star
      _ M hMpos hmappedRoot
  rw [map_mul, map_pow, hfirst, hsecondEq, mul_pow, hstar,
    map_pow]
  have hpow : (embedding pivot) ^ M =
      embedding pivot * (embedding pivot) ^ (M - 1) := by
    calc
      (embedding pivot) ^ M =
          (embedding pivot) ^ ((M - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
      _ = (embedding pivot) ^ (M - 1) * embedding pivot :=
        pow_succ _ _
      _ = embedding pivot * (embedding pivot) ^ (M - 1) :=
        mul_comm _ _
  rw [hpow]
  ring

/-- The embedded phase Gram entry is a common scalar times the
Hermitian inner product of the two normalized rows. -/
theorem NonplanarRealizable.phaseGramKernel_embedded
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (pivot : Fin (n + 1) → Fin d) (hpivot : f pivot ≠ 0)
    (x y : Fin n → Fin d) :
    embedding (nonplanarCrossGramKernel f
        (fun a => f a ^ (rootExponentOfPresentation P - 1))
        (Fin.append x y)) =
      embedding (f pivot ^ rootExponentOfPresentation P) *
        (∑ z : Fin d,
          star (embedding (f (Fin.snoc y z) / f pivot)) *
            embedding (f (Fin.snoc x z) / f pivot)) := by
  classical
  let M := rootExponentOfPresentation P
  have hM : 2 ≤ M := rootExponentOfPresentation_two_le P
  have hterm (z : Fin d) :
      embedding
        (f (Fin.snoc x z) * f (Fin.snoc y z) ^ (M - 1)) =
      embedding (f pivot ^ M) *
        (star (embedding (f (Fin.snoc y z) / f pivot)) *
          embedding (f (Fin.snoc x z) / f pivot)) := by
    have hsecond : f (Fin.snoc y z) = 0 ∨
        (f (Fin.snoc y z) / f pivot) ^ M = 1 := by
      by_cases hy : f (Fin.snoc y z) = 0
      · exact Or.inl hy
      · right
        exact root_pow_rootExponentOfPresentation P _
          (NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
            L hfinite hf hy hpivot)
    have h := embeddedPhaseProduct_eq_innerTerm embedding
      (f pivot) (f (Fin.snoc x z)) (f (Fin.snoc y z))
      hpivot M hM hsecond
    simpa only [mul_comm] using h
  rw [nonplanarCrossGramKernel_append, map_sum]
  calc
    (∑ z : Fin d,
      embedding (f (Fin.snoc x z) * f (Fin.snoc y z) ^ (M - 1))) =
        ∑ z : Fin d,
          embedding (f pivot ^ M) *
            (star (embedding (f (Fin.snoc y z) / f pivot)) *
              embedding (f (Fin.snoc x z) / f pivot)) := by
      apply Finset.sum_congr rfl
      intro z _
      exact hterm z
    _ = embedding (f pivot ^ M) *
        (∑ z : Fin d,
          star (embedding (f (Fin.snoc y z) / f pivot)) *
            embedding (f (Fin.snoc x z) / f pivot)) := by
      rw [Finset.mul_sum]

/-- The two Gram constructions together give the corrected row-rigidity
alternative: nonorthogonal rows are proportional in every complex
embedding. The right alternative is the actual phase Gram value zero. -/
theorem NonplanarRealizable.normalizedRows_proportional_or_orthogonal
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (pivot : Fin (n + 1) → Fin d) (hpivot : f pivot ≠ 0)
    (x y : Fin n → Fin d) :
    (∃ scalar : ℂ, scalar ≠ 0 ∧
      ∀ z : Fin d,
        embedding (f (Fin.snoc x z) / f pivot) =
          scalar * embedding (f (Fin.snoc y z) / f pivot)) ∨
    nonplanarCrossGramKernel f
        (fun a => f a ^ (rootExponentOfPresentation P - 1))
        (Fin.append x y) = 0 := by
  classical
  let phase := nonplanarCrossGramKernel f
    (fun a => f a ^ (rootExponentOfPresentation P - 1))
  by_cases hxy : phase (Fin.append x y) = 0
  · exact Or.inr hxy
  left
  have hsupports := hf.rowSupports_equal_or_disjoint P L hfinite x y
  have hsupport :
      nonplanarRowSupport f x = nonplanarRowSupport f y := by
    rcases hsupports with heq | hdisjoint
    · exact heq
    · exact False.elim (hxy
        (phaseGramKernel_eq_zero_of_disjoint P f x y hdisjoint))
  have hxNonempty : (nonplanarRowSupport f x).Nonempty := by
    by_contra h
    have hempty : nonplanarRowSupport f x = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp h
    have hdisjoint : Disjoint (nonplanarRowSupport f x)
        (nonplanarRowSupport f y) := by
      rw [hempty]
      exact Finset.disjoint_empty_left _
    exact hxy (phaseGramKernel_eq_zero_of_disjoint
      P f x y hdisjoint)
  let s : ℝ := (nonplanarRowSupport f x).card
  have hs : 0 < s := by
    change (0 : ℝ) < ((nonplanarRowSupport f x).card : ℝ)
    exact_mod_cast (Finset.card_pos.mpr hxNonempty)
  let U : Fin d → ℂ := fun z =>
    embedding (f (Fin.snoc x z) / f pivot)
  let V : Fin d → ℂ := fun z =>
    embedding (f (Fin.snoc y z) / f pivot)
  have hUnorm : (∑ z : Fin d, ‖U z‖ ^ 2) = s :=
    hf.normalizedRow_normSquare P L hfinite embedding
      pivot hpivot x
  have hVnorm : (∑ z : Fin d, ‖V z‖ ^ 2) = s := by
    have h := hf.normalizedRow_normSquare P L hfinite embedding
      pivot hpivot y
    simpa only [← hsupport] using h
  let scale : ℂ := embedding
    (f pivot ^ rootExponentOfPresentation P)
  have hscale : scale ≠ 0 :=
    (map_ne_zero embedding).mpr
      (pow_ne_zero _ hpivot)
  have hdiagonal : phase (Fin.append x x) =
      ((nonplanarRowSupport f x).card : P.K) *
        f pivot ^ rootExponentOfPresentation P :=
    hf.phaseGramKernel_diagonal P L hfinite pivot hpivot x
  have hdiagonalNorm : ‖embedding (phase (Fin.append x x))‖ =
      s * ‖scale‖ := by
    rw [hdiagonal, map_mul, norm_mul]
    simp [s, scale]
  have hphaseEmbed : embedding (phase (Fin.append x y)) =
      scale * (∑ z : Fin d, star (V z) * U z) :=
    hf.phaseGramKernel_embedded P L hfinite embedding
      pivot hpivot x y
  have hphaseNorm := hf.phaseGramKernel_norm_eq_diagonal
    P L hfinite embedding pivot hpivot x y hxNonempty hxy
  have hinnerNorm : ‖(∑ z : Fin d, star (V z) * U z)‖ = s := by
    rw [hphaseEmbed, norm_mul, hdiagonalNorm] at hphaseNorm
    have hscalePos : 0 < ‖scale‖ := norm_pos_iff.mpr hscale
    nlinarith
  obtain ⟨scalar, hscalar, hrows⟩ :=
    SymPlGH.complexCoordinateRows_proportional_of_maximalGram
      V U s hs hVnorm hUnorm hinnerNorm
  exact ⟨scalar, hscalar, hrows⟩

end SymPlGH.Problem
