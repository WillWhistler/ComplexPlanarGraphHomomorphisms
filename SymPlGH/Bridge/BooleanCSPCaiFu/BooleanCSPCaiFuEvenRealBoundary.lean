module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48AffineSupportDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenIndicatorShiftedHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredPrefixPath
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredBinaryReturn
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualLowParityNormalize
/-!
# Even right boundaries with real coefficients up to scale

Changing the vacuum by a paid XOR shift preserves this property, as
do the zero cap and the two parity merges. If all nonzero ratios to
the new vacuum are fourth roots, each is a real sign.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine IsBinaryAffineSupport binaryXor
  binaryOneCount_eq_zero_iff_allZero)

variable {m : ℕ}

/-- A single nonzero coefficient normalizes every entry to a real
number in the fixed complex embedding. -/
def CaiFuBoundaryRealUpToScale (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false)) : Prop :=
  ∃ scale : P.K, scale ≠ 0 ∧ ∀ word,
    (presentationComplexEmbedding P (source.sourceValue word / scale)).im = 0

/-- A boundary whose values are real multiples of one nonzero scalar is real up to scale. -/
theorem CaiFuBoundaryRealUpToScale.of_signed (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (scale : P.K) (nonzero : scale ≠ 0)
    (signed : ∀ word, source.sourceValue word = 0 ∨
      source.sourceValue word = scale ∨ source.sourceValue word = -scale) :
    CaiFuBoundaryRealUpToScale P source := by
  refine ⟨scale, nonzero, fun word => ?_⟩
  rcases signed word with zero | positive | negative
  · simp [zero]
  · simp [positive, nonzero]
  · simp [negative, nonzero]

/-- An XOR shift of a boundary that is real up to scale is real up to scale. -/
theorem CaiFuBoundaryRealUpToScale.shift (P : Presentation 2)
    (source target : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (point : Fin m → Fin 2) (scale : P.K) (nonzero : scale ≠ 0)
    (value : ∀ word, target.sourceValue word = scale * source.sourceValue (binaryXor word point))
    (real : CaiFuBoundaryRealUpToScale P source) : CaiFuBoundaryRealUpToScale P target := by
  obtain ⟨divisor, divisorNZ, oldReal⟩ := real
  refine ⟨scale * divisor, mul_ne_zero nonzero divisorNZ, fun word => ?_⟩
  rw [value, mul_div_mul_left _ _ nonzero]
  exact oldReal _

/-- A boundary each of whose values is a fixed nonzero factor times one value, or the sum or
    difference of two values, of a boundary real up to scale is itself real up to scale. -/
theorem CaiFuBoundaryRealUpToScale.linearCombination (P : Presentation 2) {n : ℕ}
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (target : PaletteFormalBoundary P.palette (fun _ : Fin n => false))
    (factor : P.K) (nonzero : factor ≠ 0)
    (value : ∀ word, ∃ (first last : Fin m → Fin 2) (sign : P.K),
      (sign = 0 ∨ sign = 1 ∨ sign = -1) ∧
      target.sourceValue word = factor * (source.sourceValue first + sign * source.sourceValue last))
    (real : CaiFuBoundaryRealUpToScale P source) : CaiFuBoundaryRealUpToScale P target := by
  obtain ⟨scale, scaleNZ, oldReal⟩ := real
  let emb := presentationComplexEmbedding P
  refine ⟨factor * scale, mul_ne_zero nonzero scaleNZ, fun word => ?_⟩
  obtain ⟨first, last, sign, signValue, exactValue⟩ := value word
  rw [exactValue, mul_div_mul_left _ _ nonzero, add_div, mul_div_assoc, map_add, Complex.add_im, oldReal]
  rcases signValue with rfl | rfl | rfl
  · simp
  · rw [one_mul, oldReal, add_zero]
  · rw [neg_one_mul, map_neg, Complex.neg_im, oldReal, neg_zero, add_zero]

private theorem real_ratio_fourthRoot (P : Presentation 2) (x : P.K)
    (real : (presentationComplexEmbedding P x).im = 0) (root : x ^ 4 = 1) :
    x = 1 ∨ x = -1 := by
  let emb := presentationComplexEmbedding P
  let z := emb x
  have fromReal : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using real
  have power : z ^ 4 = 1 := by
    change (emb x) ^ 4 = 1
    rw [← map_pow, root, map_one]
  rw [fromReal] at power
  have rePower : z.re ^ 4 = 1 := by exact_mod_cast power
  have absOne : |z.re| = 1 := (abs_pow_eq_one _ (by decide : 4 ≠ 0)).mp (by rw [rePower, abs_one])
  rcases abs_eq_abs.mp (absOne.trans abs_one.symm) with positive | negative
  · left
    apply emb.injective
    change z = emb 1
    rw [fromReal, positive, map_one, Complex.ofReal_one]
  · right
    apply emb.injective
    change z = emb (-1)
    rw [fromReal, negative, map_neg, map_one, Complex.ofReal_neg, Complex.ofReal_one]

/-- Real relative phases with fourth-root ratios give the actual
scaled sign table in the source field. -/
theorem CaiFuBoundaryRealUpToScale.signed_of_fourthRoots (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (real : CaiFuBoundaryRealUpToScale P source)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1) :
    ∀ word, source.sourceValue word = 0 ∨ source.sourceValue word = source.sourceValue (fun _ => 0) ∨
      source.sourceValue word = -source.sourceValue (fun _ => 0) := by
  obtain ⟨scale, nonzero, oldReal⟩ := real
  intro word
  by_cases zero : source.sourceValue word = 0
  · exact Or.inl zero
  right
  have scaleFree : (presentationComplexEmbedding P
      (source.sourceValue word / source.sourceValue (fun _ => 0))).im = 0 := by
    rw [← div_div_div_cancel_right₀ nonzero, map_div₀, Complex.div_im, oldReal, oldReal]
    simp
  rcases real_ratio_fourthRoot P _ scaleFree (roots word zero) with positive | negative
  · exact Or.inl ((div_eq_one_iff_eq vacuum).mp positive)
  · right
    have result := (div_eq_iff vacuum).mp negative
    simpa using result

end SymPlGH.Bridge
