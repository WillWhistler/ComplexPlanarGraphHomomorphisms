module

public import SymPlGH.Problem.Native.NativeLeftFieldDecoderOnEnvelope

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letters of the native left square word, entry by entry

Lemmas 14.12, 14.13 and 14.21. The native left field
decoder reads its `m` square letters through `repeatedClassInclusion (chartR * Tᴴ) m`, `T` the class compression of
the square source `Z = H^(∘2)`: `Z = √(q w) • (J T chartRᴴ)`. Read entry by entry, `chartR Tᴴ` at the right colour `c`
and the left square class `α` is the conjugate square of the representative of `α` at `c`
(`inverseSquareCarrier_mul_star_entry`), and the inverse square carrier of charge `k` read against the `m` letters is
at the left colour `x` the product of the squares `H_(x c_i)^2`, the class phases of `x` cancelling when `N` divides
`k + m` (`leftInverseSquare_mul_repeated_star`).
-/

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q}
  (conj : P.field.K →+* P.field.K)
  (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
  (rightChart : FieldReaderClassChart conj (rightSquareRows P) q)
  [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))]

local notation "embed" => P.field.complexEmbedding
local notation "chartR" => inverseSquareCarrierChart embed conj rightChart 1
local notation "classL" => fieldReaderClass (leftSquareRows P)
local notation "repL" => fieldReaderRepresentative (leftSquareRows P)
local notation "phaseL" => fieldReaderPhase conj (leftSquareRows P) q

omit [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))] in
include leftChart in
/-- A square row is its class phase times the square row of the representative of its class. -/
theorem square_eq_phase_mul_representative (x c : Fin q) :
    embed (P.block x c ^ 2) = embed (phaseL x) * embed (P.block (repL (classL x)) c ^ 2) := by
  rw [← map_mul]
  exact congrArg embed (leftChart.row x c)

omit [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))] in
include leftChart in
/-- The left phase has modulus one. -/
theorem star_phase_mul_phase (compatible : ∀ z, embed (conj z) = star (embed z)) (x : Fin q) :
    star (embed (phaseL x)) * embed (phaseL x) = 1 := by
  have h := congrArg embed (leftChart.unit x)
  rw [map_mul, compatible, map_one] at h
  rw [mul_comm]
  exact h

omit [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))] in
include leftChart in
/-- The square row of the representative of the class of `x`, read back from the square row of `x`. -/
theorem representative_square (compatible : ∀ z, embed (conj z) = star (embed z)) (x c : Fin q) :
    embed (P.block (repL (classL x)) c ^ 2) = star (embed (phaseL x)) * embed (P.block x c ^ 2) := by
  rw [square_eq_phase_mul_representative conj leftChart x c, ← mul_assoc,
    star_phase_mul_phase conj leftChart compatible x, one_mul]

omit [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))] in
/-- Every left square class has the width of the left chart. -/
theorem card_leftSquareClass (α : FieldReaderClass (leftSquareRows P)) :
    (Finset.univ.filter fun x => classL x = α).card = leftChart.width := by
  have h := leftChart.size (repL α)
  simp only [fieldReaderClassSize, fieldReaderClass_representative] at h
  exact h

variable {conj leftChart rightChart} in
/-- **The letters of the native left square word, entry by entry**: from the square-source factorization of `T`,
`chartR Tᴴ` reads at the right colour `c` and the left square class `α` the conjugate square of the representative of
`α` at `c`, times `w / √(q w) / √w`. -/
theorem inverseSquareCarrier_mul_star_entry (compatible : ∀ z, embed (conj z) = star (embed z))
    {T : Matrix (FieldReaderClass (leftSquareRows P)) (FieldReaderClass (rightSquareRows P)) ℂ}
    (order : 0 < q)
    (factor : squareSourceMatrix embed = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) •
      (fieldClassInclusion leftChart embed * T * (chartR)ᴴ))
    (c : Fin q) (α : FieldReaderClass (leftSquareRows P)) :
    (chartR * Tᴴ) c α = ((Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ)⁻¹ *
      ((leftChart.width : ℂ) * (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹)) *
        star (embed (P.block (repL α) c ^ 2)) := by
  set root : ℂ := (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) with hroot
  set J := fieldClassInclusion leftChart embed with hJ
  have rootLive : root ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos order rightChart.width_pos)).ne'
  have rootStar : star root = root := Complex.conj_ofReal _
  have jIso : Jᴴ * J = 1 := fieldClassInclusion_isometry leftChart embed compatible
  have product : chartR * Tᴴ = root⁻¹ • ((squareSourceMatrix embed)ᴴ * J) := by
    rw [factor, Matrix.conjTranspose_smul, rootStar, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ rootLive, one_smul,
      Matrix.mul_assoc, Matrix.mul_assoc, jIso, Matrix.mul_one]
  rw [product, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have term : ∀ x, (squareSourceMatrix embed)ᴴ c x * J x α =
      if classL x = α then (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * star (embed (P.block (repL α) c ^ 2))
      else 0 := by
    intro x
    simp only [Matrix.conjTranspose_apply, squareSourceMatrix, Matrix.of_apply, hJ, fieldClassInclusion,
      classDecoder]
    split_ifs with same
    · rw [← same, square_eq_phase_mul_representative conj leftChart x c, star_mul']
      have u := star_phase_mul_phase conj leftChart compatible x
      calc star (embed (phaseL x)) * star (embed (P.block (repL (classL x)) c ^ 2)) *
            ((Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * embed (phaseL x))
          = (star (embed (phaseL x)) * embed (phaseL x)) *
            ((Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * star (embed (P.block (repL (classL x)) c ^ 2))) := by
            ring
        _ = _ := by rw [u, one_mul]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun x _ => term x, ← Finset.sum_filter, Finset.sum_const, card_leftSquareClass,
    nsmul_eq_mul]
  ring

/-- The scale of a letter of the native left square word: `w / (√(q w) √w)`. -/
def squareLetterScale (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows P) q) : ℂ :=
  (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ)⁻¹ *
    ((leftChart.width : ℂ) * (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹)

omit [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))] in
/-- The square letter scale is real. -/
theorem star_squareLetterScale : star (squareLetterScale conj leftChart rightChart) =
    squareLetterScale conj leftChart rightChart := by
  simp only [squareLetterScale, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, map_natCast]

omit [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))] in
/-- The square letter scale is nonzero. -/
theorem squareLetterScale_ne_zero (order : 0 < q) : squareLetterScale conj leftChart rightChart ≠ 0 := by
  have hr : (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos order rightChart.width_pos)).ne'
  have hw : (Real.sqrt (leftChart.width : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by exact_mod_cast leftChart.width_pos)).ne'
  have hn : (leftChart.width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr leftChart.width_pos.ne'
  exact mul_ne_zero (inv_ne_zero hr) (mul_ne_zero hn (inv_ne_zero hw))

variable {conj leftChart rightChart} in
/-- **The inverse square carrier read against the native left square word**: at the left colour `x` and the right
colours `c` of the `m` letters, the inverse square carrier of charge `k` read against the conjugate of the word chart
is the product of the squares `H_(x c_i)^2`, up to the scale of the letters; the class phases of `x` cancel when `N`
divides `k + m`. -/
theorem leftInverseSquare_mul_repeated_star (compatible : ∀ z, embed (conj z) = star (embed z))
    {T : Matrix (FieldReaderClass (leftSquareRows P)) (FieldReaderClass (rightSquareRows P)) ℂ}
    (order : 0 < q) (N : ℕ) (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (factor : squareSourceMatrix embed = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) •
      (fieldClassInclusion leftChart embed * T * (chartR)ᴴ))
    (k m : ℕ) (divides : N ∣ k + m) (x : Fin q) (c : Fin m → Fin q) :
    ∑ α, leftInverseSquareCarrierChart conj leftChart k x α *
        star (repeatedClassInclusion (chartR * Tᴴ) m c α) =
      (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * squareLetterScale conj leftChart rightChart ^ m *
        ∏ i, embed (P.block x (c i) ^ 2) := by
  have chartRead : ∀ α, leftInverseSquareCarrierChart conj leftChart k x α =
      if classL x = α then (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * star (embed (phaseL x)) ^ k else 0 := by
    intro α
    have phase : embed (inverseSquareClassPhase (P := P.transpose) conj k x) = star (embed (phaseL x)) ^ k := by
      change embed (conj (phaseL x ^ k)) = _
      rw [compatible, map_pow, star_pow]
    simp only [leftInverseSquareCarrierChart, inverseSquareCarrierChart, classDecoder]
    by_cases same : classL x = α
    · rw [ite_eq_left (show fieldReaderClass (rightSquareRows P.transpose) x = α from same), ite_eq_left same]
      exact congrArg (HMul.hMul _) phase
    · rw [ite_eq_right (show ¬ fieldReaderClass (rightSquareRows P.transpose) x = α from same),
        ite_eq_right same]
  have letter : ∀ i, star ((chartR * Tᴴ) (c i) (classL x)) =
      squareLetterScale conj leftChart rightChart * (star (embed (phaseL x)) * embed (P.block x (c i) ^ 2)) := by
    intro i
    rw [inverseSquareCarrier_mul_star_entry compatible order factor, star_mul', star_star,
      representative_square conj leftChart compatible x (c i)]
    change star (squareLetterScale conj leftChart rightChart) * _ = _
    rw [star_squareLetterScale]
  have power : star (embed (phaseL x)) ^ (k + m) = 1 := by
    obtain ⟨t, ht⟩ := divides
    have root : embed (phaseL x) ^ N = 1 := by
      have h : phaseL x ^ N = 1 := squareClassPhase_periodic (P := P.transpose) leftChart order N
        (fun a b => by rw [← pow_mul]; exact periodic b a) x
      rw [← map_pow, h, map_one]
    rw [ht, pow_mul, ← star_pow, root, star_one, one_pow]
  rw [Finset.sum_congr rfl fun α _ => by rw [chartRead α, ite_mul, zero_mul],
    Finset.sum_ite_eq Finset.univ (classL x), ite_eq_left (Finset.mem_univ _)]
  change (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * star (embed (phaseL x)) ^ k *
    star (∏ i, (chartR * Tᴴ) (c i) (classL x)) = _
  rw [star_prod, Finset.prod_congr rfl fun i _ => letter i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * star (embed (phaseL x)) ^ k *
        (squareLetterScale conj leftChart rightChart ^ m *
          (star (embed (phaseL x)) ^ m * ∏ i, embed (P.block x (c i) ^ 2)))
      = (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹ * squareLetterScale conj leftChart rightChart ^ m *
          (star (embed (phaseL x)) ^ (k + m) * ∏ i, embed (P.block x (c i) ^ 2)) := by ring
    _ = _ := by rw [power, one_mul]

end SymPlGH.TwoSorted.FieldReaderCycle
