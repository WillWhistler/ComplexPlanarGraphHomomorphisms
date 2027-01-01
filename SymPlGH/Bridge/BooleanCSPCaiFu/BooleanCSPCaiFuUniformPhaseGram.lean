module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNonplanarPhaseSections
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementSupportMarginal

@[expose] public section

attribute [local simp] Function.swap

/-!
# A positive binary from a uniform-phase Gram moment

Products of a table and the pointwise cubes of its entries read
relative fourth roots. Two transpose Gram contractions produce
a symmetric binary in the same coefficient field.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open scoped BigOperators

variable {P : Presentation 2} {L : WeightedLanguage P.K 2} {m : ℕ}

/-- The ratio of two rows whose first bit differs, indexed by the
remaining free variables. -/
def CaiFuUniformPhaseTable.relativeRatio (source : CaiFuUniformPhaseTable P L (m + 1))
    (tail : Fin m → Fin 2) : P.K :=
  source.table (Fin.cons 1 tail) / source.table (Fin.cons 0 tail)

/-- The relative ratio of a uniform phase table has fourth power one. -/
theorem CaiFuUniformPhaseTable.relativeRatio_fourth
    (source : CaiFuUniformPhaseTable P L (m + 1)) (tail : Fin m → Fin 2) :
    source.relativeRatio tail ^ 4 = 1 := by
  unfold CaiFuUniformPhaseTable.relativeRatio
  rw [div_pow, source.uniform (Fin.cons 1 tail), source.uniform (Fin.cons 0 tail)]
  exact div_self (pow_ne_zero _ (source.nonzero _))

private theorem inverse_fourthRoot {K : Type} [Field K] (value : K) (root : value ^ 4 = 1) :
    value⁻¹ = value ^ 3 := by
  apply inv_eq_of_mul_eq_one_left
  simpa only [← pow_succ] using root

/-- A strict positive Gram moment yields unconditional checked
nonplanar hardness. All powers and scalar corrections occur in the
original coefficient field. -/
theorem CaiFuUniformPhaseTable.structuredHard_of_gramMoment
    (source : CaiFuUniformPhaseTable P L (m + 1)) (offDiagonal : ℕ)
    (positive : 0 < offDiagonal) (different : (2 ^ m) ^ 2 ≠ offDiagonal)
    (moment : (∑ tail : Fin m → Fin 2, source.relativeRatio tail) *
      (∑ tail : Fin m → Fin 2, source.relativeRatio tail ^ 3) = (offDiagonal : P.K)) :
    CheckedRawCSPStructuredTuringHard P L := by
  let a := source.table (fun _ => 0) ^ 4
  let row (i : Fin 2) (word : Fin (2 + m) → Fin 2) : Fin (m + 1) → Fin 2 :=
    Fin.cons (word (Fin.castAdd m i)) (word ∘ Fin.natAdd 2)
  let index (i : Fin 2) : Fin (m + 1) → Fin (2 + m) :=
    Fin.cases (Fin.castAdd m i) (Fin.natAdd 2)
  have rowEq (i : Fin 2) (word : Fin (2 + m) → Fin 2) : row i word = word ∘ index i := by
    funext slot
    refine Fin.cases rfl (fun j => ?_) slot
    rfl
  let gramProduct (word : Fin (2 + m) → Fin 2) := source.table (row 1 word) * source.table (row 0 word) ^ 3
  have actualRow (i : Fin 2) : NonplanarRealizable L (2 + m) (fun word => source.table (row i word)) := by
    simpa only [rowEq] using source.actual.reindex (index i)
  have actualGramProduct : NonplanarRealizable L (2 + m) gramProduct :=
    (actualRow 1).mul ((actualRow 0).pointwisePow L 3)
  let gram := nonplanarSumSuffix gramProduct
  let flip (word : Fin 2 → Fin 2) : Fin 2 → Fin 2 := fun i => word (i + 1)
  let binary (word : Fin 2 → Fin 2) := gram word * gram (flip word)
  have actualGram : NonplanarRealizable L 2 gram := actualGramProduct.sum_suffix L
  have actualBinary : NonplanarRealizable L 2 binary := actualGram.mul (actualGram.reindex (· + 1))
  have gramRead (word : Fin 2 → Fin 2) : gram word = ∑ tail : Fin m → Fin 2,
      source.table (Fin.cons (word 1) tail) * source.table (Fin.cons (word 0) tail) ^ 3 := by
    change (∑ tail : Fin m → Fin 2, gramProduct (Fin.append word tail)) = _
    apply Finset.sum_congr rfl
    intro tail _
    have tails : Fin.append word tail ∘ Fin.natAdd 2 = tail := funext fun i => Fin.append_right word tail i
    simp only [gramProduct, row, Fin.append_left, tails]
  have scaledRatio (left right : Fin (m + 1) → Fin 2) :
      source.table right * source.table left ^ 3 = a * (source.table right / source.table left) := by
    have sz : source.table left ≠ 0 := source.nonzero left
    change _ = source.table (fun _ => 0) ^ 4 * (source.table right / source.table left)
    rw [← source.uniform left]
    field_simp [sz]
  have reverse (tail : Fin m → Fin 2) :
      source.table (Fin.cons 0 tail) / source.table (Fin.cons 1 tail) = source.relativeRatio tail ^ 3 := by
    rw [← inverse_fourthRoot _ (source.relativeRatio_fourth tail)]
    exact (inv_div _ _).symm
  have castCard : (Fintype.card (Fin m → Fin 2) : P.K) = (2 ^ m : ℕ) := by
    simp
  have diag (bit : Fin 2) : gram ![bit,bit] = (2 ^ m : ℕ) * a := by
    rw [gramRead]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_succ', source.uniform,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, castCard, a]
  have forward : gram ![0,1] = a * ∑ tail, source.relativeRatio tail := by
    rw [gramRead, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tail _
    exact scaledRatio (Fin.cons 0 tail) (Fin.cons 1 tail)
  have backward : gram ![1,0] = a * ∑ tail, source.relativeRatio tail ^ 3 := by
    rw [gramRead, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tail _
    exact (scaledRatio (Fin.cons 1 tail) (Fin.cons 0 tail)).trans (congrArg (a * ·) (reverse tail))
  have read (word : Fin 2 → Fin 2) : binary word = a ^ 2 *
      (if word 0 = word 1 then (((2 ^ m) ^ 2 : ℕ) : P.K) else (offDiagonal : P.K)) := by
    have shape : ∀ word : Fin 2 → Fin 2, word = ![word 0,word 1] := by decide
    rw [shape word]
    generalize word 0 = x
    generalize word 1 = y
    have flipPair : ∀ x y : Fin 2, flip ![x,y] = ![y,x] := by decide
    change gram ![x,y] * gram (flip ![x,y]) = _
    rw [flipPair]
    fin_cases x <;> fin_cases y
    · rw [diag]
      change ((2 ^ m : ℕ) : P.K) * a * (((2 ^ m : ℕ) : P.K) * a) = a ^ 2 * (((2 ^ m) ^ 2 : ℕ) : P.K)
      simp only [Nat.cast_pow]
      ring
    · change gram ![0,1] * gram ![1,0] = a ^ 2 * (offDiagonal : P.K)
      rw [forward, backward]
      rw [← moment]
      ring
    · change gram ![1,0] * gram ![0,1] = a ^ 2 * (offDiagonal : P.K)
      rw [forward, backward]
      rw [← moment]
      ring
    · rw [diag]
      change ((2 ^ m : ℕ) : P.K) * a * (((2 ^ m : ℕ) : P.K) * a) = a ^ 2 * (((2 ^ m) ^ 2 : ℕ) : P.K)
      simp only [Nat.cast_pow]
      ring
  have scalarNe : a ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (source.nonzero _))
  have normalized : (fun word => (a ^ 2)⁻¹ * binary word) = (fun word : Fin 2 → Fin 2 =>
      if word 0 = word 1 then (((2 ^ m) ^ 2 : ℕ) : P.K) else (offDiagonal : P.K)) := by
    funext word
    rw [read, inv_mul_cancel_left₀ scalarNe]
  have hardBinary : CheckedRawCSPStructuredTuringHard P (fixedTableLanguage binary) := by
    apply checkedRawCSPStructuredTuringHard_of_scaled P _ (a ^ 2)⁻¹
    change CheckedRawCSPStructuredTuringHard P (fixedTableLanguage (fun word => (a ^ 2)⁻¹ * binary word))
    rw [normalized]
    exact caiFuDistinctPositiveBinary_encodedHard P _ _ (by positivity) positive different
  exact checkedRawCSPStructuredTuringHard_of_realizableFixedTable P L binary actualBinary hardBinary

end SymPlGH.Bridge
