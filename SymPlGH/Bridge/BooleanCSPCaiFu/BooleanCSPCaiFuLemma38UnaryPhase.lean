module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38BinaryPhase

/-!
# The nullary and unary affine phase endpoints

A unary table outside the literal affine class has two nonzero
entries, and their projective ratio escapes the fourth roots.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.GHStatement (IsCFGWBinaryAffine BinaryAffineSupport binaryWordBits
  binaryAffineRowEval_eq_coefficientLinear)

/-- Every nullary boundary is complex affine. -/
theorem caiFuActualNullary_literalComplexAffine (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 0 => false)) :
    IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source) := by
  classical
  refine ⟨presentationComplexEmbedding P (source.sourceValue Fin.elim0), [], [], ?_⟩
  intro word
  change Fin 0 → Fin 2 at word
  have oneWord : word = Fin.elim0 := Subsingleton.elim _ _
  subst word
  change _ = if BinaryAffineSupport [] Fin.elim0 then _ else 0
  have support : BinaryAffineSupport [] (Fin.elim0 : Fin 0 → Fin 2) := by intro row absent; cases absent
  rw [ite_eq_left support]
  simp [caiFuComplexBoundarySignature, affineCoefficientRawExponent]

private theorem unarySingleton_affine (table : (Fin 1 → Fin 2) → ℂ) (retained : Fin 2)
    (zero : ∀ bit : Fin 2, bit ≠ retained → table ![bit] = 0) :
    IsCFGWBinaryAffine Complex.I (⟨1, table⟩ : SymPlGH.Statement.Signature ℂ 2) := by
  classical
  let rhs : ZMod 2 := if retained = 1 then 1 else 0
  let rows : List ((Fin 1 → ZMod 2) × ZMod 2) := [(fun _ => 1, rhs)]
  refine ⟨table ![retained], rows, [], ?_⟩
  intro word
  change Fin 1 → Fin 2 at word
  have bitEq : ∀ x y : Fin 2, (if x = 1 then (1 : ZMod 2) else 0) =
      (if y = 1 then 1 else 0) ↔ x = y := by decide
  have support : BinaryAffineSupport rows word ↔ word 0 = retained := by
    simpa [rows, rhs, BinaryAffineSupport, binaryAffineRowEval_eq_coefficientLinear,
      affineCoefficientLinear, binaryWordBits] using bitEq (word 0) retained
  have shape : ∀ w : Fin 1 → Fin 2, w = ![w 0] := by decide
  change table word = if BinaryAffineSupport rows word then _ else 0
  by_cases h : word 0 = retained
  · rw [ite_eq_left (support.mpr h), shape word, h]
    simp [affineCoefficientRawExponent]
  · rw [ite_eq_right (fun inside => h (support.mp inside)), shape word]
    exact zero _ h

/-- A unary outside the affine class has a ratio that is not a fourth root of unity. -/
theorem caiFuActualOutsideAffineUnary_exists_nonFourthRatio (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ scalar ratio : P.K, scalar ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ bit : Fin 2, source.sourceValue ![bit] = scalar * (if bit = 0 then 1 else ratio) := by
  classical
  let embed := presentationComplexEmbedding P
  let a := source.sourceValue ![0]
  let b := source.sourceValue ![1]
  let ratio := b / a
  have either : ∀ bit : Fin 2, bit = 0 ∨ bit = 1 := by decide
  have firstLive : a ≠ 0 := by
    intro h
    apply outside
    exact unarySingleton_affine (fun word => embed (source.sourceValue word)) 1 (fun bit different => by
      have eq := (either bit).resolve_right different
      rw [eq]
      change embed a = 0
      rw [h, map_zero])
  have secondLive : b ≠ 0 := by
    intro h
    apply outside
    exact unarySingleton_affine (fun word => embed (source.sourceValue word)) 0 (fun bit different => by
      have eq := (either bit).resolve_left different
      rw [eq]
      change embed b = 0
      rw [h, map_zero])
  have recovered : a * ratio = b := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ firstLive
  have read (bit : Fin 2) : source.sourceValue ![bit] = a * (if bit = 0 then 1 else ratio) := by
    rcases either bit with rfl | rfl
    · rw [ite_eq_left rfl, mul_one]
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), recovered]
  refine ⟨a, ratio, firstLive, div_ne_zero secondLive firstLive, ?_, read⟩
  intro root
  apply outside
  have rootEmbedded : embed ratio ^ 4 = 1 := by rw [← map_pow, root, map_one]
  obtain ⟨phase, readPhase⟩ := exists_fourthPhase_of_pow_four_eq_one Complex.I Complex.I_sq _ rootEmbedded
  let poly : CaiFuAffinePolynomial 1 := ⟨0, fun _ => phase, fun _ _ => 0⟩
  refine ⟨embed a, [], affinePolynomialTerms poly, ?_⟩
  intro word
  change Fin 1 → Fin 2 at word
  have shape : ∀ w : Fin 1 → Fin 2, w = ![w 0] := by decide
  have support : BinaryAffineSupport [] word := by intro row absent; cases absent
  change embed (source.sourceValue word) = if BinaryAffineSupport [] word then
    embed a * fourthPhase Complex.I (affineCoefficientRawExponent (affinePolynomialTerms poly) (binaryWordBits word))
    else 0
  rw [ite_eq_left support, affinePolynomialTerms_rawExponent]
  rw [shape word, read (word 0), map_mul]
  have exp : poly.rawExponent (binaryWordBits ![word 0]) = phase * z4OfF2 (if word 0 = 1 then 1 else 0) := by
    simp [poly, CaiFuAffinePolynomial.rawExponent, binaryWordBits]
  rw [exp]
  rcases either (word 0) with h | h
  · simp [h]
  · simp [h, readPhase]

end SymPlGH.Bridge
