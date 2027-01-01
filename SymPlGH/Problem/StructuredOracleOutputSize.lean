module

public import SymPlGH.Problem.SelectorEvenProgramRecovery
public import SymPlGH.Problem.OracleAnswerSize
public import SymPlGH.Complexity.PolynomialBound

/-!
# Polynomial output size for bitized planar GH oracles

The exact public answer bound survives the fixed three-bit encoding of each
statement symbol. The even-degree promise uses the same graph word, so the
same bound applies to its restricted oracle. These are the output-size
certificates used by guarded adaptive substitution.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity

/-- The PlanarHom fixed-field binary answer code also has polynomial size
in the bitized public graph input. -/
theorem ghFieldValue_polynomialOutputSize {q : ℕ} (P : Presentation q) :
    PolynomialOutputSize publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value P) := by
  obtain ⟨sourceBound, hsourceBound⟩ :=
    PlanarHom.PartitionOutputBounds.exists_polynomial_mixed_evaluation_length_bound
      P.field.planarHomBasis
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ => 1)
  apply PolynomialOutputSize.of_polynomial_bound
    (sourceBound.comp (Polynomial.C 64 * Polynomial.X))
  intro input
  have hsource :
      ((numberFieldEncoding P.field.planarHomBasis).encode
        (value P input)).length ≤
        sourceBound.eval
          (MixedCode.encoding.encode
            input.val.toPlanarHomMixedCode).length := by
    rw [value_eq_planarHomMixed P input]
    exact hsourceBound input.val.toPlanarHomMixedCode
      (input.val.toPlanarHomMixedCode_valid
        (Classical.choose input.property))
  have hpublic := planeGraphInput_planarHomMixed_length_le input
  have hbit :
      (MixedCode.encoding.encode
        input.val.toPlanarHomMixedCode).length ≤
        64 * (publicInputBits.toFinEncoding.encode input).length := by
    have hlen : (encodePlaneGraphInput input).length ≤
        (publicInputBits.toFinEncoding.encode input).length := by
      simp [publicInputBits, BitEncoding.toFinEncoding,
        BitEncoding.ofLocal,
        SymPlGH.Bridge.bitizedEncoding_encode,
        SymPlGH.Bridge.encodeAlphabetWord_length]
      omega
    exact hpublic.trans (Nat.mul_le_mul_left 64 hlen)
  change ((numberFieldEncoding P.field.planarHomBasis).encode
      (value P input)).length ≤
    (sourceBound.comp (Polynomial.C 64 * Polynomial.X)).eval
      (publicInputBits.toFinEncoding.encode input).length
  exact hsource.trans (by
    simpa only [Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using
        (SymPlGH.Complexity.polynomial_eval_mono sourceBound) hbit)

/-- The even value function has polynomial output size. -/
theorem evenFieldValue_polynomialOutputSize {q : ℕ}
    (P : Presentation q) :
    PolynomialOutputSize evenGHBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (evenValue P) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    ghFieldValue_polynomialOutputSize P
  refine ⟨constant, exponent, ?_⟩
  intro input
  have hword : evenGHBits.toFinEncoding.encode input =
      publicInputBits.toFinEncoding.encode input.val := rfl
  simpa only [evenValue, SymPlGH.BitEncoding.size, hword] using
    hbound input.val

/-- The value of the selector presentation has polynomial output size. -/
theorem selectorFieldValue_polynomialOutputSize {q : ℕ}
    (P : Presentation q) :
    PolynomialOutputSize publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (selectorPresentation P)) := by
  change PolynomialOutputSize publicInputBits.toFinEncoding
    (numberFieldEncoding (selectorPresentation P).field.planarHomBasis).toFinEncoding
    (value (selectorPresentation P))
  exact ghFieldValue_polynomialOutputSize (selectorPresentation P)

end SymPlGH.GHStatement
