module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalRegistryBitCap

/-!
# Source-sized exact marginal scalar envelope

Every stored registry coordinate is an actual original-language
suffix marginal. A supplied exact scalar `Program` has polynomial
output growth. Its public input consists of the checked CSP code,
suffix, a fixed-domain prefix row, and one colour. This converts
the program's output-size certificate into one uniform scalar-bit
bound for all rows that the adaptive search may register.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Direct upper bound for one scalar query input at row arity `n`.
The checked code and suffix remain in the public source. -/
noncomputable def adaptiveOriginalScalarInputBitBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (n : ℕ) : ℕ :=
  4 * (prodBitEncoding
    (checkedRawCSPBitEncoding L)
    natBitEncoding).size base +
  4 * (n * (finBitEncodingUniformBound d + 1) + 1) +
  finBitEncodingUniformBound d + 3

/-- Every fixed-arity scalar query word fits the one source-sized
input envelope, independently of the particular prefix and colour. -/
theorem originalMarginalScalarInput_size_le_budget
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (tuple : Fin n → Fin d)
    (colour : Fin d) :
    (prodBitEncoding
      (originalMarginalRowContextEncoding P L)
      (finBitEncoding d)).size
        ((base, List.ofFn tuple), colour) ≤
      adaptiveOriginalScalarInputBitBudget
        P L base n := by
  have hrow :
      (listBitEncoding (finBitEncoding d)).size
        (List.ofFn tuple) ≤
          2 * (n *
            (finBitEncodingUniformBound d + 1) +
            1) := by
    simpa only [List.length_ofFn] using
      finListBitEncoding_size_le_uniformBound
        d (List.ofFn tuple)
  have hcolour :=
    finBitEncoding_size_le_uniformBound
      d colour
  simp only [originalMarginalRowContextEncoding,
    prodBitEncoding_size]
  unfold adaptiveOriginalScalarInputBitBudget
  simp only [prodBitEncoding_size]
  omega

end SymPlGH.Problem.CaiChen
