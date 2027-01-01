module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured

/-!
# Checked CSP encoding comparison

Two checked-code interfaces use the same raw CSP words. One restricts
the raw encoding with a classically checked proposition; the other
uses the decidable well-formedness test. Their decoders agree because
the proof attached to a checked code is irrelevant.
-/

@[expose] public section

namespace SymPlGH.Problem

/-- The checked CSP encoding used by selected-table interpolation is
the dimension-witnessed complexity encoding of the same language. -/
theorem checkedRawCSPBitEncoding_eq_checkedComplexity
    {K : Type*} {d : ℕ} (L : WeightedLanguage K d) :
    checkedRawCSPBitEncoding L =
      CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily := by
  unfold checkedRawCSPBitEncoding BitEncoding.restrict
    CSP.RawInstance.checkedComplexityBitEncoding
  congr 1
  funext bits
  cases hdecode : CSP.RawInstance.complexityBitEncoding.decode bits with
  | none => simp
  | some code =>
      by_cases h : code.WellFormed L.toIndexedArityFamily
      · simp [h]
      · simp [h]

end SymPlGH.Problem
