module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalSourceCapProgram
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFold

/-!
# Public-source cap for the complete adaptive fold state

The static checked CSP source and Mal'tsev frame are copied in every
fold state. The source-computed cap includes those bytes as well as
the bounded mutable registry, stack, exact partial cache, and last
row. A fixed scalar output-growth witness determines all numeric
coefficients of the cap program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable abbrev CaiChenAdaptivePhysicalFullSourceCap.StaticEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding
      (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (physicalTypeSearchSourceEncoding d)
open CaiChenAdaptivePhysicalFullSourceCap

abbrev CaiChenAdaptivePhysicalFullSourceCap.Unary := unaryNatBitEncoding

/-- Print an exact unary cap for the full copied-source plus mutable
adaptive state. The cap is a polynomial of the encoded public
source size for each fixed domain and scalar evaluator. -/
noncomputable def publicAdaptivePhysicalFullSourceCapProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalarConstant exponent : ℕ) :
    Program
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))))
      ℕ (StaticEncoding P L) Unary := by
  let In := StaticEncoding P L
  let U := Unary
  let sourceBits : Program _ ℕ In U :=
    physicalEncodingSizeUnary In
  let twiceSource : Program _ ℕ In U :=
    mulUnary.comp
      ((constant In U 2).fanout sourceBits)
  let sourceFrame : Program _ ℕ In U :=
    addUnary.comp
      (twiceSource.fanout (constant In U 1))
  exact addUnary.comp
    (sourceFrame.fanout
      (adaptivePhysicalSourceCapProgram
        P L scalarConstant exponent))

/-- The full source cap is twice the encoded size of the source, plus one, plus the adaptive source
    cap. -/
@[simp] theorem publicAdaptivePhysicalFullSourceCapProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalarConstant exponent : ℕ)
    (base : CheckedRawCSP L × ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (publicAdaptivePhysicalFullSourceCapProgram
      P L scalarConstant exponent).run
        (base, (markers, rows)) =
      2 * (StaticEncoding P L).size
        (base, (markers, rows)) + 1 +
      (adaptivePhysicalSourceCapProgram
        P L scalarConstant exponent).run
          (base, (markers, rows)) := by
  simp [publicAdaptivePhysicalFullSourceCapProgram]

end SymPlGH.Problem.CaiChen
