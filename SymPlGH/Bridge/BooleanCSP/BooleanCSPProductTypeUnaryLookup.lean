module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeScalarProgram

/-!
# Fixed unary tables for a Boolean product-type language

For every fixed language label and ordered port, one constant pair
stores the unary weights at Boolean colours zero and one. Physical
numeric labels and port indices select these constants in standard
TM2 time. Binary parity factors are processed by a separate printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

abbrev N_booleanCSPProductTypeUnaryLookup := natBitEncoding
noncomputable abbrev BooleanCSPProductTypeUnaryLookup.PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open BooleanCSPProductTypeUnaryLookup
noncomputable abbrev BooleanCSPProductTypeUnaryLookup.PairListBits :=
  listBitEncoding (PairBits P)
noncomputable abbrev BooleanCSPProductTypeUnaryLookup.PairRowsBits :=
  listBitEncoding (PairListBits P)

/-- Fixed unary-pair table in label and ordered-port order. -/
noncomputable def FixedLanguageProductTypeData.unaryPairRows :
    List (List (P.K × P.K)) :=
  List.ofFn fun label : Fin language.signatureCount =>
    List.ofFn fun port : Fin (language.arity label) =>
      (data.unary label port 0, data.unary label port 1)

/-- Print one pair of fixed unary weights selected by physical
label and ordered port. Malformed indices return `(1, 1)`. -/
noncomputable def fixedProductTypeUnaryPairLookupProgram :
    Program (ℕ × ℕ) (P.K × P.K)
      (prodBitEncoding N_booleanCSPProductTypeUnaryLookup N_booleanCSPProductTypeUnaryLookup) (PairBits P) := by
  let label := projectFirst N_booleanCSPProductTypeUnaryLookup N_booleanCSPProductTypeUnaryLookup
  let port := projectSecond N_booleanCSPProductTypeUnaryLookup N_booleanCSPProductTypeUnaryLookup
  let rows := constant (prodBitEncoding N_booleanCSPProductTypeUnaryLookup N_booleanCSPProductTypeUnaryLookup) (PairRowsBits P)
    (data.unaryPairRows P language)
  let row := (selectFramedListGetD (PairListBits P) []).comp
    (label.fanout rows)
  exact (selectFramedListGetD (PairBits P) (1, 1)).comp
    (port.fanout row)

/-- The unary pair lookup program reads the unary pair of a label at a port. -/
@[simp] theorem fixedProductTypeUnaryPairLookupProgram_run
    (label port : ℕ) :
    (fixedProductTypeUnaryPairLookupProgram
      P language data).run (label, port) =
      (((data.unaryPairRows P language).getD label []).getD
        port (1, 1)) := rfl

/-- The unary pair lookup program returns the unary weights of each port. -/
theorem fixedProductTypeUnaryPairLookupProgram_valid
    (label : Fin language.signatureCount)
    (port : Fin (language.arity label)) :
    (fixedProductTypeUnaryPairLookupProgram P language data).run
      (label.val, port.val) =
        (data.unary label port 0, data.unary label port 1) := by
  rw [fixedProductTypeUnaryPairLookupProgram_run]
  simp [FixedLanguageProductTypeData.unaryPairRows]

end SymPlGH.Bridge
