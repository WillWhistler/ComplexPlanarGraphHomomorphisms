module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceProductPacket
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Fixed local factor tables for unary product Boolean CSPs

The language and its unary factorization are fixed. Finite tables of
local scalars and per-port Boolean weight pairs are printed as program
constants. Numeric source labels and port positions select from those
tables in standard TM2 time. No per-instance factor is hardcoded.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageUnaryTensorData P language)

abbrev N_booleanCSPUnaryProductFixedLookup := natBitEncoding
noncomputable abbrev BooleanCSPUnaryProductFixedLookup.PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open BooleanCSPUnaryProductFixedLookup
noncomputable abbrev BooleanCSPUnaryProductFixedLookup.PairListBits := listBitEncoding (PairBits P)
noncomputable abbrev BooleanCSPUnaryProductFixedLookup.PairRowsBits := listBitEncoding (PairListBits P)

/-- Fixed scalar table in language-label order. -/
noncomputable def FixedLanguageUnaryTensorData.scalarTable : List P.K :=
  List.ofFn data.scalar

/-- Fixed port-pair table in language-label and port order. -/
noncomputable def FixedLanguageUnaryTensorData.factorPairRows :
    List (List (P.K × P.K)) :=
  List.ofFn fun label : Fin language.signatureCount =>
    List.ofFn fun port : Fin (language.arity label) =>
      (data.factor label port 0, data.factor label port 1)

/-- Lookup of a fixed local scalar from a physical numeric label.
Malformed labels return the multiplicative identity. -/
noncomputable def fixedUnaryProductScalarLookupProgram :
    Program ℕ P.K N_booleanCSPUnaryProductFixedLookup P.bitEncoding :=
  (selectFramedListGetD P.bitEncoding 1).comp
    ((Program.identity N_booleanCSPUnaryProductFixedLookup).fanout
      (constant N_booleanCSPUnaryProductFixedLookup (listBitEncoding P.bitEncoding)
        (data.scalarTable P language)))

/-- The scalar lookup program reads the scalar table. -/
@[simp] theorem fixedUnaryProductScalarLookupProgram_run
    (label : ℕ) :
    (fixedUnaryProductScalarLookupProgram P language data).run label =
      (data.scalarTable P language).getD label 1 := by
  rfl

/-- Lookup of the two fixed unary weights at one local port.
Malformed labels or port positions return `(1, 1)`. -/
noncomputable def fixedUnaryProductPairLookupProgram :
    Program (ℕ × ℕ) (P.K × P.K)
      (prodBitEncoding N_booleanCSPUnaryProductFixedLookup N_booleanCSPUnaryProductFixedLookup) (PairBits P) := by
  let label := projectFirst N_booleanCSPUnaryProductFixedLookup N_booleanCSPUnaryProductFixedLookup
  let port := projectSecond N_booleanCSPUnaryProductFixedLookup N_booleanCSPUnaryProductFixedLookup
  let rows := constant (prodBitEncoding N_booleanCSPUnaryProductFixedLookup N_booleanCSPUnaryProductFixedLookup) (PairRowsBits P)
    (data.factorPairRows P language)
  let row := (selectFramedListGetD (PairListBits P) []).comp
    (label.fanout rows)
  exact (selectFramedListGetD (PairBits P) (1, 1)).comp
    (port.fanout row)

/-- The pair lookup program reads the factor pair of a label at a port. -/
@[simp] theorem fixedUnaryProductPairLookupProgram_run
    (label port : ℕ) :
    (fixedUnaryProductPairLookupProgram P language data).run
      (label, port) =
    (((data.factorPairRows P language).getD label []).getD
      port (1, 1)) := by
  rfl

end SymPlGH.Bridge
