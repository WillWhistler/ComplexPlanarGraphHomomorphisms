module

public import SymPlGH.Problem.Binary.BinaryMixedHolantPhysicalLocalKey
public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOneLocalNormalForm
public import SymPlGH.Problem.Binary.BinaryMixedHolantResponseSize
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Source-paid fixed case-one port factors

For a fixed roster satisfying CFGW case, all unary factors are
constant field values. The public source prints only a vertex label,
an ordered local port index, and one Boolean colour. A fixed finite
table returns the factor, including high-arity degenerate tensors.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCaseOnePaidUnaryTable := SymPlGH.natBitEncoding
abbrev NN_binaryMixedHolantCaseOnePaidUnaryTable := SymPlGH.prodBitEncoding N_binaryMixedHolantCaseOnePaidUnaryTable N_binaryMixedHolantCaseOnePaidUnaryTable
abbrev BinaryMixedHolantCaseOnePaidUnaryTable.F2 := SymPlGH.finBitEncoding 2
open BinaryMixedHolantCaseOnePaidUnaryTable
abbrev Key_binaryMixedHolantCaseOnePaidUnaryTable := (ℕ × ℕ) × Fin 2
abbrev KeyBits := SymPlGH.prodBitEncoding NN_binaryMixedHolantCaseOnePaidUnaryTable F2

/-- All legal fixed roster label, ordered port, and colour keys. -/
def binaryMixedCaseOnePortKeys
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    List Key_binaryMixedHolantCaseOnePaidUnaryTable :=
  (List.finRange roster.length).flatMap fun j =>
    (List.finRange (roster.get j).arity).flatMap fun port =>
      (List.finRange 2).map fun bit => ((j.val, port.val), bit)

/-- Total fixed-factor readout; malformed labels or port numbers use
one, while every legal key returns its exact chosen case-one factor. -/
def binaryMixedCaseOnePortFactorAtKey
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) (key : Key_binaryMixedHolantCaseOnePaidUnaryTable) : E.K :=
  if hlabel : key.1.1 < roster.length then
    let j : Fin roster.length := ⟨key.1.1, hlabel⟩
    if hport : key.1.2 < (roster.get j).arity then
      binaryMixedCaseOnePortFactor E roster hcase j
        ⟨key.1.2, hport⟩ key.2
    else 1
  else 1

/-- The full fixed table is printed as a constant machine word once
the roster and its case-one witnesses are fixed. -/
noncomputable def binaryMixedCaseOnePortFactorTableProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program Key_binaryMixedHolantCaseOnePaidUnaryTable E.K KeyBits
      (binaryMixedHolantValueCodec E).bitEncoding :=
  fixedFiniteValueTableProgram KeyBits
    (binaryMixedHolantValueCodec E).bitEncoding
    (binaryMixedCaseOnePortKeys E roster)
    (binaryMixedCaseOnePortFactorAtKey E roster hcase) 1

/-- One complete paid public-port unary lookup: print the local key,
then read its constant fixed-roster table at the supplied colour. -/
noncomputable def binaryMixedCaseOnePhysicalUnaryProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program ((BinaryMixedHolantRaw × ℕ) × Fin 2) E.K
      (SymPlGH.prodBitEncoding
        (SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePaidUnaryTable) F2)
      (binaryMixedHolantValueCodec E).bitEncoding := by
  let context : Program _ _ _
      (SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePaidUnaryTable) :=
    projectFirst
      (SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePaidUnaryTable) F2
  let colour : Program _ _ _ F2 :=
    projectSecond
      (SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePaidUnaryTable) F2
  let key := binaryMixedPhysicalLocalKeyProgram.comp context
  exact (binaryMixedCaseOnePortFactorTableProgram E roster hcase).comp
    (key.fanout colour)

/-- The physical unary program at a port and bit reads the case-one port factor table at the port's
    local key and that bit. -/
@[simp] theorem binaryMixedCaseOnePhysicalUnaryProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (raw : BinaryMixedHolantRaw) (port : ℕ) (bit : Fin 2) :
    (binaryMixedCaseOnePhysicalUnaryProgram E roster hcase).run
      ((raw, port), bit) =
        (binaryMixedCaseOnePortFactorTableProgram E roster hcase).run
          (binaryMixedPhysicalLocalKey raw port, bit) := by
  simp [binaryMixedCaseOnePhysicalUnaryProgram]

end SymPlGH.GHStatement
