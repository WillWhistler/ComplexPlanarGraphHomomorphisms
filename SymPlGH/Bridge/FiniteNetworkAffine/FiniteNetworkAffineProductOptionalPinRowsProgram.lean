module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOptionalPinRows
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid common-modulus rows for optional physical pins

The input contains a unary edge count and a framed optional pin word.
The fixed presentation and basis compile to a finite coordinate table.
An absent or out-of-range pin prints one visibly invalid row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductOptionalPinRowsProgram := natBitEncoding
abbrev U_finiteNetworkAffineProductOptionalPinRowsProgram := unaryNatBitEncoding
abbrev Pair_finiteNetworkAffineProductOptionalPinRowsProgram := prodBitEncoding N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram
abbrev OptPair := optionBitEncoding Pair_finiteNetworkAffineProductOptionalPinRowsProgram
abbrev FiniteNetworkAffineProductOptionalPinRowsProgram.PinInput := prodBitEncoding U_finiteNetworkAffineProductOptionalPinRowsProgram OptPair
open FiniteNetworkAffineProductOptionalPinRowsProgram
abbrev Indexed_finiteNetworkAffineProductOptionalPinRowsProgram := prodBitEncoding N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram
abbrev EdgeIndexed := prodBitEncoding N_finiteNetworkAffineProductOptionalPinRowsProgram Indexed_finiteNetworkAffineProductOptionalPinRowsProgram
abbrev Row_finiteNetworkAffineProductOptionalPinRowsProgram := prodBitEncoding (listBitEncoding Pair_finiteNetworkAffineProductOptionalPinRowsProgram) N_finiteNetworkAffineProductOptionalPinRowsProgram
abbrev Rows_finiteNetworkAffineProductOptionalPinRowsProgram := listBitEncoding Row_finiteNetworkAffineProductOptionalPinRowsProgram
abbrev OptPairs := listBitEncoding OptPair
abbrev FiniteNetworkAffineProductOptionalPinRowsProgram.WordInput := prodBitEncoding U_finiteNetworkAffineProductOptionalPinRowsProgram OptPairs

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- One printed factor equality row from its physical edge, factor
number, and canonical coordinate. -/
noncomputable def pinFactorRowClient :
    Program (ℕ × (ℕ × ℕ)) NumericRow
      EdgeIndexed Row_finiteNetworkAffineProductOptionalPinRowsProgram := by
  let edge : Program _ ℕ EdgeIndexed N_finiteNetworkAffineProductOptionalPinRowsProgram := projectFirst N_finiteNetworkAffineProductOptionalPinRowsProgram Indexed_finiteNetworkAffineProductOptionalPinRowsProgram
  let indexed : Program _ (ℕ × ℕ) EdgeIndexed Indexed_finiteNetworkAffineProductOptionalPinRowsProgram :=
    projectSecond N_finiteNetworkAffineProductOptionalPinRowsProgram Indexed_finiteNetworkAffineProductOptionalPinRowsProgram
  let factor : Program _ ℕ EdgeIndexed N_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (projectFirst N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram).comp indexed
  let coordinate : Program _ ℕ EdgeIndexed N_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (projectSecond N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram).comp indexed
  let flatIndex : Program _ ℕ EdgeIndexed N_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (affineProductVariableIndexProgram C.factorCount).comp
      (edge.fanout factor)
  let term : Program _ (ℕ × ℕ) EdgeIndexed Pair_finiteNetworkAffineProductOptionalPinRowsProgram :=
    flatIndex.fanout
      (constant EdgeIndexed N_finiteNetworkAffineProductOptionalPinRowsProgram (1 % C.commonModulus))
  let terms : Program _ (List (ℕ × ℕ)) EdgeIndexed
      (listBitEncoding Pair_finiteNetworkAffineProductOptionalPinRowsProgram) :=
    (singletonFramedList Pair_finiteNetworkAffineProductOptionalPinRowsProgram).comp term
  exact terms.fanout coordinate

/-- The pin factor row client writes the row pinning one factor of an edge to a coordinate. -/
@[simp] theorem pinFactorRowClient_run
    (edge factor coordinate : ℕ) :
    C.pinFactorRowClient.run (edge, (factor, coordinate)) =
      ([(C.variableIndex edge factor, 1 % C.commonModulus)],
        coordinate) := by
  simp [pinFactorRowClient,
    FixedAffineProductPresentation.variableIndex]

/-- All factor rows for one physical edge and a fixed-table label. -/
noncomputable def pinRowsAtLabelProgram {d : ℕ}
    (basis : Fin d ≃ G) :
    Program (ℕ × ℕ) (List NumericRow)
      Pair_finiteNetworkAffineProductOptionalPinRowsProgram Rows_finiteNetworkAffineProductOptionalPinRowsProgram := by
  let edge : Program _ ℕ Pair_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram := projectFirst N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram
  let label : Program _ ℕ Pair_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram := projectSecond N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram
  let coordinates : Program _ (List ℕ) Pair_finiteNetworkAffineProductOptionalPinRowsProgram
      (listBitEncoding N_finiteNetworkAffineProductOptionalPinRowsProgram) :=
    (C.labelRowAtProgram basis).comp label
  let indexed : Program _ (List (ℕ × ℕ)) Pair_finiteNetworkAffineProductOptionalPinRowsProgram
      (listBitEncoding Indexed_finiteNetworkAffineProductOptionalPinRowsProgram) :=
    (enumerateFramedList N_finiteNetworkAffineProductOptionalPinRowsProgram).comp coordinates
  exact (retainedWordRow C.pinFactorRowClient).comp
    (edge.fanout indexed)

/-- The pin rows program writes one pin row per factor of the label row. -/
@[simp] theorem pinRowsAtLabelProgram_run {d : ℕ}
    (basis : Fin d ≃ G) (edge label : ℕ) :
    (C.pinRowsAtLabelProgram basis).run (edge, label) =
      (C.labelRowAt basis label).mapIdx fun factor coordinate =>
        ([(C.variableIndex edge factor, 1 % C.commonModulus)],
          coordinate) := by
  simp [pinRowsAtLabelProgram, retainedWordRow_run,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  funext factor
  simp

/-- On typed inputs the pin rows program computes the pin rows of the edge and label. -/
theorem pinRowsAtLabelProgram_typed
    {d edgeCount : ℕ} (basis : Fin d ≃ G)
    (edge : Fin edgeCount) (label : Fin d) :
    (C.pinRowsAtLabelProgram basis).run (edge.val, label.val) =
      C.pinRows basis [(edge, label)] := by
  rw [C.pinRowsAtLabelProgram_run, C.labelRowAt_typed]
  simp only [pinRows, List.map_singleton, List.flatten_singleton]
  rw [FixedAffineProductPresentation.stateRow,
    List.mapIdx_eq_ofFn]
  simp [FixedAffineProductPresentation.pinFactorRow]

/-- Print one optional pin block. Its edge count is unary in the
source; every factor row comes from a fixed coordinate table. -/
noncomputable def optionalPinRowsProgram {d : ℕ}
    (basis : Fin d ≃ G) :
    Program (ℕ × Option (ℕ × ℕ)) (List NumericRow)
      PinInput Rows_finiteNetworkAffineProductOptionalPinRowsProgram := by
  let edgeCountUnary : Program _ ℕ PinInput U_finiteNetworkAffineProductOptionalPinRowsProgram :=
    projectFirst U_finiteNetworkAffineProductOptionalPinRowsProgram OptPair
  let edgeCount : Program _ ℕ PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram :=
    unaryToBinary.comp edgeCountUnary
  let optional : Program _ (Option (ℕ × ℕ)) PinInput OptPair :=
    projectSecond U_finiteNetworkAffineProductOptionalPinRowsProgram OptPair
  let present : Program _ Bool PinInput boolBitEncoding :=
    (optionIsSome Pair_finiteNetworkAffineProductOptionalPinRowsProgram).comp optional
  let pair : Program _ (ℕ × ℕ) PinInput Pair_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (optionGetD Pair_finiteNetworkAffineProductOptionalPinRowsProgram (0, 0)).comp optional
  let edge : Program _ ℕ PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (projectFirst N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram).comp pair
  let label : Program _ ℕ PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (projectSecond N_finiteNetworkAffineProductOptionalPinRowsProgram N_finiteNetworkAffineProductOptionalPinRowsProgram).comp pair
  let edgeValid : Program _ Bool PinInput boolBitEncoding :=
    lessThan.comp (edge.fanout edgeCount)
  let labelValid : Program _ Bool PinInput boolBitEncoding :=
    lessThan.comp (label.fanout (constant PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram d))
  let valid : Program _ Bool PinInput boolBitEncoding :=
    andBoolProgram.comp
      (present.fanout
        (andBoolProgram.comp (edgeValid.fanout labelValid)))
  let rows : Program _ (List NumericRow) PinInput Rows_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (C.pinRowsAtLabelProgram basis).comp pair
  let dimension : Program _ ℕ PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram :=
    multiplication.comp
      (edgeCount.fanout
        (constant PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram C.factorCount))
  let sentinelTerm : Program _ (ℕ × ℕ) PinInput Pair_finiteNetworkAffineProductOptionalPinRowsProgram :=
    dimension.fanout (constant PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram 0)
  let sentinelTerms : Program _ (List (ℕ × ℕ)) PinInput
      (listBitEncoding Pair_finiteNetworkAffineProductOptionalPinRowsProgram) :=
    (singletonFramedList Pair_finiteNetworkAffineProductOptionalPinRowsProgram).comp sentinelTerm
  let sentinelRow : Program _ NumericRow PinInput Row_finiteNetworkAffineProductOptionalPinRowsProgram :=
    sentinelTerms.fanout (constant PinInput N_finiteNetworkAffineProductOptionalPinRowsProgram 0)
  let invalid : Program _ (List NumericRow) PinInput Rows_finiteNetworkAffineProductOptionalPinRowsProgram :=
    (singletonFramedList Row_finiteNetworkAffineProductOptionalPinRowsProgram).comp sentinelRow
  exact (selectByBool Rows_finiteNetworkAffineProductOptionalPinRowsProgram).comp
    (valid.fanout (rows.fanout invalid))

/-- The optional pin rows program computes the optional pin rows of an equation. -/
@[simp] theorem optionalPinRowsProgram_run {d : ℕ}
    (basis : Fin d ≃ G)
    (edgeCount : ℕ) (equation : Option (ℕ × ℕ)) :
    (C.optionalPinRowsProgram basis).run (edgeCount, equation) =
      C.optionalPinRows basis edgeCount equation := by
  cases equation with
  | none =>
      simp [optionalPinRowsProgram, optionalPinRows,
        typedWirePin?, invalidWirePinRow]
  | some pair =>
      rcases pair with ⟨edge, label⟩
      by_cases hedge : edge < edgeCount
      · by_cases hlabel : label < d
        · simp [optionalPinRowsProgram, optionalPinRows,
            typedWirePin?, hedge, hlabel,
            C.pinRowsAtLabelProgram_typed basis
              ⟨edge, hedge⟩ ⟨label, hlabel⟩]
        · simp [optionalPinRowsProgram, optionalPinRows,
            typedWirePin?, hedge, hlabel, invalidWirePinRow]
      · simp [optionalPinRowsProgram, optionalPinRows,
          typedWirePin?, hedge, invalidWirePinRow]

/-- Map the source-paid local printer over a framed optional pin
word, then concatenate its factor blocks in pin order. -/
noncomputable def optionalPinRowsWordProgram {d : ℕ}
    (basis : Fin d ≃ G) :
    Program (ℕ × List (Option (ℕ × ℕ))) (List NumericRow)
      WordInput Rows_finiteNetworkAffineProductOptionalPinRowsProgram :=
  (flattenFramedList Row_finiteNetworkAffineProductOptionalPinRowsProgram).comp
    (retainedWordRow (C.optionalPinRowsProgram basis))

/-- The optional pin rows word program computes the optional pin rows of all equations. -/
@[simp] theorem optionalPinRowsWordProgram_run {d : ℕ}
    (basis : Fin d ≃ G)
    (edgeCount : ℕ) (equations : List (Option (ℕ × ℕ))) :
    (C.optionalPinRowsWordProgram basis).run
      (edgeCount, equations) =
      C.optionalPinRowsWord basis edgeCount equations := by
  simp [optionalPinRowsWordProgram, optionalPinRowsWord,
    retainedWordRow_run]

end FixedAffineProductPresentation
end SymPlGH.Bridge
