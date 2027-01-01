module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSwap
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithPrimePowerPivotAlgebra
public import SymPlGH.Bridge.Numeric.NumericReachableMinimumProgram
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListEnumerateNested
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Source-paid minimum-valuation search in a dense active block

For fixed `p` and exponent, a finite residue table supplies truncated
valuations. The source-encoded active start only masks existing
physical coefficient positions. A costed numeric minimum fold and
first-occurrence lookup select a row-major witness.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDensePivotSelector := natBitEncoding
abbrev FiniteNetworkCyclicSmithDensePivotSelector.NL := listBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector
open FiniteNetworkCyclicSmithDensePivotSelector
abbrev FiniteNetworkCyclicSmithDensePivotSelector.NLL := listBitEncoding NL
abbrev Row_finiteNetworkCyclicSmithDensePivotSelector := prodBitEncoding NL N_finiteNetworkCyclicSmithDensePivotSelector
abbrev Rows_finiteNetworkCyclicSmithDensePivotSelector := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotSelector
abbrev FiniteNetworkCyclicSmithDensePivotSelector.Position := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector
abbrev FiniteNetworkCyclicSmithDensePivotSelector.Triple := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector)
abbrev FiniteNetworkCyclicSmithDensePivotSelector.Triples := listBitEncoding Triple
abbrev FiniteNetworkCyclicSmithDensePivotSelector.Tagged := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector Triple
abbrev TagList := listBitEncoding Tagged
abbrev TagValues := listBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector
abbrev FiniteNetworkCyclicSmithDensePivotSelector.ClientInput := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector Triple
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotSelector.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotSelector
noncomputable abbrev Input_finiteNetworkCyclicSmithDensePivotSelector :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector DenseEncoding
abbrev FiniteNetworkCyclicSmithDensePivotSelector.Result := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotSelector Triple

/-- Fixed finite table for canonical residues of `p ^ exponent`.
Its default is the zero-entry sentinel `exponent`. -/
noncomputable def fixedTruncatedPValProgram
    (p exponent : ℕ) : Program ℕ ℕ N_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector :=
  fixedFiniteValueTableProgram N_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector
    (List.range (p ^ exponent))
    (truncatedPVal p exponent) exponent

/-- On a value below `p ^ exponent`, the program returns the truncated `p`-adic valuation of the
    value. -/
theorem fixedTruncatedPValProgram_canonical
    (p exponent value : ℕ) (hvalue : value < p ^ exponent) :
    (fixedTruncatedPValProgram p exponent).run value =
      truncatedPVal p exponent value := by
  exact fixedFiniteValueTableProgram_mem N_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector
    (List.range (p ^ exponent))
    (truncatedPVal p exponent) exponent value
      (List.mem_range.mpr hvalue)

/-- Physical row and column indices together with the source
coefficient. -/
def denseCoefficientPositions (system : DenseSystemWord) :
    List (ℕ × (ℕ × ℕ)) :=
  nestedFramedPositions (system.2.map Prod.fst)

/-- Inactive positions have sentinel valuation. On a canonical dense
system every active entry uses its exact truncated valuation. -/
noncomputable def densePivotTag
    (p exponent start : ℕ) (entry : ℕ × (ℕ × ℕ)) : ℕ :=
  if start ≤ entry.1 ∧ start ≤ entry.2.1 then
    (fixedTruncatedPValProgram p exponent).run entry.2.2
  else exponent

/-- One costed active mask and fixed-table valuation lookup. -/
noncomputable def densePivotTagClientProgram
    (p exponent : ℕ) :
    Program (ℕ × (ℕ × (ℕ × ℕ)))
      (ℕ × (ℕ × (ℕ × ℕ)))
      ClientInput Tagged := by
  let start : Program _ ℕ ClientInput N_finiteNetworkCyclicSmithDensePivotSelector :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotSelector Triple
  let entry : Program _ (ℕ × (ℕ × ℕ)) ClientInput Triple :=
    projectSecond N_finiteNetworkCyclicSmithDensePivotSelector Triple
  let row : Program _ ℕ ClientInput N_finiteNetworkCyclicSmithDensePivotSelector :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotSelector Position).comp entry
  let columnValue : Program _ (ℕ × ℕ) ClientInput Position :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotSelector Position).comp entry
  let column : Program _ ℕ ClientInput N_finiteNetworkCyclicSmithDensePivotSelector :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector).comp columnValue
  let value : Program _ ℕ ClientInput N_finiteNetworkCyclicSmithDensePivotSelector :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector).comp columnValue
  let notBool : Program Bool Bool boolBitEncoding boolBitEncoding :=
    ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not
  let rowActive : Program _ Bool ClientInput boolBitEncoding :=
    notBool.comp (lessThan.comp (row.fanout start))
  let columnActive : Program _ Bool ClientInput boolBitEncoding :=
    notBool.comp (lessThan.comp (column.fanout start))
  let active : Program _ Bool ClientInput boolBitEncoding :=
    andBoolProgram.comp (rowActive.fanout columnActive)
  let valuation : Program _ ℕ ClientInput N_finiteNetworkCyclicSmithDensePivotSelector :=
    (fixedTruncatedPValProgram p exponent).comp value
  let selected : Program _ ℕ ClientInput N_finiteNetworkCyclicSmithDensePivotSelector :=
    (selectByBool N_finiteNetworkCyclicSmithDensePivotSelector).comp
      (active.fanout
        (valuation.fanout
          (constant ClientInput N_finiteNetworkCyclicSmithDensePivotSelector exponent)))
  exact selected.fanout entry

/-- The pivot tag client returns the pivot tag of the entry paired with the entry itself. -/
@[simp] theorem densePivotTagClientProgram_run
    (p exponent start row column value : ℕ) :
    (densePivotTagClientProgram p exponent).run
        (start, (row, (column, value))) =
      (densePivotTag p exponent start
        (row, (column, value)),
        (row, (column, value))) := by
  simp [densePivotTagClientProgram, densePivotTag]

/-- Every output position is generated by an existing coefficient
frame; the source start controls only the active mask. -/
noncomputable def densePivotTagsProgram
    (p exponent : ℕ) :
    Program (ℕ × DenseSystemWord)
      (List (ℕ × (ℕ × (ℕ × ℕ))))
      Input_finiteNetworkCyclicSmithDensePivotSelector TagList := by
  let start : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotSelector DenseEncoding
  let system : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDensePivotSelector DenseEncoding :=
    projectSecond N_finiteNetworkCyclicSmithDensePivotSelector DenseEncoding
  let rows : Program _ (List (List ℕ × ℕ)) Input_finiteNetworkCyclicSmithDensePivotSelector Rows_finiteNetworkCyclicSmithDensePivotSelector :=
    (projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotSelector).comp system
  let coefficients : Program _ (List (List ℕ)) Input_finiteNetworkCyclicSmithDensePivotSelector NLL :=
    (mapFramedList (projectFirst NL N_finiteNetworkCyclicSmithDensePivotSelector)).comp rows
  let entries : Program _ (List (ℕ × (ℕ × ℕ)))
      Input_finiteNetworkCyclicSmithDensePivotSelector Triples :=
    (enumerateNestedFramedList N_finiteNetworkCyclicSmithDensePivotSelector).comp coefficients
  exact (retainedWordRow
    (densePivotTagClientProgram p exponent)).comp
      (start.fanout entries)

/-- The pivot tags program pairs each coefficient position of the system with its pivot tag. -/
@[simp] theorem densePivotTagsProgram_run
    (p exponent start : ℕ) (system : DenseSystemWord) :
    (densePivotTagsProgram p exponent).run
        (start, system) =
      (denseCoefficientPositions system).map fun entry =>
        (densePivotTag p exponent start entry, entry) := by
  have hprojection :
      (projectFirst NL N_finiteNetworkCyclicSmithDensePivotSelector).run =
        (Prod.fst : List ℕ × ℕ → List ℕ) := rfl
  simp [densePivotTagsProgram, denseCoefficientPositions,
    hprojection]

/-- Least masked valuation and its first row-major physical witness.
The witness is meaningful when the least value is below `exponent`. -/
noncomputable def densePivotSelectProgram
    (p exponent : ℕ) :
    Program (ℕ × DenseSystemWord)
      (ℕ × (ℕ × (ℕ × ℕ))) Input_finiteNetworkCyclicSmithDensePivotSelector Result := by
  let tags : Program _ (List (ℕ × (ℕ × (ℕ × ℕ))))
      Input_finiteNetworkCyclicSmithDensePivotSelector TagList :=
    densePivotTagsProgram p exponent
  let values : Program _ (List ℕ) Input_finiteNetworkCyclicSmithDensePivotSelector TagValues :=
    (mapFramedList (projectFirst N_finiteNetworkCyclicSmithDensePivotSelector Triple)).comp tags
  let least : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector :=
    SymPlGH.Bridge.numericReachedMinimumProgram.comp
      ((constant Input_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector exponent).fanout values)
  let first : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotSelector N_finiteNetworkCyclicSmithDensePivotSelector :=
    (firstIndexFramedList N_finiteNetworkCyclicSmithDensePivotSelector).comp (least.fanout values)
  let selected : Program _ (ℕ × (ℕ × (ℕ × ℕ)))
      Input_finiteNetworkCyclicSmithDensePivotSelector Tagged :=
    (selectFramedListGetD Tagged
      (exponent, (0, (0, 0)))).comp (first.fanout tags)
  let position : Program _ (ℕ × (ℕ × ℕ)) Input_finiteNetworkCyclicSmithDensePivotSelector Triple :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotSelector Triple).comp selected
  exact least.fanout position

/-- The selector program returns the first entry of minimum valuation in the active block. -/
@[simp] theorem densePivotSelectProgram_run
    (p exponent start : ℕ) (system : DenseSystemWord) :
    (densePivotSelectProgram p exponent).run
        (start, system) =
      let tags := (denseCoefficientPositions system).map fun entry =>
        (densePivotTag p exponent start entry, entry)
      let least := (tags.map Prod.fst).foldl min exponent
      (least, tags[(tags.map Prod.fst).idxOf least]?.getD
        (exponent, (0, (0, 0))) |>.2) := by
  have hprojection :
      (projectFirst N_finiteNetworkCyclicSmithDensePivotSelector Triple).run =
        (Prod.fst : ℕ × (ℕ × (ℕ × ℕ)) → ℕ) := rfl
  simp [densePivotSelectProgram, hprojection]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
