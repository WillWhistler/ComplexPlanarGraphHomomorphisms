module

public import SymPlGH.Bridge.Numeric.NumericPrimalTreeFoldProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-printed primal-tree selection records

The physical endpoint row drives exactly one deterministic crossing
scan per dart. The result lists `(child vertex ID, selected parent dart)`
in discovery order. A separate theorem relates this row to official
well-formed map endpoints; connectedness is not needed for the printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_numericRawPrimalTreeSelectedProgram := natBitEncoding
abbrev LN_numericRawPrimalTreeSelectedProgram := listBitEncoding N_numericRawPrimalTreeSelectedProgram
abbrev Edge_numericRawPrimalTreeSelectedProgram := prodBitEncoding N_numericRawPrimalTreeSelectedProgram N_numericRawPrimalTreeSelectedProgram
abbrev NumericRawPrimalTreeSelectedProgram.Edges := listBitEncoding Edge_numericRawPrimalTreeSelectedProgram
open NumericRawPrimalTreeSelectedProgram
abbrev Tail_numericRawPrimalTreeSelectedProgram := prodBitEncoding LN_numericRawPrimalTreeSelectedProgram Edges
abbrev State_numericRawPrimalTreeSelectedProgram := prodBitEncoding Edges Tail_numericRawPrimalTreeSelectedProgram
abbrev Input_numericRawPrimalTreeSelectedProgram := prodBitEncoding Edges N_numericRawPrimalTreeSelectedProgram

/-- Print one unit scan request per physical directed endpoint. -/
noncomputable def numericPrimalTreeMarkersProgram :
    Program (List (ℕ × ℕ)) (List Unit)
      Edges (listBitEncoding unitBitEncoding) :=
  mapFramedList (constant Edge_numericRawPrimalTreeSelectedProgram unitBitEncoding ())

/-- The markers program lists one marker per endpoint. -/
@[simp] theorem numericPrimalTreeMarkersProgram_run
    (endpoints : List (ℕ × ℕ)) :
    numericPrimalTreeMarkersProgram.run endpoints =
      List.replicate endpoints.length () := by
  have hconstant :
      (constant Edge_numericRawPrimalTreeSelectedProgram unitBitEncoding ()).run =
        (fun _ : ℕ × ℕ => ()) := by
    funext value
    rfl
  simp [numericPrimalTreeMarkersProgram, hconstant]

/-- The complete source-paid bounded scan, retaining its endpoint row,
reached IDs and selected records. -/
noncomputable def numericPrimalTreeStateProgram :
    Program (List (ℕ × ℕ) × ℕ) NumericPrimalTreeState
      Input_numericRawPrimalTreeSelectedProgram State_numericRawPrimalTreeSelectedProgram := by
  let endpoints : Program _ _ Input_numericRawPrimalTreeSelectedProgram Edges :=
    projectFirst Edges N_numericRawPrimalTreeSelectedProgram
  let root : Program _ _ Input_numericRawPrimalTreeSelectedProgram N_numericRawPrimalTreeSelectedProgram :=
    projectSecond Edges N_numericRawPrimalTreeSelectedProgram
  let reached := (singletonFramedList N_numericRawPrimalTreeSelectedProgram).comp root
  let selected : Program _ _ Input_numericRawPrimalTreeSelectedProgram Edges :=
    constant Input_numericRawPrimalTreeSelectedProgram Edges []
  let initial := endpoints.fanout (reached.fanout selected)
  let markers := numericPrimalTreeMarkersProgram.comp endpoints
  exact numericPrimalTreeFoldProgram.comp
    (initial.fanout markers)

/-- The primal tree state program folds the primal tree step over the endpoint row from the root. -/
@[simp] theorem numericPrimalTreeStateProgram_run
    (endpoints : List (ℕ × ℕ)) (root : ℕ) :
    numericPrimalTreeStateProgram.run (endpoints, root) =
      stateAfter numericPrimalTreeStep
        (endpoints, ([root], []))
        (List.replicate endpoints.length ()) := by
  simp [numericPrimalTreeStateProgram]

/-- The discovery-ordered `(child ID, parent dart)` row. -/
noncomputable def numericPrimalTreeSelectedProgram :
    Program (List (ℕ × ℕ) × ℕ) (List (ℕ × ℕ))
      Input_numericRawPrimalTreeSelectedProgram Edges := by
  let state := numericPrimalTreeStateProgram
  let tail := (projectSecond Edges Tail_numericRawPrimalTreeSelectedProgram).comp state
  exact (projectSecond LN_numericRawPrimalTreeSelectedProgram Edges).comp tail

/-- The tree selection program runs the primal tree step once per endpoint, starting from the root
    alone, and returns the selected entries. -/
@[simp] theorem numericPrimalTreeSelectedProgram_run
    (endpoints : List (ℕ × ℕ)) (root : ℕ) :
    numericPrimalTreeSelectedProgram.run (endpoints, root) =
      (stateAfter numericPrimalTreeStep
        (endpoints, ([root], []))
        (List.replicate endpoints.length ())).2.2 := by
  simp [numericPrimalTreeSelectedProgram]

/-- The source-paid selected-record printer from an arbitrary official
numeric code. The root is the canonical numeric zero. -/
noncomputable def numericRawPrimalTreeSelectedProgram :
    Program NumericCode (List (ℕ × ℕ))
      numericCodeBitEncoding Edges := by
  let endpoints := numericPrimalEndpointRowProgram.comp
    numericRawMapTablesProgram
  let root : Program NumericCode ℕ
      numericCodeBitEncoding N_numericRawPrimalTreeSelectedProgram :=
    constant numericCodeBitEncoding N_numericRawPrimalTreeSelectedProgram 0
  exact numericPrimalTreeSelectedProgram.comp
    (endpoints.fanout root)

/-- The raw primal tree program runs the primal tree program on the endpoints. -/
@[simp] theorem numericRawPrimalTreeSelectedProgram_run
    (raw : NumericCode) :
    numericRawPrimalTreeSelectedProgram.run raw =
      numericPrimalTreeSelectedProgram.run
        (numericPrimalEndpointRowProgram.run
          (numericRawRotationTable raw,
            numericRawPairingTable raw), 0) := by
  simp [numericRawPrimalTreeSelectedProgram]

end SymPlGH.Bridge
