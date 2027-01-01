module

public import SymPlGH.Bridge.Numeric.NumericUndirectedComponentRootProgram
public import SymPlGH.Bridge.Numeric.NumericPrimalEndpointRowProgram
public import SymPlGH.Bridge.PlaneNumericMapTables
public import SymPlGH.Complexity.Structured.RetainedWordRow


/-!
# Source-paid component roots of official darts

The numeric map tables print one oriented endpoint pair per physical
dart. A bounded undirected reachability scan gives the least vertex
identifier in the component of each dart's initial vertex. The
rotation table supplies one physical frame per possible identifier.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericRawComponentRootRowProgram := natBitEncoding
abbrev LN_numericRawComponentRootRowProgram := listBitEncoding N_numericRawComponentRootRowProgram
abbrev NumericRawComponentRootRowProgram.Pair := prodBitEncoding N_numericRawComponentRootRowProgram N_numericRawComponentRootRowProgram
open NumericRawComponentRootRowProgram
abbrev NumericRawComponentRootRowProgram.Pairs := listBitEncoding Pair
abbrev NumericRawComponentRootRowProgram.Data := prodBitEncoding Pairs LN_numericRawComponentRootRowProgram
abbrev NumericRawComponentRootRowProgram.Input := prodBitEncoding Data N_numericRawComponentRootRowProgram

/-- Least connected vertex ID at one numbered dart, for a supplied
endpoint row and rotation table. -/
noncomputable def numericRawComponentRootAtProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × ℕ) ℕ Input N_numericRawComponentRootRowProgram := by
  let data : Program _ _ Input Data := projectFirst Data N_numericRawComponentRootRowProgram
  let dart : Program _ _ Input N_numericRawComponentRootRowProgram := projectSecond Data N_numericRawComponentRootRowProgram
  let rotation : Program _ _ Input LN_numericRawComponentRootRowProgram :=
    (projectSecond Pairs LN_numericRawComponentRootRowProgram).comp data
  let start := numericOrbitIdentifierProgram.comp
    (rotation.fanout dart)
  exact numericUndirectedComponentRootProgram.comp
    (data.fanout start)

/-- The root program computes the component root of a dart. -/
@[simp] theorem numericRawComponentRootAtProgram_run
    (endpoints : List (ℕ × ℕ))
    (rotation : List ℕ) (dart : ℕ) :
    numericRawComponentRootAtProgram.run
      ((endpoints, rotation), dart) =
        numericUndirectedComponentRootProgram.run
          ((endpoints, rotation),
            numericOrbitIdentifierProgram.run (rotation, dart)) :=
  rfl


/-- One component root per physical dart, computed from a proof-free
numeric official code. -/
noncomputable def numericRawComponentRootRowProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding LN_numericRawComponentRootRowProgram := by
  let tables := numericRawMapTablesProgram
  let endpoints := numericPrimalEndpointRowProgram.comp tables
  let rotation := numericRawRotationTableProgram
  let darts := numericFramedIndexRowProgram.comp rotation
  let data := endpoints.fanout rotation
  exact (retainedWordRow numericRawComponentRootAtProgram).comp
    (data.fanout darts)

/-- The root row program lists the component root of every dart. -/
@[simp] theorem numericRawComponentRootRowProgram_run
    (raw : NumericCode) :
    numericRawComponentRootRowProgram.run raw =
      let rotation := numericRawRotationTable raw
      let endpoints := numericPrimalEndpointRowProgram.run
        (rotation, numericRawPairingTable raw)
      (List.range rotation.length).map fun dart =>
        numericUndirectedComponentRootProgram.run
          ((endpoints, rotation),
            numericOrbitIdentifierProgram.run (rotation, dart)) := by
  simp [numericRawComponentRootRowProgram]

end SymPlGH.Bridge
