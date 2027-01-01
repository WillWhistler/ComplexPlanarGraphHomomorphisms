module

public import SymPlGH.Bridge.Numeric.NumericPrimalSelectedDartTableProgram

/-!
# Source-paid vertex-indexed primal selected-dart table

The official numeric map code prints its rotation and pairing tables.
The bounded primal scan prints discovery records, and the same physical
endpoint row supplies one vertex ID per dart for the total lookup row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_numericRawPrimalSelectedDartTable := natBitEncoding
abbrev LN_numericRawPrimalSelectedDartTable := listBitEncoding N_numericRawPrimalSelectedDartTable
private abbrev Pair := prodBitEncoding N_numericRawPrimalSelectedDartTable N_numericRawPrimalSelectedDartTable
private abbrev Pairs := listBitEncoding Pair

/-- The selected parent dart at each physical dart's canonical primal
vertex ID, with zero at the root and on malformed lookup inputs. -/
noncomputable def numericRawPrimalSelectedDartTableProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding LN_numericRawPrimalSelectedDartTable := by
  let endpoints := numericPrimalEndpointRowProgram.comp
    numericRawMapTablesProgram
  let vertexIDs := (mapFramedList
    (projectFirst N_numericRawPrimalSelectedDartTable N_numericRawPrimalSelectedDartTable)).comp endpoints
  let records := numericRawPrimalTreeSelectedProgram
  exact numericPrimalSelectedDartTableProgram.comp
    (records.fanout vertexIDs)

/-- The selected dart table program computes the primal selected darts. -/
@[simp] theorem numericRawPrimalSelectedDartTableProgram_run
    (raw : NumericCode) :
    numericRawPrimalSelectedDartTableProgram.run raw =
      let endpoints := numericPrimalEndpointRowProgram.run
        (numericRawRotationTable raw,
          numericRawPairingTable raw)
      (endpoints.map Prod.fst).map
        (numericPrimalSelectedDartAt
          (numericRawPrimalTreeSelectedProgram.run raw)) := by
  have hfirst : (projectFirst N_numericRawPrimalSelectedDartTable N_numericRawPrimalSelectedDartTable).run =
      (Prod.fst : ℕ × ℕ → ℕ) := rfl
  simp [numericRawPrimalSelectedDartTableProgram,
    hfirst]

end SymPlGH.Bridge
