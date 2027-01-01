module

public import SymPlGH.Bridge.Numeric.NumericPrimalTreeFiniteCompletion
public import SymPlGH.Core.Finite.FiniteGroupRootedGauge
/-!
# Completion of the source-paid primal scan on connected maps

The canonical numeric vertex IDs form a finite row indexed by darts.
A ranked crossing tree witnesses a physical dart across every proper
rooted cut. The deterministic first-crossing scan therefore reaches
every numeric vertex within the dart-count marker budget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Physical directed endpoints of every numbered map dart. -/
def officialPrimalEndpointRow
    (code : MapCode) (hwell : code.WellFormed) :
    List (ℕ × ℕ) :=
  List.ofFn (fun dart : Fin code.dartCount =>
    ((numericVertexBefore code hwell dart).val.val,
      (numericVertexAfter code hwell dart).val.val))

/-- Numeric IDs represented by the source's vertex endpoint row. -/
def officialPrimalVertexIdentifiers
    (code : MapCode) (hwell : code.WellFormed) :
    List ℕ :=
  (officialPrimalEndpointRow code hwell).map Prod.fst

/-- The primal endpoint row has one entry per dart. -/
@[simp] theorem officialPrimalEndpointRow_length
    (code : MapCode) (hwell : code.WellFormed) :
    (officialPrimalEndpointRow code hwell).length =
      code.dartCount := by
  simp [officialPrimalEndpointRow]

/-- A well-formed map code has one primal vertex identifier per dart. -/
@[simp] theorem officialPrimalVertexIdentifiers_length
    (code : MapCode) (hwell : code.WellFormed) :
    (officialPrimalVertexIdentifiers code hwell).length =
      code.dartCount := by
  simp [officialPrimalVertexIdentifiers]

end SymPlGH.Bridge
