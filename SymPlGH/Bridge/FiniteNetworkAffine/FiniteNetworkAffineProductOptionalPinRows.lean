module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductPinRows
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialNonAffineWireEquationsProgram
/-!
# Optional physical wire pins as common-modulus rows

An absent or out-of-range physical pin becomes one invalid sparse row.
A valid pin expands to one equation per fixed cyclic factor. The local
row predicate agrees exactly with the physical wire-equation
predicate, including contradictory duplicate pins and zero factors.
The costed official printer is a separate construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open FiniteNetworkCyclicSmith

/-- Parse one optional physical wire pin into its typed edge and label. -/
def typedWirePin? (edgeCount d : ℕ) :
    Option (ℕ × ℕ) → Option (Fin edgeCount × Fin d)
  | none => none
  | some (edge, label) =>
      if hedge : edge < edgeCount then
        if hlabel : label < d then
          some (⟨edge, hedge⟩, ⟨label, hlabel⟩)
        else none
      else none

/-- A visibly invalid sparse row rejects a missing or out-of-range pin. -/
def FixedAffineProductPresentation.invalidWirePinRow
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    (edgeCount : ℕ) : NumericRow :=
  ([(edgeCount * C.factorCount, 0)], 0)

/-- One optional physical equation expands to all factor rows, or to
one invalid row when the edge or label is malformed. -/
def FixedAffineProductPresentation.optionalPinRows
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (basis : Fin d ≃ G)
    (edgeCount : ℕ)
    (equation : Option (ℕ × ℕ)) : List NumericRow :=
  match typedWirePin? edgeCount d equation with
  | some pin => C.pinRows basis [pin]
  | none => [C.invalidWirePinRow edgeCount]

/-- Expand a physical optional-pin word in order, retaining one
invalid row for each missing or out-of-range pin. -/
def FixedAffineProductPresentation.optionalPinRowsWord
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (basis : Fin d ≃ G)
    (edgeCount : ℕ)
    (equations : List (Option (ℕ × ℕ))) : List NumericRow :=
  (equations.map (C.optionalPinRows basis edgeCount)).flatten

end SymPlGH.Bridge
