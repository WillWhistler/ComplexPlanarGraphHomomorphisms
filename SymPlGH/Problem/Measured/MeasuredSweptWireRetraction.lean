module

public import SymPlGH.Problem.RedexDiskCrosscutGluing
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.CompactCollarWindow
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import SymPlGH.Source.Numeric.NumericSweptCurrentRetraction

/-!
# Compare the retraction scan with the measured current wire

A row lists wire occurrences by increasing traversal parameter.
An address may occur more than once. The reader keeps all occurrences
before the first physical passage, including all old transports
traversed before it.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval SymPlGH.Source

/-- A measured row names each encountered original coupon slot in
the order of the actual current wire. Frontier contacts and retained
old transport contacts are complete. -/
structure SweptCurrentWireRow (region transportSites : Set Plane)
    (wire : C(I, Plane)) (point : SweptWireAddress → Plane) (n : ℕ) where
  time : Fin n → I
  ordered : StrictMono time
  event : Fin n → SweptWireContact
  readPoint : ∀ i, wire (time i) = point (event i).2
  onRim : ∀ i, (event i).1 = true ↔ wire (time i) ∈ frontier region
  internal : ∀ i, (event i).1 = false ↔ wire (time i) ∈ transportSites
  rimComplete : ∀ t : I, wire t ∈ frontier region → ∃ i, time i = t
  transportComplete : ∀ t : I, wire t ∈ transportSites → ∃ i, time i = t

namespace SweptCurrentWireRow

variable {region transportSites : Set Plane} {wire : C(I, Plane)}
  {point : SweptWireAddress → Plane} {n : ℕ}
  (r : SweptCurrentWireRow region transportSites wire point n)

/-- The printed row keeps the actual measured order and labels
without identifying two occurrences carrying the same address. -/
def code : List SweptWireContact := List.ofFn r.event

end SweptCurrentWireRow
end PlanarHom.MultiGraph
