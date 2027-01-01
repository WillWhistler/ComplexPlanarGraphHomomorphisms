module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPaletteDomainsValid

/-!
# Per-occurrence domains restricted by physical port pins

A physical pin names an occurrence, an ordered port, and a label. Filtering
the fixed palette-support table at each occurrence gives the local domains
used by LP lookahead. Pin positions are natural numbers in the source word;
an out-of-range port or contradictory pins empty the affected domain.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram

/-- A physical pin on an ordered occurrence port. -/
structure FiniteNetworkPortPin where
  vertex : ℕ
  port : ℕ
  label : ℕ
deriving DecidableEq

/-- A tuple respects every supplied pin at its occurrence. -/
def FiniteNetworkPortPinsAccept
    (pins : List FiniteNetworkPortPin)
    (vertex : ℕ) (labels : List ℕ) : Prop :=
  ∀ pin ∈ pins, pin.vertex = vertex → labels[pin.port]? = some pin.label

instance (pins : List FiniteNetworkPortPin)
    (vertex : ℕ) (labels : List ℕ) :
    Decidable (FiniteNetworkPortPinsAccept pins vertex labels) := by
  unfold FiniteNetworkPortPinsAccept
  infer_instance

/-- The concrete support-only source, before pin filtering. -/
def finiteNetworkOfficialBaseDomains
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (input : PlaneInput P) :
    FiniteNetworkReducedDomainsInput :=
  (closedShape input.val input.property.1.2.2.1
      input.property.1.2.2.2,
    (List.replicate d (),
      (closedRawLabelRows input.val).map
        (finiteNetworkPaletteDomainAt tables)))

/-- The official base domains are the output of the domains program. -/
@[simp] theorem finiteNetworkOfficialBaseDomains_eq_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (input : PlaneInput P) :
    finiteNetworkOfficialBaseDomains P tables input =
      (finiteNetworkOfficialPaletteDomainsProgram P).run
        (input, tables) := rfl

end SymPlGH.Bridge
