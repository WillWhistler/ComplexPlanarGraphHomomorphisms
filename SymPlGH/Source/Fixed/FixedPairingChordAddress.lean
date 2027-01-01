module

public import SymPlGH.Source.Fixed.FixedPairingCyclicPortCut

/-!
# Read and execute one local chord switch address

A switch uses a vertex, a cyclic cut and four positions in
that cut. The same physical pairing is reindexed back to the
original rows after the two local mates are replaced.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- A candidate local switch written in one cyclic cut of a vertex. -/
structure ChordSwitchAddress (code : ShapeCode) where
  site : Fin code.vertexCount
  cut : Fin (code.arity site)
  a : Fin (code.arity site)
  b : Fin (code.arity site)
  c : Fin (code.arity site)
  d : Fin (code.arity site)

namespace ChordSwitchAddress

variable {code : ShapeCode} (address : ChordSwitchAddress code) (pairing : FixedPortPairing code)

/-- Read the displayed row in the requested cut. -/
abbrev order := code.cyclicPortCut address.site address.cut

/-- The current mating read in the same cyclic cut. -/
abbrev reindexed := pairing.reindexVertexPorts address.order

abbrev mateInCut (i : Fin (code.arity address.site)) : Fin (code.arity address.site) :=
  (address.reindexed pairing).mate address.site i

/-- The two old mates and their strict cyclic order. -/
def Fits : Prop :=
  address.mateInCut pairing address.a = address.b ∧
  address.mateInCut pairing address.c = address.d ∧
  address.a < address.b ∧ address.b < address.c ∧ address.c < address.d

instance : Decidable (address.Fits pairing) := by
  unfold Fits
  infer_instance

/-- Perform the switch in the displayed cut. -/
def inCut (fit : address.Fits pairing) : FixedPortPairing (code.reindexVertexPorts address.order) :=
  (address.reindexed pairing).switchChords address.site fit.1 fit.2.1 fit.2.2.1 fit.2.2.2.1 fit.2.2.2.2

/-- Restore the original numbering after changing the two old chords. -/
def apply (fit : address.Fits pairing) : FixedPortPairing code :=
  code.reindexVertexPorts_symm address.order ▸
    (address.inCut pairing fit).reindexVertexPorts (fun v => (address.order v).symm)

variable (well : code.WellFormed)

/-- No third chord separates the chosen pair in the displayed cut. -/
def Unseparated : Prop :=
  ∀ i, PortOutsideChordSwitch address.a address.b address.c address.d i →
    ¬ PortChordSeparates address.a address.b address.c address.d i (address.mateInCut pairing i)

instance : Decidable (address.Unseparated pairing) := by
  unfold Unseparated PortOutsideChordSwitch
  infer_instance

/-- The first selected chord belongs to a closed curve. -/
def FirstClosed : Prop :=
  ∀ j : Fin code.boundaryCount,
    ¬ CurveConnected pairing (code.portFlag address.site (address.order address.site address.a)) (code.boundaryFlag j)

/-- The two selected chords belong to different curves. -/
def DistinctCurves : Prop :=
  ¬ CurveConnected pairing (code.portFlag address.site (address.order address.site address.a))
    (code.portFlag address.site (address.order address.site address.c))

end ChordSwitchAddress
end SymPlGH.Source
