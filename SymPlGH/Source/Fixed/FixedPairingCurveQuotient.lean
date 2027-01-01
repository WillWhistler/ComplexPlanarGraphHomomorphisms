module

public import SymPlGH.Source.Fixed.FixedPairingCurveComponents

/-!
# Finite quotient of physical flags by complete curves

The edge and local-mate moves generate an equivalence relation on
the finite flag table. Its quotient is the set of complete physical
curves, including boundary-to-boundary strands and repeated visits.
This is an index type for exact curve-colouring sums.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open scoped Classical

/-- The reachability relation of physical edge and local-mate moves
as an equivalence relation. -/
def curveComponentSetoid
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code) :
    Setoid (Fin code.flag_count) where
  r := CurveConnected pairing
  iseqv := ⟨
    fun flag => curveConnected_refl pairing flag,
    fun h => curveConnected_symm hwell pairing h,
    fun hfirst hlast => curveConnected_trans pairing hfirst hlast⟩

/-- One complete physical curve in a fixed-pairing shape. -/
abbrev FixedPairingCurveComponent
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code) :=
  Quotient (curveComponentSetoid hwell pairing)

/-- There are finitely many complete curve components. -/
noncomputable instance fixedPairingCurveComponentFintype
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code) :
    Fintype (FixedPairingCurveComponent hwell pairing) :=
  Fintype.ofFinite _

end SymPlGH.Source
