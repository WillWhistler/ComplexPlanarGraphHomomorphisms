module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkMapCornerIncidence
public import SymPlGH.Diagram.CodeClosedPairingDartEquiv
public import SymPlGH.Source.CanonicalRotation

/-!
# Corner incidence of a closed ordered shape

For a closed well-formed numeric shape, the ordered port tables
determine the vertex rotation and the physical wire-end coordinates.
A finite BLP supplies its tuple domain and labels, with an explicit
equation identifying each BLP end occurrence with the ordered port of
the corresponding physical flag. This equation is the only extra
source-to-BLP vertex datum needed for the corner involution.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Diagram SymPlGH.Source

variable {n labels : ℕ}

/-- Identify a BLP end with the internal vertex containing its
physical flag. The BLP still carries its finite tuple occurrence map,
port-label tables and loop consistency as explicit source data. -/
structure FiniteNetworkClosedShapeData
    (code : ShapeCode)
    (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (D : FiniteNetworkBasicLP code.vertexCount
      code.pairingWireList.length n labels) : Prop where
  endOccurrence_port : ∀ wire endSide,
    D.endOccurrence wire endSide =
      (code.closedPortOfFlag hwell hclosed
        (code.pairingWireFlagOfDart (wire, endSide))).1

namespace FiniteNetworkClosedShapeData

variable {code : ShapeCode}
variable {hwell : code.WellFormed}
variable {hclosed : code.boundaryCount = 0}
variable {D : FiniteNetworkBasicLP code.vertexCount
  code.pairingWireList.length n labels}
variable (P : FiniteNetworkClosedShapeData code hwell hclosed D)
include P

theorem endOccurrence_dart
    (dart : Fin code.flag_count) :
    D.endOccurrence
        (code.pairingWireDartEquiv hwell dart).1
        (code.pairingWireDartEquiv hwell dart).2 =
      (code.closedPortOfFlag hwell hclosed dart).1 := by
  have h := P.endOccurrence_port
    (code.pairingWireDartEquiv hwell dart).1
    (code.pairingWireDartEquiv hwell dart).2
  have hinverse :
      code.pairingWireFlagOfDart
        (code.pairingWireDartEquiv hwell dart) = dart :=
    (code.pairingWireDartEquiv hwell).symm_apply_apply dart
  simpa only [hinverse] using h

/-- The checked closed-shape tables provide the full map-to-BLP
presentation, with no separately supplied rotation or corner mate. -/
noncomputable def mapPresentation :
    FiniteNetworkMapPresentation
      (canonicalMap code hwell) D where
  mapWellFormed :=
    EmbeddedShapeCode.toMapCode_wellFormed
      (canonicalEmbeddedShapeCode_wellFormed code hwell)
  wireDart := code.pairingWireDartEquiv hwell
  pairing_wireDart := by
    intro dart
    exact code.pairingWireDart_pairing hwell dart
  rotation_occurrence := by
    intro dart
    change Fin code.flag_count at dart
    let port := code.closedPortOfFlag hwell hclosed dart
    have hflag : code.portFlag port.1 port.2 = dart :=
      code.closedPortOfFlag_flag hwell hclosed dart
    have hrotation :
        (canonicalMap code hwell).rotation dart =
          code.portFlag port.1
            ((finRotate (code.arity port.1)).symm port.2) := by
      rw [← hflag]
      exact canonicalRotation_port code hwell port.1 port.2
    change
      D.endOccurrence
          (code.pairingWireDartEquiv hwell
            (canonicalRotation code hwell dart)).1
          (code.pairingWireDartEquiv hwell
            (canonicalRotation code hwell dart)).2 =
        D.endOccurrence
          (code.pairingWireDartEquiv hwell dart).1
          (code.pairingWireDartEquiv hwell dart).2
    rw [P.endOccurrence_dart, P.endOccurrence_dart]
    change canonicalRotation code hwell dart = _ at hrotation
    rw [hrotation]
    change (code.closedPortOfFlag hwell hclosed
      (code.portFlag port.1
        ((finRotate (code.arity port.1)).symm port.2))).1 =
      port.1
    have hlookup := code.closedPortOfFlag_portFlag hwell hclosed
      (⟨port.1,
        (finRotate (code.arity port.1)).symm port.2⟩ :
        code.OrderedPort)
    have hfirst := congrArg
      (fun p : code.OrderedPort => p.1) hlookup
    exact hfirst

/-- The concrete face-corner involution of an encoded closed pure
network. Its BLP tuple domain and labels are exactly those in `D`. -/
noncomputable def cornerIncidence :
    FiniteNetworkCornerIncidence D code.flag_count :=
  (mapPresentation (P := P)).cornerIncidence

end FiniteNetworkClosedShapeData

end SymPlGH.Bridge
