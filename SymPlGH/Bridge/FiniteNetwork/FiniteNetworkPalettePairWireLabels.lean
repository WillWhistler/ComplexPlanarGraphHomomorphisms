module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairWireMap
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairOfficialShore
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSmithResource
public import SymPlGH.Core.Finite.FiniteNetworkPairComplexCup

/-!
# Physical wire labels in the palette pair map

The exact table row equations of `IndexData` supply the two local
wire-label identities used by the ordered incidence map. This module
checks those identities against the decoded raw source and the
globally consistent edge assignment.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core

namespace FiniteNetworkPalettePairWireLabels

open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkPalettePairWireMap

noncomputable abbrev Source_finiteNetworkPalettePairWireLabels {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

noncomputable abbrev Raw_finiteNetworkPalettePairWireLabels {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source_finiteNetworkPalettePairWireLabels P tables input)

noncomputable abbrev LP_finiteNetworkPalettePairWireLabels {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairWireLabels P tables input)) :=
  V.tupleTable.basicLP

/-- The certified palette leg label is the raw numeric table entry
at that port. -/
theorem labelAt_getD {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (pair : TuplePair P tables) (second : Bool)
    (port : Fin pair.1.arity) :
    (labelAt P tables H pair second port).val =
      ((pair.tuple second)[port.val]?).getD 0 := by
  rw [labelAt_val]
  have hport : port.val < (pair.tuple second).length := by
    rw [tuple_length_eq_arity P tables H pair second]
    exact port.isLt
  simp [List.get_eq_getElem, List.getElem?_eq_getElem hport]

variable {d : ℕ} {P : Presentation d}
variable {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
variable {V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairWireLabels P tables input)}

/-- The BLP's wire-end label is exactly the numeric entry of its
printed source row at the physical end port. -/
theorem sourceEndLabel_val (leg : IncidentLeg V) :
    let raw := Raw_finiteNetworkPalettePairWireLabels P tables input
    let port := closedShapeWireEndPort raw.1
      V.base.shapeWell V.base.closed leg.1.1 leg.1.2.1
    ((LP_finiteNetworkPalettePairWireLabels V).endLabel leg.1.1 leg.1.2.1 leg.1.2.2).val =
      ((finiteNetworkFlagRawTuple raw leg.1.2.2).2[port.2.val]?).getD 0 := by
  let raw := Raw_finiteNetworkPalettePairWireLabels P tables input
  let port := closedShapeWireEndPort raw.1
    V.base.shapeWell V.base.closed leg.1.1 leg.1.2.1
  have hend : (LP_finiteNetworkPalettePairWireLabels V).endOccurrence leg.1.1 leg.1.2.1 =
      port.1 := V.tupleTable.basicLP_endOccurrence_port _ _
  have hvertex : port.1 = V.base.occurrence leg.1.2.2 :=
    hend.symm.trans leg.2.symm
  have hlocal := V.base.portLabel_val_at_occurrence
    port.1 port.2 leg.1.2.2 hvertex
  have hEndLabel :
      (LP_finiteNetworkPalettePairWireLabels V).endLabel leg.1.1 leg.1.2.1 leg.1.2.2 =
        V.tupleTable.portLabel port.1 port.2 leg.1.2.2 := by
    cases hside : leg.1.2.1 <;>
      dsimp [port, closedShapeWireEndPort] <;>
      rw [hside] <;>
      simp [LP_finiteNetworkPalettePairWireLabels, FiniteNetworkBasicLP.endLabel,
        FiniteNetworkClosedShapeTupleTable.basicLP] <;> rfl
  rw [hEndLabel]
  exact hlocal

/-- The alternative palette-table label at a used leg agrees with
the decoded wire-end label of its printed LP row. -/
theorem alternative_at_leg
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (J : IndexData P tables input V)
    (leg : IncidentLeg V) :
    labelAt P tables H (pairOfTuple J leg.1.2.2) true
        (palettePort J leg) =
      Fin.cast (raw_label_count P tables input)
        ((LP_finiteNetworkPalettePairWireLabels V).endLabel leg.1.1 leg.1.2.1 leg.1.2.2) := by
  apply Fin.ext
  let pair := pairOfTuple J leg.1.2.2
  let port := closedShapeWireEndPort (Raw_finiteNetworkPalettePairWireLabels P tables input).1
    V.base.shapeWell V.base.closed leg.1.1 leg.1.2.1
  have hrow := J.alternativeRow leg.1.2.2
  change pair.tuple true =
    (finiteNetworkFlagRawTuple (Raw_finiteNetworkPalettePairWireLabels P tables input) leg.1.2.2).2
      at hrow
  have hport : (palettePort J leg).val = port.2.val := rfl
  calc
    (labelAt P tables H pair true (palettePort J leg)).val =
        ((pair.tuple true)[(palettePort J leg).val]?).getD 0 :=
      labelAt_getD P tables H pair true (palettePort J leg)
    _ = ((finiteNetworkFlagRawTuple (Raw_finiteNetworkPalettePairWireLabels P tables input)
        leg.1.2.2).2[port.2.val]?).getD 0 := by
      rw [hrow, hport]
    _ = ((LP_finiteNetworkPalettePairWireLabels V).endLabel leg.1.1 leg.1.2.1 leg.1.2.2).val :=
      (sourceEndLabel_val leg).symm
    _ = (Fin.cast (raw_label_count P tables input)
        ((LP_finiteNetworkPalettePairWireLabels V).endLabel leg.1.1 leg.1.2.1 leg.1.2.2)).val := rfl

/-- A global edge assignment is constant across the two flags paired
by the official closed shape. -/
theorem closedFlagAssignment_pairing
    (assignment : Fin input.val.edgeCount → Fin d)
    (flag : Fin (Raw_finiteNetworkPalettePairWireLabels P tables input).1.flag_count) :
    closedFlagAssignment input.val assignment
        ((Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairing flag) =
      closedFlagAssignment input.val assignment flag := by
  let code := input.val
  let shape := Raw_finiteNetworkPalettePairWireLabels P tables input |>.1
  obtain ⟨dart, hflag⟩ := (dartEquiv code).surjective flag
  subst flag
  have hpair := closedShape_pairing_dart code
    input.property.1.2.2.1 input.property.1.2.2.2 dart
  change shape.pairing (dartEquiv code dart) =
    dartEquiv code (flipDart dart) at hpair
  rw [hpair]
  exact closedFlagAssignment_compatible code assignment dart

/-- The supported labelling's common value on a canonical wire is
read at its lower-numbered flag. -/
noncomputable def baseWire (J : IndexData P tables input V)
    (wire : Fin (Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairingWireList.length) : Fin d :=
  closedFlagAssignment input.val J.assignment
    ((Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairingWireFlagOfDart (wire, false))

/-- The flag assignment at a wire flag is the wire label. -/
theorem closedFlagAssignment_wire
    (J : IndexData P tables input V)
    (wire : Fin (Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairingWireList.length)
    (endSide : Bool) :
    closedFlagAssignment input.val J.assignment
      ((Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairingWireFlagOfDart (wire, endSide)) =
        baseWire J wire := by
  cases endSide with
  | false => rfl
  | true =>
      change closedFlagAssignment input.val J.assignment
        ((Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairing
          ((Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairingWireFlag wire)) =
        closedFlagAssignment input.val J.assignment
          ((Raw_finiteNetworkPalettePairWireLabels P tables input).1.pairingWireFlag wire)
      exact closedFlagAssignment_pairing J.assignment _

/-- The first entry of the palette pair carries the global supported
edge labelling's common wire value at every used leg. -/
theorem base_at_leg
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (J : IndexData P tables input V)
    (leg : IncidentLeg V) :
    labelAt P tables H (pairOfTuple J leg.1.2.2) false
        (palettePort J leg) = baseWire J leg.1.1 := by
  apply Fin.ext
  let code := (Raw_finiteNetworkPalettePairWireLabels P tables input).1
  let vertex := (LP_finiteNetworkPalettePairWireLabels V).occurrence leg.1.2.2
  let port := closedShapeWireEndPort code V.base.shapeWell
    V.base.closed leg.1.1 leg.1.2.1
  have hend : (LP_finiteNetworkPalettePairWireLabels V).endOccurrence leg.1.1 leg.1.2.1 =
      port.1 := V.tupleTable.basicLP_endOccurrence_port _ _
  have hvertex : port.1 = vertex := hend.symm.trans leg.2.symm
  have htuple := J.baseRow vertex
  change (pairOfTuple J leg.1.2.2).tuple false =
      List.ofFn (fun position : Fin (code.arity vertex) =>
        (closedFlagAssignment input.val J.assignment
          (code.portFlag vertex position)).val) at htuple
  have hportval : (palettePort J leg).val = port.2.val := rfl
  have hposition : (palettePort J leg).val < code.arity vertex := by
    rw [hportval, ← hvertex]
    exact port.2.isLt
  let sourcePort : code.OrderedPort :=
    ⟨vertex, ⟨(palettePort J leg).val, hposition⟩⟩
  have hsourcePort : sourcePort = port := by
    apply Sigma.ext hvertex.symm
    apply (Fin.heq_ext_iff (congrArg code.arity hvertex.symm)).2
    exact hportval
  have hflag : code.portFlag sourcePort.1 sourcePort.2 =
      code.pairingWireFlagOfDart (leg.1.1, leg.1.2.1) := by
    rw [hsourcePort]
    exact code.closedPortOfFlag_flag V.base.shapeWell V.base.closed _
  calc
    (labelAt P tables H (pairOfTuple J leg.1.2.2) false
      (palettePort J leg)).val =
        (((pairOfTuple J leg.1.2.2).tuple false)[
          (palettePort J leg).val]?).getD 0 :=
      labelAt_getD P tables H _ false _
    _ = ((List.ofFn (fun position : Fin (code.arity vertex) =>
        (closedFlagAssignment input.val J.assignment
          (code.portFlag vertex position)).val))[
          (palettePort J leg).val]?).getD 0 := by rw [htuple]
    _ = (closedFlagAssignment input.val J.assignment
        (code.portFlag sourcePort.1 sourcePort.2)).val := by
      simp [sourcePort, hposition]
    _ = (closedFlagAssignment input.val J.assignment
        (code.pairingWireFlagOfDart
          (leg.1.1, leg.1.2.1))).val := by rw [hflag]
    _ = (baseWire J leg.1.1).val := by
      rw [closedFlagAssignment_wire J leg.1.1 leg.1.2.1]

end FiniteNetworkPalettePairWireLabels

end SymPlGH.Bridge
