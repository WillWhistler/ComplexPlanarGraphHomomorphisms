module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTemplate
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPaletteDomainsValid
public import SymPlGH.Core.Finite.FiniteNetworkPairComplex

/-!
# Triangles of an official instance mapped to its palette pair template

For a fixed, exact support table, a supported edge labelling selects
one local tuple at each occurrence. A finite index certificate identifies
those tuples and every printed LP row with entries of the palette table.
This module maps each labelled flag triangle of the official instance
to the corresponding triangle of the fixed palette pair template and
checks its local-leg edge incidence.

The source certificate is explicit here so that the triangle map does
not silently assume a choice of a printed tuple index. Construction of
that certificate from an official supported word and the remaining two
edge maps are separate steps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core

namespace FiniteNetworkPalettePairTriangleMap

open FiniteNetworkPalettePairTemplate

noncomputable abbrev Source_finiteNetworkPalettePairTriangleMap {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

noncomputable abbrev Raw_finiteNetworkPalettePairTriangleMap {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source_finiteNetworkPalettePairTriangleMap P tables input)

noncomputable abbrev FiniteNetworkFiniteNetworkPalettePairTriangleMap.LP {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairTriangleMap P tables input)) :=
  V.tupleTable.basicLP
open FiniteNetworkFiniteNetworkPalettePairTriangleMap

/-- A supported global edge labelling and the physical indices of its
local tuples, together with an index for every printed alternative row.
Each coupon index retains its actual public shore and signature label. -/
structure IndexData {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P)
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairTriangleMap P tables input)) where
  assignment : Fin input.val.edgeCount → Fin d
  coupon : Fin (Source_finiteNetworkPalettePairTriangleMap P tables input).1.vertexCount → Coupon P
  couponLabel : ∀ vertex,
    (coupon vertex).sideLabel = closedVertexLabel input.val vertex
  couponArity : ∀ vertex,
    (Source_finiteNetworkPalettePairTriangleMap P tables input).1.arity vertex = (coupon vertex).arity
  base : ∀ vertex,
    Fin (finiteNetworkPaletteDomainAt tables
      (coupon vertex).sideLabel).length
  baseRow : ∀ vertex,
    (finiteNetworkPaletteDomainAt tables
      (coupon vertex).sideLabel).get (base vertex) =
        List.ofFn (fun port : Fin
          ((Source_finiteNetworkPalettePairTriangleMap P tables input).1.arity vertex) =>
            (closedFlagAssignment input.val assignment
              ((Source_finiteNetworkPalettePairTriangleMap P tables input).1.portFlag vertex port)).val)
  alternative : ∀ tuple : Fin (Raw_finiteNetworkPalettePairTriangleMap P tables input).2.2.length,
    Fin (finiteNetworkPaletteDomainAt tables
      (coupon (V.tupleTable.tupleOccurrence tuple)).sideLabel).length
  alternativeRow : ∀ tuple,
    (finiteNetworkPaletteDomainAt tables
      (coupon (V.tupleTable.tupleOccurrence tuple)).sideLabel).get
        (alternative tuple) =
      (finiteNetworkFlagRawTuple (Raw_finiteNetworkPalettePairTriangleMap P tables input) tuple).2

variable {d : ℕ} {P : Presentation d}
variable {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
variable {V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairTriangleMap P tables input)}

/-- The palette coupon and pair of table rows attached to one printed
LP tuple: the first is the supported labelling, the second the LP row. -/
noncomputable def pairOfTuple (J : IndexData P tables input V)
    (tuple : Fin (Raw_finiteNetworkPalettePairTriangleMap P tables input).2.2.length) :
    TuplePair P tables :=
  let vertex := V.tupleTable.tupleOccurrence tuple
  ⟨J.coupon vertex, (J.base vertex, J.alternative tuple)⟩

/-- An instance local-leg edge is used only when its tuple is at that
wire end. This subtype omits irrelevant formal edges of the basic LP. -/
noncomputable abbrev IncidentLeg (V : FiniteNetworkFlagRawValid
    (Raw_finiteNetworkPalettePairTriangleMap P tables input)) :=
  { edge : Fin (Raw_finiteNetworkPalettePairTriangleMap P tables input).1.pairingWireList.length ×
      Bool × Fin (Raw_finiteNetworkPalettePairTriangleMap P tables input).2.2.length //
    (LP V).occurrence edge.2.2 =
      (LP V).endOccurrence edge.1 edge.2.1 }

/-- The ordered physical port at one incident source leg, cast to the
true arity of that occurrence's palette coupon. -/
noncomputable def palettePort (J : IndexData P tables input V)
    (leg : IncidentLeg V) :
    Fin (J.coupon ((LP V).occurrence leg.1.2.2)).arity := by
  let port := closedShapeWireEndPort
    (Raw_finiteNetworkPalettePairTriangleMap P tables input).1 V.base.shapeWell V.base.closed
    leg.1.1 leg.1.2.1
  have hend : (LP V).endOccurrence leg.1.1 leg.1.2.1 =
      port.1 :=
    V.tupleTable.basicLP_endOccurrence_port _ _
  have hv : port.1 = (LP V).occurrence leg.1.2.2 :=
    hend.symm.trans leg.2.symm
  exact Fin.cast
    ((congrArg (Raw_finiteNetworkPalettePairTriangleMap P tables input).1.arity hv).trans
      (J.couponArity ((LP V).occurrence leg.1.2.2))) port.2

end FiniteNetworkPalettePairTriangleMap

end SymPlGH.Bridge
