module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairCornerMap
public import SymPlGH.Core.Finite.FiniteOrderedCupMap

/-!
# Wire-side edges of the official palette pair map

The source's ordered edge of type `12` carries a physical wire, a
face side, and the alternative LP row's label at that wire end. The
palette template carries the same side and alternative label, paired
with the supported labelling's common label on the wire. The two
literal label-readout equations are explicit in `WireLabelCompatibility`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core

namespace FiniteNetworkPalettePairWireMap

open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkPalettePairCornerMap

noncomputable abbrev Source_finiteNetworkPalettePairWireMap {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  (finiteNetworkFixedPaletteDomainsProgram P tables).run input

noncomputable abbrev Raw_finiteNetworkPalettePairWireMap {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :=
  finiteNetworkReducedDomainsRaw (Source_finiteNetworkPalettePairWireMap P tables input)

noncomputable abbrev LP_finiteNetworkPalettePairWireMap {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
    (V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairWireMap P tables input)) :=
  V.tupleTable.basicLP

/-- The fixed official source prints exactly the palette domain's
physical label alphabet, including the zero-domain case. -/
theorem raw_label_count {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) (input : PlaneInput P) :
    (Raw_finiteNetworkPalettePairWireMap P tables input).2.1.length = d := by
  simp [Raw_finiteNetworkPalettePairWireMap, Source_finiteNetworkPalettePairWireMap, finiteNetworkFixedPaletteDomainsProgram_run,
    finiteNetworkOfficialPaletteDomainsProgram_run,
    finiteNetworkReducedDomainsRaw]

variable {d : ℕ} {P : Presentation d}
variable {tables : FiniteNetworkPaletteDomains} {input : PlaneInput P}
variable {V : FiniteNetworkFlagRawValid (Raw_finiteNetworkPalettePairWireMap P tables input)}

/-- The two label identities needed on a used source leg. The first
is the common global supported label of its wire; the second is the
literal label read from the alternative source row. -/
structure WireLabelCompatibility
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (J : IndexData P tables input V) where
  baseWire : Fin (Raw_finiteNetworkPalettePairWireMap P tables input).1.pairingWireList.length → Fin d
  base_at_leg : ∀ leg : IncidentLeg V,
    labelAt P tables H (pairOfTuple J leg.1.2.2) false
        (palettePort J leg) = baseWire leg.1.1
  alternative_at_leg : ∀ leg : IncidentLeg V,
    labelAt P tables H (pairOfTuple J leg.1.2.2) true
        (palettePort J leg) =
      Fin.cast (raw_label_count P tables input)
        ((LP_finiteNetworkPalettePairWireMap V).endLabel leg.1.1 leg.1.2.1 leg.1.2.2)

end FiniteNetworkPalettePairWireMap

end SymPlGH.Bridge
