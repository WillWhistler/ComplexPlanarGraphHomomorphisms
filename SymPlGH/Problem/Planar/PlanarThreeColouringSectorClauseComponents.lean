module

public import SymPlGH.Problem.Planar.PlanarThreeColouringSectorClauseKernel
public import SymPlGH.Problem.Planar.PlanarThreeColouringFacePairDuplicatorColour

/-!
# Exact finite component network for a three-sector clause

This is the colour-state composition suggested by Barbanchon, Figure 15:
one physical 24-dart three-pair reference duplicator, three physical
20-dart one-way converter cores, and an internal triangle. The wheel's
three named ordered pairs are actual rim vertices in its certified
outer-face order. The converter and triangle constraints give an exact
factor-one one-in-three fibre.

This component network is **not a single plane map**. A physical
sector clause needs a planar embedding that glues each converter's
reference ports to its wheel pair, exposes one signal in each sector,
and realizes the two triangle guard edges without crossings. The compact
converter core here has no such embedding theorem. No graph-reduction
claim is made from the component count alone.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- Every field is a full colouring of an actual numbered finite
component, or the three actual triangle vertex colours. -/
structure SectorClauseComponents where
  wheelColour : Fin 24 → Fin 3
  triangleColour : Fin 3 → Fin 3
  converterColour : Fin 3 → Fin 20 → Fin 3

/-- Precise shared-port and edge constraints of the finite network.
The two guards select the triangle orientation. -/
structure SectorClauseComponents.Valid
    (black gray : Fin 3) (bits : Fin 3 → Bool)
    (state : SectorClauseComponents) : Prop where
  wheelProper : ProperThreeColouring facePairDuplicatorCode
    state.wheelColour
  wheelBlack : state.wheelColour 0 = black
  wheelGray : state.wheelColour 2 = gray
  triangle01 : state.triangleColour 0 ≠ state.triangleColour 1
  triangle12 : state.triangleColour 1 ≠ state.triangleColour 2
  triangle20 : state.triangleColour 2 ≠ state.triangleColour 0
  triangleNotGray : state.triangleColour 0 ≠ gray
  triangleNotBlack : state.triangleColour 2 ≠ black
  converterProper (port : Fin 3) :
    ProperThreeColouring oneWayConverterCoreCode
      (state.converterColour port)
  converterSignal (port : Fin 3) :
    state.converterColour port 0 =
      sectorClauseSignalColour black gray (bits port)
  converterTriangle (port : Fin 3) :
    state.converterColour port 4 = state.triangleColour port
  converterBlack (port : Fin 3) :
    state.converterColour port 8 =
      state.wheelColour (facePairDuplicatorFirstPort port)
  converterGray (port : Fin 3) :
    state.converterColour port 1 =
      state.wheelColour (facePairDuplicatorSecondPort port)

/-- The physical rim vertex in sector `port` carrying the first
reference colour. -/
def SectorClauseComponents.blackOutput
    (state : SectorClauseComponents) (port : Fin 3) : Fin 3 :=
  state.wheelColour (facePairDuplicatorFirstPort port)

/-- The physical rim vertex in sector `port` carrying the second
reference colour. -/
def SectorClauseComponents.grayOutput
    (state : SectorClauseComponents) (port : Fin 3) : Fin 3 :=
  state.wheelColour (facePairDuplicatorSecondPort port)

/-- In a valid sector clause state every black output port has colour `black` and every gray output
    port has colour `gray`. -/
theorem SectorClauseComponents.Valid.outputs
    {black gray : Fin 3} {bits : Fin 3 → Bool}
    {state : SectorClauseComponents}
    (h : state.Valid black gray bits) (port : Fin 3) :
    state.blackOutput port = black ∧
      state.grayOutput port = gray := by
  obtain ⟨hfirst, hsecond⟩ :=
    facePairDuplicator_ports state.wheelColour h.wheelProper port
  exact ⟨hfirst.trans h.wheelBlack, hsecond.trans h.wheelGray⟩

end SymPlGH.Problem
