module

public import SymPlGH.Even.Direct.White.WhitePetalStateOwners
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Route.RouteTag4
public import SymPlGH.Even.Direct.Leaf.LeafTag2Shapes
public import SymPlGH.Even.Direct.FuseConnRoute

/-!
# The shapes of the owners through the core of tag 4 at the route

Lemmas 14.11, 14.23 and 14.34.

At a row whose cut has tag 4, a state good at a clock that writes the live map, whose owners have the shapes of the
route, has owners with the shapes of the route after the core of tag 4 (`routeCoreShapes_tag4`): at a hub of degree at
least four by the move of the white petal (`CoreProg.tag4OwnerShapes_of_eq`), at a hub of degree two by the move of the
black leaf petal at the corner of the leaf (`ReplayTable.tag2State_routeOwnerShapes`). The route facts are that the
transport continues (`route_transport_continues`), that no old label is of list `1` (`routeListOne_old`) nor a decoder
(`routeDecoder_old`), that the transport label is no decoder (`routeDecoder_transport`), that the rails are closed
under the dual (`routeRail_dualLetter`) and that the old letters are off the rails (`routeRail_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The core of tag 4 keeps the shapes of the owners at the route** (Section 14): when the core of
tag 4 of the design runs as `tag4Core` with tables and ledgers of the folded
extraction of the route, whose fusion is route-typed and whose vacua are not of list `1` and typed at their currents
only. -/
theorem routeCoreShapes_tag4 (tab : FuseTables) (lt : ScaleLedgers G kG)
    (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (htab : tab.Correct (routeTable X (routeTyping X)) (routeExtraction X)) (hlt : lt.Correct (routeExtraction X) val)
    (FR : (routeExtraction X).FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [((routeExtraction X).vacLetter ω, true)]))
    {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 4).run (s, step) = tag4Core (routeTable X (routeTyping X)) tab lt s step) :
    RouteCoreShapes X Λ c design 4 := by
  intro x clock active cut tag s good den hs
  rw [hcore]
  have : CharZero (routeLetters X).K.K := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : (liveMapAt (fun x => dartShore x) x clock).Coloured := liveMapAt_coloured _ x clock active cut
  have sh := liveMapAt_shored x clock
  have col' : (liveMapAt (fun x => dartShore x) x (clock + 1)).Coloured :=
    liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  have hd : stepDart ((trace D x).get ⟨clock, active⟩) = cut.dart.val := stepDart_of_cut cut
  have mv : (liveMapAt (fun x => dartShore x) x clock).WhitePetalAt (stepDart ((trace D x).get ⟨clock, active⟩)) := by
    rw [hd]
    exact liveMapAt_whitePetalAt _ x clock active cut tag
  have cutStep := (hd ▸ liveMapAt_succ_vertex _ x clock active cut (cut.kind_ne_one_of_tag4 tag) :
    (liveMapAt (fun x => dartShore x) x clock).CutStep (liveMapAt (fun x => dartShore x) x (clock + 1))
      (dartCrosswalk (liveMapAt (fun x => dartShore x) x clock).count
        ((liveMapAt (fun x => dartShore x) x clock).vertexErased (stepDart ((trace D x).get ⟨clock, active⟩))))
      (fun o => (liveMapAt (fun x => dartShore x) x clock).vertexSplice (stepDart ((trace D x).get ⟨clock, active⟩))
        ((liveMapAt (fun x => dartShore x) x clock).rot o)) (liveMapAt (fun x => dartShore x) x clock).pair)
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl (routeTable X (routeTyping X)).hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn := shape.cornerNodes (routeTable X (routeTyping X)) col sh noPass good.whiteLegs
  have hM := liveMapAt_eq_step (fun x => dartShore x) x clock active
  have oldIn : ∀ v ∈ old, v ∈ s.1.1.2.2 := fun v hv => shape.nodes.symm.subset (List.mem_append_right _ hv)
  exact CoreProg.tag4OwnerShapes_of_eq (routeTable X (routeTyping X)) lt (routeTableSide X).NT.listOne
    (routeTableSide X).NT.decoder (routeCutTsrc X) (routeRail X) (routeExtraction X) val (design.seed.run x).1
    (liveMapAt (fun x => dartShore x) x clock) (liveMapAt (fun x => dartShore x) x (clock + 1)) s
    ((trace D x).get ⟨clock, active⟩) hostIn legs physical old shape col sh noPass mv col' cutStep
    (routeTyping_physicalOne X) FR good.typed vacOne vacTypes (fun v hv => good.anchored.vacPorts v (oldIn v hv))
    (fun v hv => good.anchored.cupsOld v (oldIn v hv)) (route_transport_continues X) (routeListOne_old X)
    (routeDecoder_old X) (routeDecoder_transport X) (routeRail_dualLetter X) (routeRail_old X)
    (fun hub {root stem fringe} W hs' => by
      obtain ⟨bl, -, -, -⟩ := mv.terminal col (mv.hub_two_iff.mp hub)
      exact (routeTable X (routeTyping X)).tag2State_routeOwnerShapes _ s.1 hostIn legs physical old root stem fringe W
        _ bl hs')
    _ _ (fun W => tag4Core_eq (lt := lt) (tab := tab) (routeExtraction X) val htab hlt s hM W hcn mv) hs

end Route

end SymPlGH.Record.Direct
