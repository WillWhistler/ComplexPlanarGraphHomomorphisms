module

public import SymPlGH.Even.Direct.Core.CoreTag3Shapes
public import SymPlGH.Even.Direct.Route.RouteTag3
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.FuseConnRoute

/-!
# The core of tag 3 keeps the shapes of the owners at the route

Theorem 14.10 and Lemmas 14.23, 14.34 and 14.37.

At a row whose cut has tag 3 the selected dart is a white bigon of the live map (`liveMapAt_whiteBigonAt`), and a state
good at the clock that writes the live map has written data and a face assignment of its stems, with no host passage
and its corner-labelled nodes on the live legs at the corners. The core of tag 3 is the move of tag 3 on that bigon,
which keeps the shapes of the owners (`CoreProg.tag3Core_shapes`) at the route: the transport continues the letters it
copies (`route_transport_continues`), no old label is of list `1` (`routeListOne_old`) or a decoder
(`routeDecoder_old`), the transport label is no decoder (`routeDecoder_transport`), the old letters are off the rails
(`routeRail_old`), and a letter and its dual are rails together (`routeRail_dual`). So the core of tag 3 keeps the
shapes of the owners at the route (`routeCoreShapes_tag3`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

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

/-- **The core of tag 3 keeps the shapes of the owners at the route** (Theorem 14.10 and Lemmas 14.23, 14.36 and 14.37):
when
the core of tag 3 of the design runs as `CoreProg.tag3Core` on tables and ledgers of the folded extraction of the route
whose fusion is route-typed and whose vacua are not of list `1` and are typed at their currents only, it keeps the
shapes of the owners at every good state that writes the live map at a row of tag 3. -/
theorem routeCoreShapes_tag3 (tab : FuseTables) (lt : ScaleLedgers G kG)
    (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (htab : tab.Correct (routeTable X (routeTyping X)) (routeExtraction X)) (hlt : lt.Correct (routeExtraction X) val)
    (FR : (routeExtraction X).FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [((routeExtraction X).vacLetter ω, true)]))
    {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 3).run (s, step) = tag3Core (routeTable X (routeTyping X)) tab lt s step) :
    RouteCoreShapes X Λ c design 3 := by
  intro x clock active cut tag s good den hs
  rw [hcore]
  set Tb := routeTable X (routeTyping X) with hTb
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  have : CharZero (routeLetters X).K.K := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have bg : M.WhiteBigonAt (stepDart step) := by
    rw [stepDart_of_cut cut]
    exact liveMapAt_whiteBigonAt _ x clock active cut tag
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl Tb.hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, rf, f₁, f₂, f₃, f₄⟩ := shape.writtenFaces Tb col sh noPass
  have F : StemFaces Tb M s.1.1 old stem fringe rf := ⟨f₁, f₂, f₃, f₄⟩
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have oldIn : ∀ v ∈ old, v ∈ s.1.1.2.2 := fun v hv => shape.nodes.symm.subset (List.mem_append_right _ hv)
  exact tag3Core_shapes tab lt (route_transport_continues X) (routeListOne_old X) (routeDecoder_old X)
    (routeDecoder_transport X) (routeRail_old X) (routeRail_dual X) (routeExtraction X) val htab hlt
    (design.seed.run x).1 M s step hM hostIn legs physical old shape hcn col sh bg (routeTyping_physicalOne X) FR
    good.typed vacOne vacTypes
    (fun v hv => good.anchored.vacPorts v (oldIn v hv)) (fun v hv => good.anchored.cupsOld v (oldIn v hv)) W F hs

end Route

end SymPlGH.Record.Direct
