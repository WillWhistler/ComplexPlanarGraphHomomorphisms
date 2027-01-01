module

public import SymPlGH.Even.Direct.DeadTag3
public import SymPlGH.Even.Direct.DeadTag4
public import SymPlGH.Even.Direct.Route.RouteShapesTag0
public import SymPlGH.Even.Direct.Core.CoreTag2Shapes
public import SymPlGH.Even.Direct.Route.RouteTag3Shapes
public import SymPlGH.Even.Direct.Route.RouteShapesTag4

/-!
# The dead ends and the ports of the owners through the cores of the tags at the route

Lemmas 14.8 and 14.9, Theorem 14.10 and Lemmas 14.11, 14.20, 14.23 and 14.34.

The shapes of the owners at the route with their dead ends fed and their ports (`routeDead`) pass through the core of
every tag (`RouteCoreDead`): the cores of tags 0, 1 and 2 write old steps (`routeCoreDead_tag0`, `routeCoreDead_tag1`,
`routeCoreDead_tag2`), the core of tag 3 is the move on a white bigon (`routeCoreDead_tag3`) and the core of tag 4 the
move of a white petal (`routeCoreDead_tag4`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CoreProg

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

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

/-- **The shapes of the owners at the route with their dead ends fed and their ports**
(Lemmas 14.20, 14.23 and 14.34): the shapes of the route, every owner feeding its dead ends, every
owner with a port or a junction, at the
table, the folded extraction, the flags, the table sources, the rails and the transport label of the route. -/
abbrev routeDead (p : MacroState) : Prop :=
  RouteDeadShapes (routeTable X (routeTyping X)) (routeExtraction X) (routeTableSide X).NT.listOne
    (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
    (routeTable X (routeTyping X)).transportLabel p

/-- **The core of tag `t` keeps the dead ends fed and the ports at the route** (Section 14): from a state
good at
a clock that writes the live map, at a row whose cut has tag `t`, the core of tag `t` of the design writes a state with
the shapes of the owners when the state has them. -/
def RouteCoreDead (Λ c : ℕ) (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits) (t : Fin 5) :
    Prop :=
  ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = t →
    ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
    StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock) s.1 →
    routeDead X s.1 → routeDead X ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1

/-- **The core of tag `1` keeps the dead ends fed and the ports at the route**
(Lemmas 14.9 and 14.23): on a written state
it is
the black bigon move, whose steps are old steps (`tag1Write_oldSteps`): its owners are old owners, renamed, and grouping
junctions. -/
theorem routeCoreDead_tag1 {Λ c : ℕ} (lt : ScaleLedgers G kG)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step) :
    RouteCoreDead X Λ c design 1 := by
  intro x clock active cut tag s good den hs
  rw [hcore]
  set Tb := routeTable X (routeTyping X) with hTb
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have col' : M'.Coloured := liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  have sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i :=
    liveMapAt_shored x (clock + 1)
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have bb : M.BlackBigonAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_blackBigonAt _ x clock active cut tag
  have cutStep : M.CutStep M' (dartCrosswalk M.count (M.bigonErased (stepDart step)))
      (fun o => M.bigonSplice (stepDart step) (M.rot o)) M.pair := by
    rw [hd]
    exact liveMapAt_succ_bigon _ x clock active cut (cut.bigon_kind (Or.inl tag))
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl Tb.hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, -⟩ := Shape.tag1State_next Tb _ M M' s.1 hostIn legs physical old shape col sh
    noPass (stepDart step) bb col' sh' cutStep
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have hb : ∀ y ∈ s.1.1.2.1.map Prod.fst, y < s.1.freshBase := fun _ hy => s.1.drawingName_lt_freshBase hy
  rw [CoreProg.tag1Core_eq lt s hM W hcn bb]
  obtain ⟨ρ, -, hsteps⟩ := Tb.tag1Write_oldSteps M s.1.1 hostIn legs physical old root stem fringe W (stepDart step)
    bb s.1.freshBase hb Tb.matesOn_old (W.tag1_hrx bb) (W.tag1_hry bb)
  exact hs.of_oldSteps shape.wellFormed.recipes hsteps

/-- **The core of tag `0` keeps the dead ends fed and the ports at the route** (Section 14): on a written state it
is the
move at a vertex of degree two, whose steps are old steps (`tag0Core_oldSteps`): its owners are old owners, renamed,
and grouping junctions. -/
theorem routeCoreDead_tag0 {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 0).run (s, step) = tag0Core (routeTable X (routeTyping X)) s step) :
    RouteCoreDead X Λ c design 0 := by
  intro x clock active cut tag s good den hs
  rw [hcore]
  set Tb := routeTable X (routeTyping X) with hTb
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have z : M.DegreeTwoAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_degreeTwoAt _ x clock active cut tag
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl Tb.hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, -⟩ := shape.writtenFaces Tb col sh noPass
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  obtain ⟨σ, steps⟩ := tag0Core_oldSteps s hM W hcn z
  exact hs.of_oldSteps shape.wellFormed.recipes steps

/-- **The core of tag 2 keeps the dead ends fed and the ports at the route** (Lemmas 14.9, 14.11 and 14.23): on a
written
state it is the move of the black leaf petal, whose steps are old steps (`routeOldSteps_tag2Core`): its owners are old
owners, renamed, and grouping junctions. -/
theorem routeCoreDead_tag2 {Λ c : ℕ} (lt : ScaleLedgers G kG)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 2).run (s, step) = CoreProg.tag2Core (routeTable X (routeTyping X)) lt s step) :
    RouteCoreDead X Λ c design 2 := by
  intro x clock active cut tag s good den hs
  rw [hcore]
  obtain ⟨σ, h⟩ := routeOldSteps_tag2Core X lt active cut tag good den
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  exact hs.of_oldSteps shape.wellFormed.recipes h

/-- **The core of tag 3 keeps the dead ends fed and the ports at the route** (Theorem 14.10 and
Lemmas 14.20, 14.22, 14.23 and 14.36):
when
the core of tag 3 of the design runs as `CoreProg.tag3Core` on tables and ledgers of the folded extraction of the route
whose fusion is route-typed and whose vacua are not of list `1` and are typed at their currents only, it keeps the
shapes of the owners at every good state that writes the live map at a row of tag 3. -/
theorem routeCoreDead_tag3 (tab : FuseTables) (lt : ScaleLedgers G kG)
    (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (htab : tab.Correct (routeTable X (routeTyping X)) (routeExtraction X)) (hlt : lt.Correct (routeExtraction X) val)
    (FR : (routeExtraction X).FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [((routeExtraction X).vacLetter ω, true)]))
    {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 3).run (s, step) = tag3Core (routeTable X (routeTyping X)) tab lt s step) :
    RouteCoreDead X Λ c design 3 := by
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
  exact tag3Core_deadShapes tab lt (route_transport_continues X) (routeListOne_old X) (routeDecoder_old X)
    (routeDecoder_transport X) (routeRail_old X) (routeRail_dual X) (routeExtraction X) val htab hlt
    (design.seed.run x).1 M s step hM hostIn legs physical old shape hcn col sh bg (routeTyping_physicalOne X) FR
    good.typed vacOne vacTypes
    (fun v hv => good.anchored.vacPorts v (oldIn v hv)) (fun v hv => good.anchored.cupsOld v (oldIn v hv)) W F hs

/-- **The core of tag 4 keeps the dead ends fed and the ports at the route** (Section 14): when the
core of tag 4 of the design runs as `tag4Core` with tables and ledgers of the folded
extraction of the route, whose fusion is route-typed and whose vacua are not of list `1` and typed at their currents
only. -/
theorem routeCoreDead_tag4 (tab : FuseTables) (lt : ScaleLedgers G kG)
    (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (htab : tab.Correct (routeTable X (routeTyping X)) (routeExtraction X)) (hlt : lt.Correct (routeExtraction X) val)
    (FR : (routeExtraction X).FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [((routeExtraction X).vacLetter ω, true)]))
    {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 4).run (s, step) = tag4Core (routeTable X (routeTyping X)) tab lt s step) :
    RouteCoreDead X Λ c design 4 := by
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
  exact CoreProg.tag4DeadShapes_of_eq (routeTable X (routeTyping X)) lt (routeTableSide X).NT.listOne
    (routeTableSide X).NT.decoder (routeCutTsrc X) (routeRail X) (routeExtraction X) val (design.seed.run x).1
    (liveMapAt (fun x => dartShore x) x clock) (liveMapAt (fun x => dartShore x) x (clock + 1)) s
    ((trace D x).get ⟨clock, active⟩) hostIn legs physical old shape col sh noPass mv col' cutStep
    (routeTyping_physicalOne X) FR good.typed vacOne vacTypes (fun v hv => good.anchored.vacPorts v (oldIn v hv))
    (fun v hv => good.anchored.cupsOld v (oldIn v hv)) (route_transport_continues X) (routeListOne_old X)
    (routeDecoder_old X) (routeDecoder_transport X) (routeRail_dualLetter X) (routeRail_old X)
    (fun hub {root stem fringe} W hs' => by
      obtain ⟨bl, -, -, -⟩ := mv.terminal col (mv.hub_two_iff.mp hub)
      exact (routeTable X (routeTyping X)).tag2State_deadShapes _ s.1 hostIn legs physical old root stem fringe W
        _ bl hs')
    _ _ (fun W => tag4Core_eq (lt := lt) (tab := tab) (routeExtraction X) val htab hlt s hM W hcn mv) hs

end Route

end SymPlGH.Record.Direct
