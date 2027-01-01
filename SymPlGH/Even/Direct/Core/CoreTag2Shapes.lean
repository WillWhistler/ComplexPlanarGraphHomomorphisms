module

public import SymPlGH.Even.Direct.Route.RouteTag1
public import SymPlGH.Even.Direct.BlackLeafAt
public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesB
public import SymPlGH.Even.Direct.Leaf.LeafTag2Core
public import SymPlGH.Even.Direct.Route.RouteShapesFinal

/-!
# The core of the move of tag 2 at the route keeps the shapes of the owners

Lemmas 14.9, 14.11, 14.23 and 14.34. From
a state good at a clock that writes the live map, at a row whose cut has tag 2, the drawing of the core of tag 2 is
reached from that of the state by old steps (`routeOldSteps_tag2Core`): the state writes the live map at the black
leaf petal of the row with its written data and its corner nodes, so the core is the move of the state
(`tag2Core_eq`), whose non-physical nodes are the old nodes of the state renamed and grouping junctions on old words
(`CoreProg.tag2Core_oldSteps`). Old steps keep the shapes of the owners, so the core of tag 2 keeps the shapes of the
owners at the route (`routeCoreShapes_tag2`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.CoreProg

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

/-- **At the route the core of the move of tag 2 writes old steps** (Lemmas 14.9, 14.11 and 14.23): from a state good
at a clock that writes the live map, at a row whose cut has tag 2, the drawing of the core of tag 2 is reached from
that of the state by old steps over the word program of the state. -/
theorem routeOldSteps_tag2Core (lt : ScaleLedgers G kG) {Λ c : ℕ}
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 2)
    {s : DirectState MacroState G kG} (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (den : StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x clock) s.1) :
    ∃ σ : ℕ → ℕ, (routeTable X (routeTyping X)).OldSteps s.1.1.1 s.1.1.1.length σ s.1.1
      (CoreProg.tag2Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)).1.1 := by
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have bl : M.BlackLeafAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_blackLeafAt _ x clock active cut tag
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl (routeTable X (routeTyping X)).hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes (routeTable X (routeTyping X)) M s.1.1 hostIn :=
    shape.cornerNodes (routeTable X (routeTyping X)) col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, -⟩ := shape.writtenFaces (routeTable X (routeTyping X)) col sh noPass
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  exact CoreProg.tag2Core_oldSteps lt s step hM W hcn bl

/-- **The core of tag 2 keeps the shapes of the owners at the route** (Lemmas 14.9, 14.11 and 14.23): on a written
state it is the move of the black leaf petal, whose steps are old steps (`routeOldSteps_tag2Core`): its owners are old
owners, renamed, and grouping junctions. -/
theorem routeCoreShapes_tag2 {Λ c : ℕ} (lt : ScaleLedgers G kG)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 2).run (s, step) = CoreProg.tag2Core (routeTable X (routeTyping X)) lt s step) :
    RouteCoreShapes X Λ c design 2 := by
  intro x clock active cut tag s good den hs
  rw [hcore]
  obtain ⟨σ, h⟩ := routeOldSteps_tag2Core X lt active cut tag good den
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  exact hs.of_oldSteps shape.wellFormed.recipes h

end Route

end SymPlGH.Record.Direct
