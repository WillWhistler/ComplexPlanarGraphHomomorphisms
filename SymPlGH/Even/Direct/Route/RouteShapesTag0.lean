module

public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Route.RouteTag0

/-!
# The shapes of the owners through the core of tag 0 at the route

Lemmas 14.8 and 14.23.

At a row whose cut has tag 0, a state good at a clock that writes the live map, whose owners have the shapes of the
route, has owners with the shapes of the route after the core of tag 0 (`routeCoreShapes_tag0`): on the written data of
the state the move at the vertex of degree two writes with old steps (`CoreProg.tag0Core_oldSteps`), so its owners are
old owners, renamed, and grouping junctions (`RouteOwnerShapes.of_oldSteps`).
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

/-- **The core of tag `0` keeps the shapes of the owners at the route** (Section 14): on a written state it is the
move at a vertex of degree two, whose steps are old steps (`tag0Core_oldSteps`): its owners are old owners, renamed,
and grouping junctions. -/
theorem routeCoreShapes_tag0 {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 0).run (s, step) = tag0Core (routeTable X (routeTyping X)) s step) :
    RouteCoreShapes X Λ c design 0 := by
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

end Route

end SymPlGH.Record.Direct
