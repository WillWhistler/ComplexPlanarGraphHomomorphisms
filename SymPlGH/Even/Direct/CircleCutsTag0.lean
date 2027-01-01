module

public import SymPlGH.Even.Direct.Route.RouteCircleCuts
public import SymPlGH.Even.Direct.Route.RouteTag0

/-!
# The circle cuts of the move of tag 0 at the route

Lemma 14.8 (the degree-two move) and Lemma 14.23.

The move of tag 0 writes with old steps over the word program of the state (`CoreProg.tag0Core_oldSteps`), and the
state after its core writes the live map after the cut with its detached trees (`routeGood_tag0Core`). So the core of
tag 0 adds no circle cut (`routeCircleHalf_tag0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner
open scoped NumberField BigOperators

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

open scoped Classical in
/-- **The core of the move of tag 0 adds no circle cut at the route** (Section 14): it writes with old steps,
and the state after it writes the live map after the cut with its detached trees. -/
theorem routeCircleHalf_tag0 {Λ c : ℕ} (hc : 25000 ≤ c)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 0).run (s, step) = tag0Core (routeTable X (routeTyping X)) s step)
    (hΛ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ)
    (B : Input D → ℕ) : RouteCircleHalf X Λ c design B 0 := by
  refine routeCircleHalf_of_oldSteps X 0 (fun x clock active cut tag s good den => ?_) B
  rw [hcore]
  have after := (routeGood_tag0Core X hc active cut tag good den hΛ).2.1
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
  exact ⟨⟨_, _, σ, steps⟩, after⟩

end SymPlGH.Record.Direct
