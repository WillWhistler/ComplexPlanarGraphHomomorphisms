module

public import SymPlGH.Even.Direct.CircleCutsWriters
public import SymPlGH.Even.Direct.CircleCutsReplay
public import SymPlGH.Even.Direct.Route.RouteTag1
public import SymPlGH.Even.Direct.Route.RouteCutRail

/-!
# The circle cuts of the replay at the route

See Lemmas 14.8, 14.9, 14.22, 14.23 and 14.34 and Theorem 14.10.

At the route the circle cuts are read with the node tables and the table sources of the route, and are taken at old
letters only (`routeCutListOne`, `routeCutTsrc`, `routeCutRail`). The core of the move of tag `t` adds at most `B x`
circle cuts when, from a state good at a clock that writes the live map, at a row whose cut has tag `t`, the state after
the core has at most `B x` more (`RouteCircleHalf`). The black bigon move adds none (`routeCircleHalf_tag1`), and
neither does a core with old steps (`routeCircleHalf_of_oldSteps`). The retirement adds none, the strands being no old
letters (`circleCount_retireAll`). So when the cores of the five tags are circle halves for a polynomial `B` and the
seed has polynomially many circle cuts, the circle cuts of the replay are polynomially many
(`routeCircleCutsPolynomial`).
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

/-- The node tables of the route, read for the circle cuts: the labels of list `1`. -/
abbrev routeCutListOne : ℕ → Bool := (routeTableSide X).NT.listOne

/-- The table sources of the route, read for the circle cuts. -/
abbrev routeCutTsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The core of the move of tag `t` adds at most `B x` circle cuts at the route** (Section 14): from a
state good at a clock that writes the live map, at a row whose cut has tag `t`, the state after the core of tag `t`
of the design has at most `B x` more circle cuts. -/
def RouteCircleHalf (Λ c : ℕ) (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits)
    (B : Input D → ℕ) (t : Fin 5) : Prop :=
  ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = t →
    ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
    StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock) s.1 →
    circleCount (routeCutListOne X) (routeCutTsrc X) (routeCutRail X)
        ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)) ≤
      circleCount (routeCutListOne X) (routeCutTsrc X) (routeCutRail X) s + B x

/-- **The black bigon move adds no circle cut** (Section 14): its nodes that are not physical are the old
nodes and grouping junctions on the extended program. -/
theorem routeCircleHalf_tag1 (lt : ScaleLedgers G kG) {Λ c : ℕ}
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step)
    (B : Input D → ℕ) : RouteCircleHalf X Λ c design B 1 := by
  intro x clock active cut tag s good den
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
  obtain ⟨root, stem, fringe, W, shape'⟩ := Shape.tag1State_next Tb _ M M' s.1 hostIn legs physical old shape col sh
    noPass (stepDart step) bb col' sh' cutStep
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have hb : ∀ y ∈ s.1.1.2.1.map Prod.fst, y < s.1.freshBase := fun _ hy => s.1.drawingName_lt_freshBase hy
  rw [CoreProg.tag1Core_eq lt s hM W hcn bb]
  have oldNP : ∀ v ∈ old, Tb.physNode v = false := fun v hv => Tb.physNode_of_recordNode (shape.oldNodes v hv)
  have e₁ : (Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1).1 =
      Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1 := rfl
  rw [circleCount_pair _ _ _ (Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1) _
      shape'.wellFormed.recipes, circleCount_eq_nodeCutSum _ _ _ shape.wellFormed.recipes, e₁]
  exact (Tb.nodeCutSum_tag1Write _ _ _ W bb hb oldNP shape.oldPorts shape.wellFormed.recipes).le.trans
    (Nat.le_add_right _ _)

/-- **A core with old steps adds no circle cut** (Section 14): when, from a state good at a clock that writes the live
map, at a row whose cut has tag `t`, the core of tag `t` writes its nodes that are not physical as the old ones renamed
and grouping junctions on the extended program, and writes a state with its detached trees. -/
theorem routeCircleHalf_of_oldSteps {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (t : Fin 5) (hold : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
      cut.physicalTag = t → ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
      StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock)
        s.1 →
      (∃ (ws₀ : WordProgram) (e₀ : ℕ) (σ : ℕ → ℕ), (routeTable X (routeTyping X)).OldSteps ws₀ e₀ σ s.1.1
        ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1.1) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1)
    (B : Input D → ℕ) : RouteCircleHalf X Λ c design B t := by
  intro x clock active cut tag s good den
  obtain ⟨⟨ws₀, e₀, σ, h⟩, det⟩ := hold x clock active cut tag s good den
  obtain ⟨_, _, _, _, shape, -⟩ := den
  obtain ⟨_, _, _, _, _, shape'⟩ := det
  rw [circleCount_eq_nodeCutSum _ _ _ (s := (design.core t).run (s, (trace D x).get ⟨clock, active⟩))
      shape'.wellFormed.recipes, circleCount_eq_nodeCutSum _ _ _ shape.wellFormed.recipes,
    (routeTable X (routeTyping X)).nodeCutSum_oldSteps _ _ _ h shape.wellFormed.recipes]
  exact Nat.le_add_right _ _

omit [Fintype (CommGroup.torsion G)] in
/-- **The retirement adds no circle cut at the route** (Lemmas 14.22 and 14.37): the strands of the route are no old
letters. -/
theorem circleCount_retireAll [DecidableEq (routeLetters X).K.K]
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (ιC : (routeLetters X).K.K →+* ℂ)
    (hιC : ∀ a, ιC (star a) = star (ιC a)) (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    {entrance : MacroState} {M M' : LiveMap} (col : M.Coloured) {u : DirectState MacroState G kG}
    (h : StateWithDetached (routeTable X (routeTyping X)) entrance M u.1)
    (h' : StateDenotes (routeTable X (routeTyping X)) entrance M'
      ((routeTable X (routeTyping X)).retireAll Xf I u.1)) :
    circleCount (routeCutListOne X) (routeCutTsrc X) (routeCutRail X)
        (((routeTable X (routeTyping X)).retireAll Xf I u.1, u.2) : DirectState MacroState G kG) =
      circleCount (routeCutListOne X) (routeCutTsrc X) (routeCutRail X) u := by
  obtain ⟨_, _, _, _, shape', -⟩ := h'
  have hu := h
  obtain ⟨_, _, _, _, _, shape⟩ := hu
  rw [circleCount_pair _ _ _ _ _ shape'.wellFormed.recipes, circleCount_eq_nodeCutSum _ _ _ shape.wellFormed.recipes]
  exact (routeTable X (routeTyping X)).nodeCutSum_retireAll _ _ _ ιC hιC I cand cubes apart col
    (fun b => routeCutRail_strand X (routeTyping X) b) h

end SymPlGH.Record.Direct
