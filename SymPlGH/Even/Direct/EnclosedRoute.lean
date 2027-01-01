module

public import SymPlGH.Even.Direct.EnclosedIsland
public import SymPlGH.Even.Direct.Route.RouteCircleCuts
public import SymPlGH.Even.Direct.Route.RouteTag0
public import SymPlGH.Even.Direct.Leaf.LeafTag2Core
public import SymPlGH.Even.Direct.Route.RoutePrefixMoves

/-!
# The enclosed strands of the replay at the route

See Lemmas 14.8, 14.9, 14.22, 14.23 and 14.34 and Theorem 14.10.

The enclosed strands of a state of the replay are those of the owners of the state respelled (`enclosedCountOf`), the
sum of the numbers of its owners (`enclosedCountOf_eq`). At the route the core of the move of tag `t` adds at most
`B x` enclosed strands when, from a state good at a clock that writes the live map, the state after the core has at
most `B x` more (`RouteEnclosedHalf`). A core with old steps adds none (`routeEnclosedHalf_of_oldSteps`): so do the
cores of tags 0, 1 and 2 (`routeEnclosedHalf_tag0`, `routeEnclosedHalf_tag1`, `routeEnclosedHalf_tag2`). The leaves of
the island cores of the route continue the input words of their decoders (`routeCutListOne_leaf`,
`routeCutTsrc_leaf`), so the retirement adds at most six enclosed strands per constructor of the owners of the state it
writes (`enclosedCountOf_retireAll_le`), at most six times the bound on the encoded length of the good states. So when
the cores of the five tags add at most `B x` each, `B` and the enclosed strands of the seed being polynomial, the
enclosed strands of the replay are polynomially many (`routeEnclosedPolynomial`).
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

section Count

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The enclosed strands of a state of the replay**: those of the owners of the state respelled. -/
def enclosedCountOf (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (s : DirectState MacroState G k) : ℕ :=
  (enclosedStrands listOne tsrc (respellState s.1)).length

/-- **The enclosed strands of the replay are polynomially many** (Lemmas 14.23 and 14.34): the enclosed strands
of the owners of the respelled final state of the replay of an input are at most a fixed monomial in the size of the
input. -/
def EnclosedPolynomial (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) : Prop :=
  PolynomiallyBoundedBy (fun x => (enclosedStrands listOne tsrc (respellState (design.replay.run x).1)).length)
    (InputBits D).size

omit [Fintype (CommGroup.torsion G)] in
/-- **The enclosed strands of a state are those of its owners, owner by owner**, the owner recipes reading words of
its program. -/
theorem enclosedCountOf_eq (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {s : DirectState MacroState G k}
    (hwf : ∀ v ∈ s.1.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within s.1.1.1.length) :
    enclosedCountOf listOne tsrc s = nodeEnclosedSum listOne tsrc s.1.1.1 s.1.1.2.2 :=
  length_enclosedStrands_respellState listOne tsrc hwf

end Count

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

local notation "Tb" => routeTable X (routeTyping X)

/-! ## The leaves of the island cores of the route -/

/-- **The leaf of an island core of the route is of list `1`** (Lemma 14.37). -/
theorem routeCutListOne_leaf (b : Bool) (Z : Word) :
    routeCutListOne X ((routeTable X (routeTyping X)).islandLabel
      (.dl ((routeTable X (routeTyping X)).L.strand b) Z)) = true :=
  (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) _ _ (k := .dl b) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))

/-- **The leaf of an island core of the route continues the input word of its decoder** (Lemma 14.37): its output
`i` continues its input `i + 1`. -/
theorem routeCutTsrc_leaf (b : Bool) (Z : Word) (n m i : ℕ) :
    routeCutTsrc X ((routeTable X (routeTyping X)).islandLabel (.dl ((routeTable X (routeTyping X)).L.strand b) Z))
      n m i = some (i + 1) := by
  have hc : routeCoreOf (Tb) (Tb).islandLabel ((Tb).islandLabel (.dl ((Tb).L.strand b) Z)) = some (.dl b) :=
    routeCoreOf_coreLabel (k := .dl b) (routeCoreNodup X (routeTyping X))
      (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  have hne := (Tb).islandLabel_ne_transportLabel (.dl ((Tb).L.strand b) Z)
  simp only [routeCutTsrc, letterSrcAt, tableSrcAt, hne, hc, ↓reduceIte]

/-! ## The cores and the retirement -/

/-- **The core of the move of tag `t` adds at most `B x` enclosed strands at the route** (Section 14):
from a state good at a clock that writes the live map, at a row whose cut has tag `t`, the state after the core of tag
`t` of the design has at most `B x` more enclosed strands. -/
def RouteEnclosedHalf (Λ c : ℕ) (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits)
    (B : Input D → ℕ) (t : Fin 5) : Prop :=
  ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = t →
    ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
    StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock) s.1 →
    enclosedCountOf (routeCutListOne X) (routeCutTsrc X)
        ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)) ≤
      enclosedCountOf (routeCutListOne X) (routeCutTsrc X) s + B x

/-- **A bound on the enclosed strands a core adds holds for every larger bound.** -/
theorem RouteEnclosedHalf.mono {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    {B B' : Input D → ℕ} {t : Fin 5} (h : RouteEnclosedHalf X Λ c design B t) (hle : ∀ x, B x ≤ B' x) :
    RouteEnclosedHalf X Λ c design B' t :=
  fun x clock active cut tag s good den => (h x clock active cut tag s good den).trans (Nat.add_le_add_left (hle x) _)

/-- **A core with old steps adds no enclosed strand** (Section 14): when, from a state good at a clock that writes the
live map, at a row whose cut has tag `t`, the core of tag `t` writes its nodes that are not physical as the old ones
renamed and grouping junctions on the extended program, and writes a state with its detached trees. -/
theorem routeEnclosedHalf_of_oldSteps {Λ c : ℕ}
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (t : Fin 5) (hold : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
      cut.physicalTag = t → ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
      StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock)
        s.1 →
      (∃ (ws₀ : WordProgram) (e₀ : ℕ) (σ : ℕ → ℕ), (routeTable X (routeTyping X)).OldSteps ws₀ e₀ σ s.1.1
        ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1.1) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1)
    (B : Input D → ℕ) : RouteEnclosedHalf X Λ c design B t := by
  intro x clock active cut tag s good den
  obtain ⟨⟨ws₀, e₀, σ, h⟩, det⟩ := hold x clock active cut tag s good den
  obtain ⟨_, _, _, _, shape, -⟩ := den
  obtain ⟨_, _, _, _, _, shape'⟩ := det
  rw [enclosedCountOf_eq _ _ (s := (design.core t).run (s, (trace D x).get ⟨clock, active⟩))
      shape'.wellFormed.recipes, enclosedCountOf_eq _ _ shape.wellFormed.recipes,
    (routeTable X (routeTyping X)).nodeEnclosedSum_oldSteps _ _ h shape.wellFormed.recipes]
  exact Nat.le_add_right _ _

/-- **The core of the move of tag 0 adds no enclosed strand at the route** (Section 14): it writes with old
steps, and the state after it writes the live map after the cut with its detached trees. -/
theorem routeEnclosedHalf_tag0 {Λ c : ℕ} (hc : 25000 ≤ c)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 0).run (s, step) = tag0Core (routeTable X (routeTyping X)) s step)
    (hΛ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ)
    (B : Input D → ℕ) : RouteEnclosedHalf X Λ c design B 0 := by
  refine routeEnclosedHalf_of_oldSteps X 0 (fun x clock active cut tag s good den => ?_) B
  rw [hcore]
  have after := (routeGood_tag0Core X hc active cut tag good den hΛ).2.1
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have z : M.DegreeTwoAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_degreeTwoAt _ x clock active cut tag
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl (Tb).hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, -⟩ := shape.writtenFaces Tb col sh noPass
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  obtain ⟨σ, steps⟩ := tag0Core_oldSteps s hM W hcn z
  exact ⟨⟨_, _, σ, steps⟩, after⟩

/-- **The black bigon move adds no enclosed strand** (Section 14): its nodes that are not physical are the
old nodes and grouping junctions on the extended program. -/
theorem routeEnclosedHalf_tag1 (lt : ScaleLedgers G kG) {Λ c : ℕ}
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step)
    (B : Input D → ℕ) : RouteEnclosedHalf X Λ c design B 1 := by
  intro x clock active cut tag s good den
  rw [hcore]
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
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl (Tb).hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, shape'⟩ := Shape.tag1State_next Tb _ M M' s.1 hostIn legs physical old shape col sh
    noPass (stepDart step) bb col' sh' cutStep
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have hb : ∀ y ∈ s.1.1.2.1.map Prod.fst, y < s.1.freshBase := fun _ hy => s.1.drawingName_lt_freshBase hy
  rw [CoreProg.tag1Core_eq lt s hM W hcn bb]
  have oldNP : ∀ v ∈ old, (Tb).physNode v = false := fun v hv => (Tb).physNode_of_recordNode (shape.oldNodes v hv)
  have e₁ : ((Tb).tag1State M hostIn legs root stem fringe (stepDart step) s.1).1 =
      (Tb).tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1 := rfl
  rw [enclosedCountOf_eq _ _ (s := (((Tb).tag1State M hostIn legs root stem fringe (stepDart step) s.1), _))
      shape'.wellFormed.recipes, enclosedCountOf_eq _ _ shape.wellFormed.recipes]
  show nodeEnclosedSum (routeCutListOne X) (routeCutTsrc X) ((Tb).tag1State M hostIn legs root stem fringe
      (stepDart step) s.1).1.1 ((Tb).tag1State M hostIn legs root stem fringe (stepDart step) s.1).1.2.2 ≤ _
  rw [e₁]
  exact ((Tb).nodeEnclosedSum_tag1Write _ _ W bb hb oldNP shape.oldPorts shape.wellFormed.recipes).le.trans
    (Nat.le_add_right _ _)

/-- **The black leaf petal adds no enclosed strand** (Section 14): when the core of tag 2 of the design runs
as `CoreProg.tag2Core`, it writes junctions on old words only, and the state after it is a shape with detached trees
by the core half of tag 2. -/
theorem routeEnclosedHalf_tag2 (lt : ScaleLedgers G kG) (val : ScalarLedger G kG →* (routeLetters X).K.K) {Λ c : ℕ}
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 2).run (s, step) = CoreProg.tag2Core (routeTable X (routeTyping X)) lt s step)
    (half : RouteCoreHalf X Λ c design val 2) (B : Input D → ℕ) : RouteEnclosedHalf X Λ c design B 2 := by
  refine routeEnclosedHalf_of_oldSteps X 2 (fun x clock active cut tag s good den =>
    ⟨?_, (half x clock active cut tag s good den).2.1⟩) B
  rw [hcore]
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : (liveMapAt (fun x => dartShore x) x clock).Coloured := liveMapAt_coloured _ x clock active cut
  have sh := liveMapAt_shored x clock
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl (Tb).hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn := shape.cornerNodes (Tb) col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, -⟩ := shape.writtenFaces (Tb) col sh noPass
  have hM := liveMapAt_eq_step (fun x => dartShore x) x clock active
  have bl : (liveMapAt (fun x => dartShore x) x clock).BlackLeafAt (stepDart ((trace D x).get ⟨clock, active⟩)) := by
    rw [stepDart_of_cut cut]
    exact liveMapAt_blackLeafAt _ x clock active cut tag
  obtain ⟨σ, hσ⟩ := CoreProg.tag2Core_oldSteps lt s ((trace D x).get ⟨clock, active⟩) hM W hcn bl
  exact ⟨_, _, σ, hσ⟩

omit [Fintype (CommGroup.torsion G)] in
/-- **The retirement adds at most six enclosed strands per constructor of the owners of the state it writes** at the
route (Lemmas 14.22 and 14.37): the leaves of the island cores continue the input words of their decoders. -/
theorem enclosedCountOf_retireAll_le [DecidableEq (routeLetters X).K.K]
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (ιC : (routeLetters X).K.K →+* ℂ)
    (hιC : ∀ a, ιC (star a) = star (ιC a)) (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    {entrance : MacroState} {M M' : LiveMap} (col : M.Coloured) {u : DirectState MacroState G kG}
    (h : StateWithDetached (routeTable X (routeTyping X)) entrance M u.1)
    (h' : StateDenotes (routeTable X (routeTyping X)) entrance M'
      ((routeTable X (routeTyping X)).retireAll Xf I u.1)) :
    enclosedCountOf (routeCutListOne X) (routeCutTsrc X)
        (((routeTable X (routeTyping X)).retireAll Xf I u.1, u.2) : DirectState MacroState G kG) ≤
      enclosedCountOf (routeCutListOne X) (routeCutTsrc X) u +
        6 * ((routeTable X (routeTyping X)).retireAll Xf I u.1).objectCount := by
  obtain ⟨_, _, _, _, shape', -⟩ := h'
  have hu := h
  obtain ⟨_, _, _, _, _, shape⟩ := hu
  rw [enclosedCountOf_eq _ _ (s := (((Tb).retireAll Xf I u.1, u.2) : DirectState MacroState G kG))
      shape'.wellFormed.recipes, enclosedCountOf_eq _ _ shape.wellFormed.recipes]
  have hr := (Tb).nodeEnclosedSum_retireAll_le (routeCutListOne X) (routeCutTsrc X) ιC hιC I cand cubes apart col
    (routeCutListOne_leaf X) (fun b Z i => routeCutTsrc_leaf X b Z _ _ i) h
  have ho : (((Tb).retireAll Xf I u.1).1.2.2.map MacroVertex.recipeCount).sum ≤
      ((Tb).retireAll Xf I u.1).objectCount := by
    unfold MacroState.objectCount
    omega
  show nodeEnclosedSum _ _ ((Tb).retireAll Xf I u.1).1.1 ((Tb).retireAll Xf I u.1).1.2.2 ≤ _
  omega

end SymPlGH.Record.Direct
