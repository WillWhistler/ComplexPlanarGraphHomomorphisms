module

public import SymPlGH.Even.Direct.Route.RoutePrefixMoves
public import SymPlGH.Even.Direct.Tag0Numbers
public import SymPlGH.Even.Direct.Core.CoreTag0Growth
public import SymPlGH.Even.Direct.OldStepsClauses
public import SymPlGH.Even.Direct.LabelCarryOn
public import SymPlGH.Even.Direct.Core.CoreTag0Labels
public import SymPlGH.Even.Direct.Core.CoreTag0Leaves

/-!
# The core of the move of tag 0 keeps the invariant of the route

Lemmas 14.8, 14.23 and 14.37.

A writer with old steps (`ReplayTable.OldSteps`) keeps the node clauses of the anchor: no host passage, owners avoiding
what the owners before avoid, vacua with one port read forward, and cups of owners on words of old letters
(`ReplayTable.OldSteps.anchorNodes`). The moves of cases B and C append the empty word and contract two stems, whose
nodes are physical, and case C renames ribbons (`ReplayTable.tag0WriteB_oldSteps`, `ReplayTable.tag0WriteC_oldSteps`);
the move of case A writes junctions on old words (`ReplayTable.tag0WriteASwept_oldSteps`). At a state and a row the
move of tag 0 is the move of one of the three cases, so it keeps the numbers below a bound
(`CoreProg.tag0Core_numbers`), the white legs of the live map after the cut (`CoreProg.tag0Core_whiteLegs`), one
nesting entry per port (`CoreProg.tag0Core_nested`) and writes with old steps (`CoreProg.tag0Core_oldSteps`).

At the route the core of tag 0 keeps the invariant (`routeGood_tag0Core`), with the value and the ledger of the state,
so it is a core half of the move identities of the replay (`routeCoreHalf_tag0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.FieldedCheckerboardCutRead

open SymPlGH.Source

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- A cut of physical tag `0`, the contraction of a degree-two vertex, is no bigon. -/
theorem kind_ne_one_of_tag0 (tag : C.physicalTag = 0) : C.kind ≠ 1 := by
  intro hk
  change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 0 at tag
  rw [hk] at tag
  cases h : C.colour.faceColour C.dart <;> simp [checkerboardPhysicalMoveKind, h] at tag

end SymPlGH.Record.FieldedCheckerboardCutRead

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Source

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of the region of a stem are physical. -/
theorem physNode_stemRegion (s : Bool) (r₀ a b : ℕ) (links : List StripLink) :
    ∀ v ∈ T.stemRegion s r₀ a b links, T.physNode v = true := by
  intro v hv
  simp only [stemRegion, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | hv | rfl
  · exact T.physNode_copy _
  · exact T.physNode_linkNodes s r₀ links v hv
  · exact T.physNode_corner _ _ _ _

/-- **The move of case B writes with old steps**: it appends the empty word and contracts the stems of `z` and `x`,
whose nodes are physical. -/
theorem tag0WriteB_oldSteps (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro) :
    ∃ σ, T.OldSteps m.1 m.1.length σ m (T.tag0WriteB M hostIn root stem d m) := by
  dsimp only [ReplayTable.tag0WriteB, ReplayTable.degreeTwoWriteLeaf]
  exact ⟨_, ((T.oldSteps_extendWords m.1 m.1.length m).trans T (T.oldSteps_mergeRegion _ _ _ _ _ _
    (T.physNode_stemRegion _ _ _ _ _))).trans T (T.oldSteps_mergeRegion _ _ _ _ _ _ (T.physNode_stemRegion _ _ _ _ _))⟩

/-- **The move of case C writes with old steps**: it appends the empty word, contracts the stems of `x'` and `z`, whose
nodes are physical, and renames ribbons. -/
theorem tag0WriteC_oldSteps (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro) :
    ∃ σ, T.OldSteps m.1 m.1.length σ m (T.tag0WriteC M hostIn root stem d m) := by
  dsimp only [ReplayTable.tag0WriteC, ReplayTable.degreeTwoWriteLeaf]
  exact ⟨_, (((T.oldSteps_extendWords m.1 m.1.length m).trans T (T.oldSteps_mergeRegion _ _ _ _ _ _
    (T.physNode_stemRegion _ _ _ _ _))).trans T (T.oldSteps_mergeRegion _ _ _ _ _ _
      (T.physNode_stemRegion _ _ _ _ _))).trans T
    (OldSteps.of_adds T (AddsOldJunctions.of_rename T (T.nonPhys_rename _ _)) rfl)⟩

variable {T}

/-- **A writer with old steps keeps the node clauses of the anchor** (for Lemma 14.13): no node is a host
passage, the owners avoid every label the owners before avoid, the vacua keep one port read forward, and the cups of
the owners stay on words of old letters. The physical nodes are no host passage, no owner and no vacuum; the
non-physical nodes after the step are those before renamed, and grouping junctions, which read no coupon and have no
cup. -/
theorem OldSteps.anchorNodes {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.OldSteps ws e₀ σ m m')
    (wf : m.WellFormed) (noPass : ∀ v ∈ m.2.2, v.1 ≠ .inl T.hostPass)
    (avoid : ∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ m.2.2)
    (vac : ∀ v ∈ m.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cups : ∀ v ∈ m.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (m.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (m.1.word w)) :
    (∀ v ∈ m'.2.2, v.1 ≠ .inl T.hostPass) ∧ (∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ m'.2.2) ∧
      (∀ v ∈ m'.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)])) ∧
      ∀ v ∈ m'.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
        (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (m'.1.word w)) ∧
          ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (m'.1.word w) := by
  obtain ⟨⟨J, e, hJ⟩, -⟩ := id h
  have sub : ∀ v ∈ T.nonPhys m.2.2, v ∈ m.2.2 := fun v hv => (List.mem_filter.mp hv).1
  have inNon : ∀ v ∈ m'.2.2, T.physNode v = false → v ∈ T.nonPhys m'.2.2 := fun v hv hp =>
    List.mem_filter.mpr ⟨hv, by simp [hp]⟩
  -- a non-physical node after the step is a renamed node before or a grouping junction
  have split : ∀ v ∈ m'.2.2, T.physNode v = false →
      (∃ u ∈ m.2.2, v = renameNode σ u) ∨ ∃ w, v.1 = .inr (junctionRecipe e₀ w) := by
    intro v hv hp
    have hv' := inNon v hv hp
    rw [e] at hv'
    rcases List.mem_append.mp hv' with hv' | hv'
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
      exact Or.inl ⟨u, sub u hu, rfl⟩
    · obtain ⟨w, ew, -⟩ := hJ v hv'
      exact Or.inr ⟨w, ew⟩
  have recipeNP : ∀ v : MacroVertex, ∀ recipe, v.1 = .inr recipe → T.physNode v = false := fun v recipe hr => by
    unfold ReplayTable.physNode
    rw [hr]
  refine ⟨fun v hv ev => ?_, fun l₀ free v hv recipe hr => ?_, fun v hv hvac => ?_, fun v hv vb va J₀ hr => ?_⟩
  · have hp : T.physNode v = false := by
      unfold ReplayTable.physNode
      rw [ev]
      exact T.physicalLabel_hostPass
    rcases split v hv hp with ⟨u, hu, rfl⟩ | ⟨w, hw⟩
    · exact noPass u hu (by simpa [renameNode] using ev)
    · rw [hw] at ev
      cases ev
  · rcases split v hv (recipeNP v recipe hr) with ⟨u, hu, rfl⟩ | ⟨w, hw⟩
    · exact avoid l₀ free u hu recipe (by simpa [renameNode] using hr)
    · rw [hw] at hr
      cases hr
      exact List.not_mem_nil
  · obtain ⟨b', ω, hω, ev⟩ := id hvac
    exact OldSteps.vacPorts h (fun u hu hu' => vac u (sub u hu) hu') v
      (inNon v hv (T.physNode_of_recordNode (m := m') (Or.inl ⟨ω, T.vacuaOld b' ω hω, ev⟩))) hvac
  · exact OldSteps.cupsOld h wf (fun u hu => cups u (sub u hu)) v (inNon v hv (recipeNP v _ hr)) vb va J₀ hr

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {G : Type} [CommGroup G] {k : ℕ}

/-- **The move of tag 0 keeps the numbers below `B`** (Lemma 14.23) when `B` is above the labels and the decoders of the
table, the slots of case A, two to the word program after the move and the ports after the move. -/
theorem tag0Core_numbers {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) {B : ℕ} (h : s.1.NumbersBelow B) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) (hdec : ∀ t, ∀ l ∈ T.decoders t, l ≤ B)
    (hs : ∀ k ≤ 3, ∀ j ≤ 2 * tag0ASlots M hostIn legs root stem fringe (stepDart step) + 6,
      sweepName s.1.freshBase k j ≤ B)
    (hP : 2 ^ (tag0Core T s step).1.1.1.length ≤ B)
    (hports : ((tag0Core T s step).1.1.2.2.map fun v => v.2.length).sum ≤ B) :
    (tag0Core T s step).1.NumbersBelow B := by
  rw [tag0Core_eq_ite s hM W hcn z] at hP hports ⊢
  split_ifs at hP hports ⊢ with one one'
  · rw [tag0BCore_eq s hM W hcn z] at hP hports ⊢
    exact h.tag0StateB T W z hports
  · rw [tag0CCore_eq s hM W hcn z] at hP hports ⊢
    exact h.tag0StateC T W z hports
  · rw [tag0ACore_eq s hM W hcn z] at hP hports ⊢
    exact h.tag0StateA T h5 hlab hdec W z hs hP hports

/-- **The move of tag 0 keeps the white legs of the live map after the cut** (for Lemma 14.13). -/
theorem tag0Core_whiteLegs {M M' : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step))
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false → legName (M'.name i) ∉ (tag0Core T s step).1.1.ribbonNames := by
  rw [tag0Core_eq_ite s hM W hcn z]
  split_ifs with one one'
  · rw [tag0BCore_eq s hM W hcn z]
    exact T.tag0StateB_whiteLegs M M' s.1 hostIn legs W cut white
  · rw [tag0CCore_eq s hM W hcn z]
    exact T.tag0StateC_whiteLegs M M' s.1 hostIn legs W z cut white
  · rw [tag0ACore_eq s hM W hcn z]
    exact T.tag0StateA_whiteLegs M M' s.1 hostIn legs W z one one' cut white

/-- **The move of tag 0 writes one nesting entry per port** (Lemma 14.23). -/
theorem tag0Core_nested {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) :
    (tag0Core T s step).1.nesting.length ≤ (portList (tag0Core T s step).1.1.2.2).length := by
  rw [tag0Core_eq_ite s hM W hcn z]
  split_ifs
  · rw [tag0BCore_eq s hM W hcn z]
    exact Macro.length_nestingOf_le _
  · rw [tag0CCore_eq s hM W hcn z]
    exact Macro.length_nestingOf_le _
  · rw [tag0ACore_eq s hM W hcn z]
    exact Macro.length_nestingOf_le _

/-- **The move of tag 0 writes with old steps** over the word program of the state (for Lemma 14.13). -/
theorem tag0Core_oldSteps {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) :
    ∃ σ, T.OldSteps s.1.1.1 s.1.1.1.length σ s.1.1 (tag0Core T s step).1.1 := by
  have hb : ∀ e ∈ s.1.1.2.1.map Prod.fst, e < s.1.freshBase := fun _ he => s.1.drawingName_lt_freshBase he
  rw [tag0Core_eq_ite s hM W hcn z]
  split_ifs with one one'
  · rw [tag0BCore_eq s hM W hcn z]
    exact T.tag0WriteB_oldSteps M hostIn root stem (stepDart step) s.1.1
  · rw [tag0CCore_eq s hM W hcn z]
    exact T.tag0WriteC_oldSteps M hostIn root stem (stepDart step) s.1.1
  · rw [tag0ACore_eq s hM W hcn z]
    exact ⟨_, T.tag0WriteASwept_oldSteps M s.1.1 hostIn legs physical old root stem fringe W (stepDart step) z one one'
      T.matesOn_old s.1.freshBase hb⟩

end CoreProg

/-! ## The core of tag 0 at the route -/

section Route

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped BigOperators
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

open scoped Classical in
/-- **The core of the move of tag 0 keeps the invariant at the route** (for Lemma 14.13):
from a state good at a clock that writes the live map, at a row whose cut has tag 0, the degree-two move of the row
gives a state good after the core that writes the live map after the cut, with the value and the ledger of the state,
when the constant of the invariant is at least the growth constant of the move and the labels of the invariant are above
the labels of COPY, the strips and the corners and the decoders of the table. The move carries the label invariants on
states whose strips carry equal replays, and the owner labels (`CoreProg.tag0Core_carriesOwners`). -/
theorem routeGood_tag0Core {Λ c : ℕ} (hc : 25000 ≤ c)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 0)
    {s : DirectState MacroState G kG} (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (den : StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x clock) s.1)
    (hΛ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ) :
    ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c (fun x => dartShore x)
        design x clock (tag0Core (routeTable X (routeTyping X)) s ((trace D x).get ⟨clock, active⟩)) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        (tag0Core (routeTable X (routeTyping X)) s ((trace D x).get ⟨clock, active⟩)).1 ∧
      macroDenote (routeTable X (routeTyping X)).alphabet s.1.1 =
        macroDenote (routeTable X (routeTyping X)).alphabet
          (tag0Core (routeTable X (routeTyping X)) s ((trace D x).get ⟨clock, active⟩)).1.1 ∧
      (tag0Core (routeTable X (routeTyping X)) s ((trace D x).get ⟨clock, active⟩)).2 = s.2 := by
  set Tb := routeTable X (routeTyping X) with hTb
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  -- the live map, its cut and the degree-two vertex
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have col' : M'.Coloured := liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  have sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i :=
    liveMapAt_shored x (clock + 1)
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have z : M.DegreeTwoAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_degreeTwoAt _ x clock active cut tag
  have cutStep : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair := by
    rw [hd]
    exact liveMapAt_succ_vertex _ x clock active cut (cut.kind_ne_one_of_tag0 tag)
  -- the written data of the state
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl Tb.hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, -⟩ := shape.writtenFaces Tb col sh noPass
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  obtain ⟨hostIn', legs', physical', old', value, ledger, shape', typed⟩ :=
    tag0Core_next (design.seed.run x).1 M M' s step hM hostIn legs physical old shape hcn col sh noPass z col' sh'
      cutStep (routeTyping_physicalOne X) good.typed
  have hn : M.count ≤ inputMeasure (fun x => dartShore x) x :=
    (liveMapAt_count_le _ x clock active.le).trans (Nat.le_add_left _ _)
  have growth := (tag0Core_moveGrowth (design.seed.run x).1 M M' s step hM hostIn legs physical old shape hcn z col'
    sh' cutStep W hn).mono hc
  -- the numbers after the core, below the bound of the half step `2·clock + 1`
  have hclock : 2 * clock < 2 * (trace D x).length := by omega
  have hpow : 2 ^ stateMeasure (tag0Core Tb s step) ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) :=
    (good.bounds.step growth hclock).pow_measure_le_numberMax
  have hcount : (tag0Core Tb s step).1.1.1.length + ((tag0Core Tb s step).1.1.2.2.map fun v => v.2.length).sum ≤
      (tag0Core Tb s step).1.objectCount := by
    unfold MacroState.objectCount
    omega
  have hobj : (tag0Core Tb s step).1.objectCount ≤ stateMeasure (tag0Core Tb s step) := Nat.le_add_right _ _
  have hlt := Nat.lt_two_pow_self (n := stateMeasure (tag0Core Tb s step))
  have hP : 2 ^ (tag0Core Tb s step).1.1.1.length ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpow
  have hports : ((tag0Core Tb s step).1.1.2.2.map fun v => v.2.length).sum ≤ Tb.numberMax Λ c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) := by
    omega
  have h5 : 5 ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x)
      (2 * clock + 1) := by
    have e1 : 5 ≤ 11 ^ (2 * clock + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * clock + 1)).trans' (by norm_num)
    have e2 := Nat.le_mul_of_pos_left (11 ^ (2 * clock + 1))
      (by omega : 0 < (design.seed.run x).1.nameBound + 1 + c * Tb.countBase c (inputMeasure (fun x => dartShore x) x)
        (2 * (trace D x).length) (design.seed.run x) ^ 2)
    unfold ReplayTable.numberMax
    exact e1.trans (e2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hΛB : Λ ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length)
      (design.seed.run x) (2 * clock + 1) := by
    unfold ReplayTable.numberMax
    exact Nat.le_add_left _ _
  -- the slots of case A are bounded as its names
  have oldNP : ∀ v ∈ old, Tb.physNode v = false := fun v hv => Tb.physNode_of_recordNode (shape.oldNodes v hv)
  have hB := Tb.tag0AGrowBound_le M s.1.1 hostIn legs physical old root stem fringe W oldNP (stepDart step) z
  have hSl := ReplayTable.tag0ASlots_le M hostIn legs root stem fringe (stepDart step)
  have hslots : ∀ k ≤ 3, ∀ j ≤ 2 * ReplayTable.tag0ASlots M hostIn legs root stem fringe (stepDart step) + 6,
      sweepName s.1.freshBase k j ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x)
        (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) := by
    intro k hk j hj
    have h₁ := sweepName_le s.1.freshBase k j
    obtain ⟨S, hS⟩ : ∃ S, S = 2 * ReplayTable.tag0ASlots M hostIn legs root stem fringe (stepDart step) + 10 := ⟨_, rfl⟩
    have h₂ : (k + j + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have fb : s.1.freshBase = 3 * (s.1.nameBound + 1) + 2 := rfl
    have hX := arith_tag1_names (NU := s.1.freshBase + 3 * S ^ 2) (NB := s.1.nameBound) (S := S)
      (Zn := inputMeasure (fun x => dartShore x) x + Tb.physNodeCount s.1.1 + Tb.decoderNodeCount s.1.1 + 1)
      (by omega) (by omega) (by omega : 24843 ≤ c)
    have hlt' : s.1.freshBase + 3 * S ^ 2 < Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x)
        (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) :=
      good.bounds.lt_numberMax_succ hclock hX
    omega
  have numbers := tag0Core_numbers s hM W hcn z
    (good.numbers.mono (ReplayTable.numberMax_mono (by omega : 2 * clock ≤ 2 * clock + 1))) h5
    ⟨hΛ.1.trans hΛB, fun t => ⟨(hΛ.2 t).1.trans hΛB, (hΛ.2 t).2.1.trans hΛB⟩⟩
    (fun t l hl => ((hΛ.2 t).2.2 l hl).trans hΛB) hslots hP hports
  -- the anchor after the move
  obtain ⟨σ, steps⟩ := tag0Core_oldSteps s hM W hcn z
  obtain ⟨n₁, n₂, n₃, n₄⟩ := steps.anchorNodes shape.wellFormed good.anchored.noHostPass good.anchored.avoid
    good.anchored.vacPorts good.anchored.cupsOld
  have carries := CoreProg.tag0Core_carriesOwners (routeTableSide X).NT.listOne
    (letterSrcAt Tb.transportLabel (routeCoreOf Tb Tb.islandLabel)) s hM shape W hcn z
  have anchored : RouteAnchor X (tag0Core Tb s step).1 :=
    ⟨ReplayTable.RouteLabels.of_carriesOn carries.1 carries.2 good.anchored.labels, n₁, n₂, n₃, n₄,
      CoreProg.tag0Core_leafHistory (design.seed.run x).1 M s step hM hostIn legs physical old shape hcn col sh noPass z
        good.anchored.leaves⟩
  exact ⟨ReplayGood.coreHalf good active typed anchored growth numbers (tag0Core_nested s hM W hcn z)
    (tag0Core_whiteLegs s hM W hcn z cutStep good.whiteLegs), ⟨_, _, _, _, _, shape'⟩, value, ledger⟩

open scoped Classical in
/-- **The core of tag 0 is a core half at the route** (for Lemma 14.13): by `routeGood_tag0Core` the
value and the ledger after the core are those of the state, when the core of tag 0 of the design runs as
`CoreProg.tag0Core`, the constant of the invariant is at least the growth constant of the move and the labels of the
invariant are above the labels of COPY, the strips and the corners and the decoders of the table. -/
theorem routeCoreHalf_tag0 {Λ c : ℕ} (hc : 25000 ≤ c)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 0).run (s, step) = tag0Core (routeTable X (routeTyping X)) s step)
    (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (hΛ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ) :
    RouteCoreHalf X Λ c design val 0 := by
  intro x clock active cut tag s good den
  rw [hcore]
  obtain ⟨g, w, v, l⟩ := routeGood_tag0Core X hc active cut tag good den hΛ
  refine ⟨g, w, ?_⟩
  unfold stateDenote
  rw [v, l]

end Route

end SymPlGH.Record.Direct
