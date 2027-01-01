module

public import SymPlGH.Even.Direct.Route.RoutePrefixMoves
public import SymPlGH.Even.Direct.Route.RouteTag1
public import SymPlGH.Even.Direct.Tag2MoveGrowth
public import SymPlGH.Even.Direct.Tag2DigonNumbers
public import SymPlGH.Even.Direct.ShapeRecordLabels
public import SymPlGH.Even.Direct.Leaf.LeafDigonCloseFacts
public import SymPlGH.Even.Direct.Tag2Anchor
public import SymPlGH.Even.Direct.Leaf.LeafDigonLast
public import SymPlGH.Even.Direct.Leaf.LeafTag2Next
public import SymPlGH.Even.Direct.Leaf.LeafDigonWritten
public import SymPlGH.Even.Direct.Route.RouteTag4
public import SymPlGH.Even.Direct.Leaf.LeafNextWrittenGrafts
public import SymPlGH.Even.Direct.Leaf.LeafFaces
public import SymPlGH.Even.Direct.Core.CoreTag2Labels
public import SymPlGH.Even.Direct.Tag2LeafHistory

/-!
# The core of the move of tag 2 keeps the invariant of the route

Lemmas 14.9, 14.11, 14.23 and 14.37.

At the route, from a state good at a clock whose cut has tag 2 (the black leaf petal, Lemma 14.9, with the digon of
Lemma 14.11 when the hub has degree two), the core of the move gives a state good after the core
(`routeGood_tag2Core`): it is route-typed, grows the state as Lemma 14.23 asks at the data written after the move
(`ReplayTable.Shape.tag2_moveGrowth_of_written`, with `ReplayTable.tag2WriteDigon_written` and
`ReplayTable.tag2WriteHub_written`), writes the live map after the vertex cut (`Shape.tag2State_next_of`, with the faces
`ReplayTable.tag2WriteHub_faces`), carries the labels of the route (`ReplayTable.tag2State_carriesOwners`), and the
value of the state times the value of its ledger is that after the core. The nodes it writes that are not physical
are the old nodes of the state renamed and grouping junctions on old words (`ReplayTable.tag2WriteHub_oldNodes`,
`ReplayTable.tag2WriteDigon_facts`), and the renaming keeps the labels, the recipes and the shape of the vacua, so no
node is a host passage, the owners avoid what the owners of the state avoid, the vacua keep one unflagged port and the
cups of the owners stay on words of old letters (`ReplayTable.anchorNodes_renamed`). The numbers of the state after
the core are below the bound of the half step `2·clock + 1` (`MacroState.NumbersBelow.tag2State`), and no ribbon
after the core carries the leg name of a white dart of the live map after the cut (`ReplayTable.tag2State_whiteLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Source

/-! ## The core of tag 2 at the route -/

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Record.Direct.CoreProg
open scoped BigOperators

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

open scoped Classical in
/-- **The core of the move of tag 2 keeps the invariant at the route** (for Lemma 14.13): from a
state good at a clock that writes the live map, at a row whose cut has tag 2, the black leaf petal of
the row gives a state good after the core that writes the live map after the cut, and the value of the state times the
value of its ledger is that after the core, when the constant of the invariant is at least the growth constant of the
move, the ledger of `q` has the value `q`, and the labels of the invariant are above the labels of the record. -/
theorem routeGood_tag2Core (lt : ScaleLedgers G kG) (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = val lt.q)
    {Cq : ℕ} (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K)) {Λ c : ℕ}
    (hc : tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 2)
    {s : DirectState MacroState G kG} (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (den : StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x clock) s.1) :
    ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c (fun x => dartShore x)
        design x clock (CoreProg.tag2Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        (CoreProg.tag2Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)).1 ∧
      val s.2 * stateDenote (routeTable X (routeTyping X)).alphabet s.1 =
        val (CoreProg.tag2Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)).2 *
          stateDenote (routeTable X (routeTyping X)).alphabet
            (CoreProg.tag2Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)).1 := by
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  set u := CoreProg.tag2Core (routeTable X (routeTyping X)) lt s step with hu
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  -- the live map, its cut and the black leaf petal
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have col' : M'.Coloured := liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  have sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i :=
    liveMapAt_shored x (clock + 1)
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have bl : M.BlackLeafAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_blackLeafAt _ x clock active cut tag
  have cutStep : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair := by
    rw [hd]
    exact liveMapAt_succ_vertex _ x clock active cut (cut.kind_ne_one_of_tag2 tag)
  have last' : M.rot (M.rot (M.face (stepDart step))) = M.face (stepDart step) → M'.count = 0 := by
    rw [hd]
    exact liveMapAt_succ_count_blackLeafDigon _ x clock active cut tag
  -- the written data of the state
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl (routeTable X (routeTyping X)).hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes (routeTable X (routeTyping X)) M s.1.1 hostIn :=
    shape.cornerNodes (routeTable X (routeTyping X)) col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, rf, f₁, f₂, f₃, f₄⟩ := shape.writtenFaces (routeTable X (routeTyping X)) col sh noPass
  have F : StemFaces (routeTable X (routeTyping X)) M s.1.1 old stem fringe rf := ⟨f₁, f₂, f₃, f₄⟩
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have oldIn : ∀ v ∈ old, v ∈ s.1.1.2.2 := fun v hv => shape.nodes.symm.subset (List.mem_append_right _ hv)
  have oldNP : ∀ v ∈ old, (routeTable X (routeTyping X)).physNode v = false := fun v hv =>
    (routeTable X (routeTyping X)).physNode_of_recordNode (shape.oldNodes v hv)
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) →
      (routeTable X (routeTyping X)).MatesOn W := fun W h => (routeTable X (routeTyping X)).matesOn_old W h
  have hb : ∀ x ∈ s.1.1.2.1.map Prod.fst, x < s.1.freshBase := fun _ hx => s.1.drawingName_lt_freshBase hx
  -- the move at the row is the move at the drawing data
  obtain ⟨e₁, -⟩ := CoreProg.tag2Core_eq lt s hM W hcn bl
  have ecore : u.1 = (routeTable X (routeTyping X)).tag2State M hostIn legs root stem fringe (stepDart step) s.1 := by
    rw [hu, e₁]
  have ledger : val u.2 = val s.2 * ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) ^
      tag2Exp M hostIn fringe (stepDart step) s.1.freshBase := by
    rw [hu, e₁]
    show val (s.2 * lt.q ^ _) = _
    rw [map_mul, map_zpow, ← hq]
  -- the state after the core: a route-typed shape of the live map after the cut
  obtain ⟨hostIn', legs', detached', physical', old', shape'⟩ :=
    Shape.tag2State_next_of (routeTable X (routeTyping X)) (design.seed.run x).1 M M' s.1 hostIn legs physical old
      shape W (stepDart step) bl cutStep last' fun rr => ⟨_, _, _, _, _, _, _, _,
        (routeTable X (routeTyping X)).tag2WriteHub_written M M' s.1.1 hostIn legs physical old root stem fringe W
          (stepDart step) bl rr s.1.freshBase hb mates oldNP col' sh' cutStep,
        (routeTable X (routeTyping X)).tag2WriteHub_faces M M' s.1.1 hostIn legs physical old root stem fringe W
          (stepDart step) bl rr s.1.freshBase hb mates oldNP shape.oldPorts rf F cutStep⟩
  have v := (routeTable X (routeTyping X)).tag2State_value M s.1 hostIn legs physical old root stem fringe W
    (stepDart step) bl mates
  have ty := (routeTable X (routeTyping X)).tag2State_routeTyped (routeTyping X) (routeTyping_physicalOne X) M s.1
    hostIn legs physical old root stem fringe W (stepDart step) bl mates good.typed
  -- the growth of the move, at the data written after it
  have hn : M.count ≤ inputMeasure (fun x => dartShore x) x :=
    (liveMapAt_count_le _ x clock active.le).trans (Nat.le_add_left _ _)
  have growth := (ReplayTable.Shape.tag2_moveGrowth_of_written (routeTable X (routeTyping X)) (design.seed.run x).1
    M M' s u hostIn legs physical old shape bl cutStep last' W
    (fun rr => (routeTable X (routeTyping X)).tag2WriteHub_written M M' s.1.1 hostIn legs physical old root stem
      fringe W (stepDart step) bl rr s.1.freshBase hb mates oldNP col' sh' cutStep)
    (fun rr => (routeTable X (routeTyping X)).tag2WriteDigon_written M M' s.1.1 hostIn legs physical old root stem
      fringe W (stepDart step) bl rr s.1.freshBase hb mates oldNP cutStep (last' rr))
    val inj hqr hn ecore ledger).mono hc
  -- the anchor after the core
  obtain ⟨σ, split, ext⟩ := (routeTable X (routeTyping X)).tag2State_split M s.1 hostIn legs physical old root stem
    fringe W (stepDart step) bl oldNP shape.oldPorts oldIn
  rw [← ecore] at split ext
  obtain ⟨a₁, a₂, a₃, a₄⟩ := (routeTable X (routeTyping X)).anchorNodes_renamed shape.wellFormed split ext
    good.anchored.noHostPass good.anchored.avoid good.anchored.vacPorts good.anchored.cupsOld
  -- the labels of the route after the core: the black leaf petal carries the labels and the owner labels
  have labels : (routeTable X (routeTyping X)).RouteLabels (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) u.1 := by
    rw [ecore]
    obtain ⟨cl, co⟩ := (routeTable X (routeTyping X)).tag2State_carriesOwners (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (design.seed.run x).1 M s.1 hostIn legs physical old root stem fringe shape W (stepDart step) bl mates
    exact ReplayTable.RouteLabels.of_carriesOn cl co good.anchored.labels
  have anchored : RouteAnchor X u.1 := ⟨labels, a₁, a₂, a₃, a₄, by
    rw [ecore]
    exact (routeTable X (routeTyping X)).tag2State_leafHistory (design.seed.run x).1 M s.1 hostIn legs physical old
      root stem fringe shape W (stepDart step) bl mates good.anchored.leaves⟩
  -- no ribbon after the core carries the leg name of a white dart of the live map after the cut
  have whiteLegs : ∀ i < M'.count, M'.black i = false → legName (M'.name i) ∉ u.1.1.ribbonNames := by
    rw [ecore]
    exact (routeTable X (routeTyping X)).tag2State_whiteLegs M M' s.1 hostIn legs W bl cutStep good.whiteLegs
  -- one nesting entry per port
  have nested : u.1.nesting.length ≤ (portList u.1.1.2.2).length := by
    rw [ecore]
    unfold ReplayTable.tag2State
    split_ifs
    all_goals exact MacroState.afterMove_nested _ _ _
  rw [← ecore] at shape' ty
  refine routeGood_of_core X val hrec active good ty anchored growth nested whiteLegs shape'
    (fun B h5 _ nB hinl hrec' hP hnames hports => ?_) (by rw [ecore]; exact v.1) ledger
  have shape'' := shape'
  rw [ecore] at shape'' hinl hP hnames hports ⊢
  exact nB.tag2State h5 shape.wellFormed shape'' hinl hrec' hP hnames hports

open scoped Classical in
/-- **The core of tag 2 is a core half at the route** (for Lemma 14.13): by
`routeGood_tag2Core`, when the core of tag 2 of the design runs as `CoreProg.tag2Core`, the ledger of `q` has the value
`q`, the constant of the invariant is at least the growth constant of the move, the labels of the invariant are above
the labels of the record. -/
theorem routeCoreHalf_tag2 (lt : ScaleLedgers G kG) (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = val lt.q)
    {Cq : ℕ} (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K)) {Λ c : ℕ}
    (hc : tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 2).run (s, step) = CoreProg.tag2Core (routeTable X (routeTyping X)) lt s step) :
    RouteCoreHalf X Λ c design val 2 := by
  intro x clock active cut tag s good den
  rw [hcore]
  exact routeGood_tag2Core X lt val inj hq hqr hc hrec active cut tag good den

end Route

end SymPlGH.Record.Direct
