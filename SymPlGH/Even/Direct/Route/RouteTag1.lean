module

public import SymPlGH.Even.Direct.Route.RouteGood
public import SymPlGH.Even.Direct.Tag1StateLabels
public import SymPlGH.Even.Direct.Tag1MoveGrowth
public import SymPlGH.Even.Direct.Bigon.BigonTag1Next
public import SymPlGH.Even.Direct.Bigon.BigonJunctionWords
public import SymPlGH.Even.Direct.LiveMapDarts
public import SymPlGH.Even.Direct.LiveShores
public import SymPlGH.Even.Direct.WrittenCorners
public import SymPlGH.Even.Direct.MacroReplay
public import SymPlGH.Even.Direct.Tag1StateNumbers
public import SymPlGH.Even.Direct.Tag1WhiteLegs
public import SymPlGH.Even.Direct.Leaf.LeafTag1Replay

/-!
# The core of the move of tag 1 keeps the invariant of the route

Lemmas 14.9, 14.23 and 14.37.

The live map carries the checkerboard at every clock of the schedule (`liveMapAt_coloured_le`), the map of a row is the
live map (`liveMapAt_eq_step`) and the dart of the move at a row is the selected dart of its cut read
(`stepDart_of_cut`). A move that writes its drawing with `MacroState.afterMove` keeps one nesting entry per port
(`MacroState.afterMove_nested`), a step carrying the label components, the strip labels and the owner labels carries
the route labels (`ReplayTable.RouteLabels.of_carries`), and a number bounded as the names after a step of bounded
growth is below the bound on the numbers at the next half step (`ReplayBounds.lt_numberMax_succ`).

At the route, from a state good at a clock whose cut has tag 1 (the black bigon move, Lemma 14.9), the core of the move
gives a state good after the core (`routeGood_tag1Core`): it is route-typed, grows the state as
Lemma 14.23 asks, writes the
live map after the cut, has the value of the state up to `q⁻¹`, and carries the anchor. The nodes it writes that are
not physical are the old nodes of the state and grouping junctions (`ReplayTable.tag1Write_oldNodes`), so no node is a
host passage, the owners avoid what the owners of the state avoid, the vacua keep their ports and the cups of the
owners stay on words of old letters. The numbers of the state after the core are below the bound of the half step
`2·clock + 1` (`MacroState.NumbersBelow.tag1State`): its slots are bounded as its names, two to its word program is
at most two to its measure, and its ports are at most its measure. No ribbon after the core carries the leg name of a
white dart of the live map after the cut (`ReplayTable.tag1State_whiteLegs`). The labels `Λ` of the invariant are
above the labels of COPY, the strips and the corners and the decoders of the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped BigOperators

/-! ## The schedule -/

section Schedule

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The live map carries the checkerboard at every clock of the schedule** (for Lemma 14.13): at a
row by the cut read of the
row, at the end because it has no dart. -/
theorem liveMapAt_coloured_le (shoreBit : Input D → ℕ → Bool) (x : Input D) {clock : ℕ}
    (h : clock ≤ (trace D x).length) : (liveMapAt shoreBit x clock).Coloured := by
  rcases Nat.lt_or_ge clock (trace D x).length with hlt | hge
  · obtain ⟨cut⟩ := fieldedEvenCheckerboardTraceProgram_cut D.residuePalette x.val.val x.val.property.1 clock hlt
    exact liveMapAt_coloured shoreBit x clock hlt cut
  · obtain rfl : clock = (trace D x).length := le_antisymm h hge
    have hc := liveMapAt_final_count shoreBit x
    exact ⟨fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega)⟩

/-- **The map of a row of the schedule is the live map** at its clock (Theorem 42.1). -/
theorem liveMapAt_eq_step (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) :
    liveMapAt shoreBit x clock =
      LiveMap.ofSchedule ((trace D x).get ⟨clock, active⟩).1.1 (originalFaceBit x) (shoreBit x) := by
  rw [(fieldedEvenCheckerboardTraceProgram_prefixes D.residuePalette x.val.val x.val.property.1 clock active).1]
  rfl

/-- **The dart of the move at a row is the selected dart of its cut read** (Theorem 42.1). -/
theorem stepDart_of_cut {x : Input D} {clock : ℕ} {active : clock < (trace D x).length}
    (cut : CutAt D x clock active) : stepDart ((trace D x).get ⟨clock, active⟩) = cut.dart.val := by
  unfold stepDart
  rw [cut.selected]

end Schedule

/-! ## Moves -/

/-- **A move keeps one nesting entry per port** (Lemma 14.23): it writes the nesting record of its drawing. -/
theorem MacroState.afterMove_nested (s : MacroState) (d' : Macro) (ev : List WiringEvent) :
    (s.afterMove d' ev).nesting.length ≤ (portList (s.afterMove d' ev).1.2.2).length :=
  Macro.length_nestingOf_le d'

section Generic

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **A step carrying the label components, the strip labels and the owner labels carries the route labels**
(for Lemma 14.13). -/
theorem ReplayTable.RouteLabels.of_carries {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {s s' : MacroState} (cl : T.CarriesLabels listOne tsrc s s') (co : T.CarriesOwners listOne tsrc s s')
    (hs : T.RouteLabels listOne tsrc s) : T.RouteLabels listOne tsrc s' :=
  ⟨co hs.2.2 hs.1, cl.1 hs.2.1, cl.2 hs.2.2⟩

variable (T) in
/-- **The host passage is no physical label**: neither COPY, a corner, a strip nor a decoder. -/
theorem ReplayTable.physicalLabel_hostPass : T.physicalLabel T.hostPass = false := by
  obtain ⟨-, hc, hp, hq, -, hs⟩ := T.hostPassApart
  simp [ReplayTable.physicalLabel, hc, hp, hq, (hs false).1, (hs true).1, (hs false).2.1, (hs true).2.1]

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **Growth with a constant gives growth with every larger constant** (Lemma 14.23). -/
theorem MoveGrowth.mono {c c' n : ℕ} {s u : DirectState MacroState G k} (g : MoveGrowth T c n s u) (h : c ≤ c') :
    MoveGrowth T c' n s u where
  leaves := g.leaves
  phys := g.phys.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  macroSize := g.macroSize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  size := g.size.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  names := g.names.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

/-- **A number bounded as the names after a step of bounded growth is below the bound on the numbers of the run at the
next half step** (Lemma 14.23). -/
theorem ReplayBounds.lt_numberMax_succ {Λ c n H h Y : ℕ} {s₀ s : DirectState MacroState G k}
    (b : ReplayBounds T c n H s₀ h s) (hh : h < H)
    (hY : Y + 1 ≤ 10 * (s.1.nameBound + 1) + c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2) :
    Y < T.numberMax Λ c n H s₀ (h + 1) := by
  have hD : T.decoderNodeCount s.1.1 ≤ T.leafMax s₀ H := by
    unfold ReplayTable.leafMax
    have := b.leaves
    omega
  have hP : T.physNodeCount s.1.1 ≤ T.physMax c n s₀ H := by
    unfold ReplayTable.physMax
    refine b.phys.trans (Nat.add_le_add_left ?_ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hh.le) (by omega)
  have hQ : n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1 ≤ T.countBase c n H s₀ := by
    unfold ReplayTable.countBase
    omega
  have e₁ := b.names
  have e₂ : c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2 ≤ c * T.countBase c n H s₀ ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ 2)
  have e₃ : c * T.countBase c n H s₀ ^ 2 ≤ (s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) * 11 ^ h :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num)))
  have e₄ : (s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) * 11 ^ (h + 1) =
      10 * ((s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) * 11 ^ h) +
        (s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) * 11 ^ h := by ring
  have e₅ := Nat.mul_le_mul_left 10 e₁
  have e₆ : Y < (s₀.1.nameBound + 1 + c * T.countBase c n H s₀ ^ 2) * 11 ^ (h + 1) := by omega
  unfold ReplayTable.numberMax
  exact lt_of_lt_of_le e₆ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end Generic

/-! ## The core of tag 1 at the route -/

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
/-- **The core of the move of tag 1 keeps the invariant at the route** (for Lemma 14.13):
from a state good at a clock that writes the live map, at a row whose cut has tag 1, the black bigon move of the row
gives a state good after the core that writes the live map after the cut, with the value of the state up to `q⁻¹` and
its ledger times `q⁻¹`, when the constant of the invariant is at least the growth constant of the move, the ledger of
`q` has the value `q`, and the labels of the invariant are above the labels of COPY, the strips and the corners and
the decoders of the table. -/
theorem routeGood_tag1Core (lt : ScaleLedgers G kG) (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = val lt.q)
    {Cq : ℕ} (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K)) {Λ c : ℕ}
    (hc : tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 1)
    {s : DirectState MacroState G kG} (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (den : StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x clock) s.1)
    (hΛ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ) :
    ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c (fun x => dartShore x)
        design x clock (CoreProg.tag1Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        (CoreProg.tag1Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)).1 ∧
      macroDenote (routeTable X (routeTyping X)).alphabet s.1.1 =
        ((routeTable X (routeTyping X)).q : (routeLetters X).K.K)⁻¹ *
          macroDenote (routeTable X (routeTyping X)).alphabet
            (CoreProg.tag1Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)).1.1 ∧
      val (CoreProg.tag1Core (routeTable X (routeTyping X)) lt s ((trace D x).get ⟨clock, active⟩)).2 =
        val s.2 * ((routeTable X (routeTyping X)).q : (routeLetters X).K.K)⁻¹ := by
  set Tb := routeTable X (routeTyping X) with hTb
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  -- the live map, its cut and the bigon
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
  -- the written data of the state
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl Tb.hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, shape'⟩ := Shape.tag1State_next Tb _ M M' s.1 hostIn legs physical old shape col sh
    noPass (stepDart step) bb col' sh' cutStep
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have hb : ∀ y ∈ s.1.1.2.1.map Prod.fst, y < s.1.freshBase := fun _ hy => s.1.drawingName_lt_freshBase hy
  have hrx := W.tag1_hrx bb
  have hry := W.tag1_hry bb
  have hn : M.count ≤ inputMeasure (fun x => dartShore x) x :=
    (liveMapAt_count_le _ x clock active.le).trans (Nat.le_add_left _ _)
  have growth := (CoreProg.tag1Core_moveGrowth lt val inj hq hqr _ M M' s step hM hostIn legs physical old shape hcn
    bb col' sh' cutStep W hn).mono hc
  have ecore := CoreProg.tag1Core_eq lt s hM W hcn bb
  rw [ecore] at growth ⊢
  -- no ribbon after the core carries the leg name of a white dart of the live map after the cut
  have whiteLegs := Tb.tag1State_whiteLegs M M' s.1 hostIn legs W bb cutStep good.whiteLegs
  -- the numbers after the core, below the bound of the half step `2·clock + 1`
  have hclock : 2 * clock < 2 * (trace D x).length := by omega
  have hpow : 2 ^ stateMeasure ((Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1, s.2 * lt.q⁻¹) :
      DirectState MacroState G kG) ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x)
        (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) :=
    (good.bounds.step growth hclock).pow_measure_le_numberMax
  have hcount : (Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1).1.length +
      ((Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1).2.2.map
        fun v => v.2.length).sum ≤ (Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1).objectCount := by
    have e₁ : (Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1).1 =
        Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1 := rfl
    unfold MacroState.objectCount
    rw [e₁]
    omega
  have hobj : (Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1).objectCount ≤
      stateMeasure ((Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1, s.2 * lt.q⁻¹) :
        DirectState MacroState G kG) := Nat.le_add_right _ _
  have hlt := Nat.lt_two_pow_self (n := stateMeasure ((Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1,
    s.2 * lt.q⁻¹) : DirectState MacroState G kG))
  have hP : 2 ^ (Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1).1.length ≤
      Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x)
        (2 * clock + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpow
  have hports : ((Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1).2.2.map
      fun v => v.2.length).sum ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length)
        (design.seed.run x) (2 * clock + 1) := by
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
  -- the slots of the move are bounded as its names
  have oldNP : ∀ v ∈ old, Tb.physNode v = false := fun v hv => Tb.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨hN, hL, hY⟩ := Tb.tag1_material_le M s.1.1 hostIn legs physical old root stem fringe W oldNP
    (stepDart step) bb s.1.freshBase
  have hslots : ∀ k ≤ 10 + 2 * (ReplayTable.tag1Interval M hostIn fringe (stepDart step) s.1.freshBase).length,
      ∀ j ≤ 4 * ((ReplayTable.tag1Interval M hostIn fringe (stepDart step) s.1.freshBase).map
          fun f => f.links.length + 2).sum + 4 * ReplayTable.tag1PrepCount M legs root stem fringe (stepDart step),
      sweepName s.1.freshBase k j ≤ Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x)
        (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) := by
    intro k hk j hj
    have h₁ := sweepName_le s.1.freshBase k j
    obtain ⟨S, hS⟩ : ∃ S, S = 10 + 2 * (ReplayTable.tag1Interval M hostIn fringe (stepDart step) s.1.freshBase).length +
        (4 * ((ReplayTable.tag1Interval M hostIn fringe (stepDart step) s.1.freshBase).map
          fun f => f.links.length + 2).sum + 4 * ReplayTable.tag1PrepCount M legs root stem fringe (stepDart step)) +
        1 := ⟨_, rfl⟩
    have h₂ : (k + j + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have fb : s.1.freshBase = 3 * (s.1.nameBound + 1) + 2 := rfl
    have hc' : 24843 ≤ c := by
      unfold tag1GrowthConst at hc
      omega
    have hX := arith_tag1_names (NU := s.1.freshBase + 3 * S ^ 2) (NB := s.1.nameBound) (S := S)
      (Zn := inputMeasure (fun x => dartShore x) x + Tb.physNodeCount s.1.1 + Tb.decoderNodeCount s.1.1 + 1)
      (by omega) (by omega) hc'
    have hlt' : s.1.freshBase + 3 * S ^ 2 < Tb.numberMax Λ c (inputMeasure (fun x => dartShore x) x)
        (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) :=
      good.bounds.lt_numberMax_succ hclock hX
    omega
  have numbers := (good.numbers.mono (ReplayTable.numberMax_mono (by omega : 2 * clock ≤ 2 * clock + 1))).tag1State
    Tb h5 ⟨hΛ.1.trans hΛB, fun t => ⟨(hΛ.2 t).1.trans hΛB, (hΛ.2 t).2.1.trans hΛB⟩⟩
    (fun t l hl => ((hΛ.2 t).2.2 l hl).trans hΛB) W bb hslots le_rfl le_rfl hP hports
  -- the nodes after the move that are not physical are old nodes of the state or grouping junctions
  obtain ⟨J, hperm, hJ⟩ := Tb.tag1Write_oldNodes M s.1.1 hostIn legs physical old root stem fringe W (stepDart step) bb
    s.1.freshBase hb oldNP shape.oldPorts
  have split : ∀ v ∈ (Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1).2.2,
      Tb.physNode v = false → v ∈ s.1.1.2.2 ∨ ∃ w, v.1 = .inr (junctionRecipe s.1.1.1.length w) := by
    intro v hv hp
    rcases List.mem_append.mp (hperm.subset (List.mem_filter.mpr ⟨hv, by simp [hp]⟩)) with ho | hj
    · exact Or.inl (shape.nodes.symm.subset (List.mem_append_right _ ho))
    · exact Or.inr (hJ v hj)
  have recipeNP : ∀ v : MacroVertex, ∀ recipe, v.1 = .inr recipe → Tb.physNode v = false := fun v recipe hr => by
    unfold ReplayTable.physNode
    rw [hr]
  -- the anchor after the move
  have anchored : RouteAnchor X (Tb.tag1State M hostIn legs root stem fringe (stepDart step) s.1) := by
    obtain ⟨cl, co⟩ := Tb.tag1State_carriesOwners (routeTableSide X).NT.listOne
      (letterSrcAt Tb.transportLabel (routeCoreOf Tb Tb.islandLabel)) _ M s.1 hostIn legs physical old root stem fringe
      shape W (stepDart step) bb Tb.matesOn_old hrx hry
    refine ⟨ReplayTable.RouteLabels.of_carries cl co good.anchored.labels, fun v hv e => ?_,
      fun l₀ free v hv recipe hr => ?_, fun v hv hvac => ?_, fun v hv vb va J₀ hr => ?_,
      Tb.tag1State_leafHistory M s.1 hostIn legs physical old root stem fringe W (stepDart step) bb Tb.matesOn_old hrx
        hry (startsBelow_of_named shape.strands) good.anchored.leaves⟩
    · -- no host passage: a host passage is not physical, so it would be an old node
      have hp : Tb.physNode v = false := by
        unfold ReplayTable.physNode
        rw [e]
        exact Tb.physicalLabel_hostPass
      rcases split v hv hp with ho | ⟨w, hw⟩
      · exact good.anchored.noHostPass v ho e
      · rw [hw] at e
        cases e
    · -- the owners: old owners or junctions, which read no coupon
      rcases split v hv (recipeNP v recipe hr) with ho | ⟨w, hw⟩
      · exact good.anchored.avoid l₀ free v ho recipe hr
      · rw [hw] at hr
        cases hr
        exact List.not_mem_nil
    · -- the vacua: old coupons, so old nodes of the state
      obtain ⟨b', ω, hω, e⟩ := id hvac
      rcases split v hv (Tb.physNode_of_recordNode (m := s.1.1) (Or.inl ⟨ω, Tb.vacuaOld b' ω hω, e⟩)) with ho | ⟨w, hw⟩
      · exact good.anchored.vacPorts v ho hvac
      · rw [hw] at e
        cases e
    · -- the cups of the owners: old owners on the extended program, or junctions without cup factors
      rcases split v hv (recipeNP v _ hr) with ho | ⟨w, hw⟩
      · obtain ⟨hb', ha'⟩ := good.anchored.cupsOld v ho vb va J₀ hr
        have hwi := shape.wellFormed.recipes v ho _ hr
        have hext := Tb.progExtends_tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1
        refine ⟨fun w' e' => ?_, fun w' e' => ?_⟩
        · subst e'
          change MagicBlocks.OnWord Tb.oldLetters
            ((Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1).1.word w')
          rw [hext.word hwi.1.1]
          exact hb' w' rfl
        · subst e'
          change MagicBlocks.OnWord Tb.oldLetters
            ((Tb.tag1Write M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1).1.word w')
          rw [hext.word hwi.1.2]
          exact ha' w' rfl
      · rw [hw] at hr
        simp only [junctionRecipe, Sum.inr.injEq, Expr.comp.injEq, Expr.tensor.injEq] at hr
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hr
        exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  refine ⟨ReplayGood.coreHalf good active
    (Tb.tag1State_routeTyped (routeTyping X) (routeTyping_physicalOne X) M s.1 hostIn legs physical old root stem fringe
      W (stepDart step) bb Tb.matesOn_old hrx hry good.typed) anchored growth numbers
    (MacroState.afterMove_nested _ _ _) whiteLegs, ⟨_, _, _, _, _, shape'⟩,
    (Tb.tag1Write_value M s.1.1 hostIn legs physical old root stem fringe W (stepDart step) bb s.1.freshBase hb
      Tb.matesOn_old hrx hry).1, ?_⟩
  show val (s.2 * lt.q⁻¹) = _
  rw [map_mul, map_inv, ← hq]

end Route

end SymPlGH.Record.Direct
