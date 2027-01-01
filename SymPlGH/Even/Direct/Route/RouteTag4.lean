module

public import SymPlGH.Even.Direct.Route.RouteTag3
public import SymPlGH.Even.Direct.White.WhitePetalStateAnchor
public import SymPlGH.Even.Direct.White.WhitePetalStateCore
public import SymPlGH.Even.Direct.Core.CoreTag4Growth
public import SymPlGH.Even.Direct.Tag4Numbers
public import SymPlGH.Even.Direct.Tag4Ribbons
public import SymPlGH.Even.Direct.Leaf.LeafTag2Next
public import SymPlGH.Even.Direct.Leaf.LeafDigonLast
public import SymPlGH.Even.Direct.Leaf.LeafDigonWritten
public import SymPlGH.Even.Direct.Tag2MoveGrowth
public import SymPlGH.Even.Direct.Tag2DigonNumbers
public import SymPlGH.Even.Direct.Tag2Anchor
public import SymPlGH.Even.Direct.Tag2NamesRun
public import SymPlGH.Even.Direct.White.WhitePetalStateLabels
public import SymPlGH.Even.Direct.Core.CoreTag2Labels
public import SymPlGH.Even.Direct.FuseConnStmts
public import SymPlGH.Even.Direct.TerminalRange
public import SymPlGH.Even.Direct.Tag4LeafHistory
public import SymPlGH.Even.Direct.Tag2LeafHistory

/-!
# The core of the move of tag 4 keeps the invariant of the route

Lemmas 14.11, 14.23 and 14.37.

A cut of tag 4 is no bigon (`FieldedCheckerboardCutRead.kind_ne_one_of_tag4`), and when the hub of its white petal has
degree two the four darts of the petal are the whole connected live map, so the cut leaves no dart
(`liveMapAt_succ_count_whitePetalTerminal`).

At the route, from a state good at a clock whose cut has tag 4 (the white petal, Lemma 14.11), the
core of the move gives a
state good after the core (`routeGood_tag4Core`). When the hub has degree at least four the core is the move of the
white petal at written data of the state (`CoreProg.tag4Core_eq`): it writes the live map after the cut and is
route-typed (`ReplayTable.Shape.tag4State_nextAt`), grows the state as Lemma 14.23 asks
(`CoreProg.tag4Core_moveGrowth`),
carries the four node clauses of the anchor (`ReplayTable.Shape.tag4State_anchor`), names no white leg of the live map
after the cut (`ReplayTable.tag4State_whiteLegs`) and keeps the numbers below the bound of the half step
(`MacroState.NumbersBelow.tag4State`). When the hub has degree two (Lemma 14.11) the core is the move of the black leaf
petal at the corner `rot d` of the leaf, whose hub has degree two: the digon of tag 2, with the same facts
(`Shape.tag2State_next_of`, `ReplayTable.Shape.tag2_moveGrowth_of_written` at the data written after the
digon, `ReplayTable.anchorNodes_renamed`, `ReplayTable.tag2State_whiteLegs`, `MacroState.NumbersBelow.tag2State`). In
both cases the value of the state times the value of its ledger is that after the core, and the labels of the route
hold after the core (`CoreProg.tag4RouteLabels_of_eq`, with the labels carried by the digon of tag 2,
`ReplayTable.tag2State_carriesOwners`). So the core of tag 4 is a core half at the route (`routeCoreHalf_tag4`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.FieldedCheckerboardCutRead

open SymPlGH.Source

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- A cut of physical tag `4`, the white leaf petal, is no bigon. -/
theorem kind_ne_one_of_tag4 (tag : C.physicalTag = 4) : C.kind ≠ 1 := by
  intro hk
  change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 4 at tag
  rw [hk] at tag
  cases h : C.colour.faceColour C.dart <;> simp [checkerboardPhysicalMoveKind, h] at tag

end SymPlGH.Record.FieldedCheckerboardCutRead

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

section Schedule

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **At a white petal whose hub has degree two, the cut leaves no dart** (for Lemma 14.13): the four darts of the
petal are closed under the rotation and the pairing, so they are all the darts of the connected live map, and the
vertex cut erases them. -/
theorem liveMapAt_succ_count_whitePetalTerminal (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 4)
    (hub : (liveMapAt shoreBit x clock).face ((liveMapAt shoreBit x clock).rot cut.dart.val) =
      (liveMapAt shoreBit x clock).pair cut.dart.val) :
    (liveMapAt shoreBit x (clock + 1)).count = 0 := by
  have w := liveMapAt_whitePetalAt shoreBit x clock active cut tag
  have col := liveMapAt_coloured shoreBit x clock active cut
  obtain ⟨count, rot, pair⟩ := liveMapAt_current shoreBit x clock active cut
  have step := liveMapAt_succ_vertex shoreBit x clock active cut (cut.kind_ne_one_of_tag4 tag)
  rw [step.count]
  set M := liveMapAt shoreBit x clock with hM
  set dd := cut.dart.val with hdd
  have hub2 : M.rot (M.rot (M.pair dd)) = M.pair dd := w.hub_two_iff.mp hub
  have dlt : dd < M.count := w.lt
  have rlt := col.rotLt dd dlt
  -- the four darts of the petal are closed under the rotation and the pairing
  have fold : M.rot (M.pair dd) = M.pair (M.rot dd) := w.fold
  have re : M.rot (M.pair (M.rot dd)) = M.pair dd := by
    rw [← fold]
    exact hub2
  have closed : ∀ i, i ∈ M.vertexErased dd → M.rot i ∈ M.vertexErased dd ∧ M.pair i ∈ M.vertexErased dd := by
    intro i hi
    simp only [LiveMap.vertexErased, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨Or.inl w.rotRot, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr fold)), Or.inl (col.pairPair _ dlt)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl re)), Or.inr (Or.inl (col.pairPair _ rlt))⟩
  -- so they are all the darts of the connected map of the cut read
  let S : Finset (Fin cut.current.dartCount) := Finset.univ.filter fun i => i.val ∈ M.vertexErased dd
  have hS : ∀ i ∈ S, cut.current.rotation i ∈ S ∧ cut.current.pairing i ∈ S := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← rot i, ← pair i]
    exact closed _ hi
  have start : cut.dart ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, LiveMap.vertexErased, List.mem_cons]
    exact Or.inl rfl
  have all : ∀ t : Fin cut.current.dartCount, t ∈ S := fun t =>
    MapCode.reachableFrom_subset _ S hS cut.dart start (cut.plane.2.2.1 cut.dart t)
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  intro k hk
  rw [mem_dartCrosswalk] at hk
  obtain ⟨klt, kn⟩ := hk
  have := all ⟨k, by rw [← count]; exact klt⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact kn this

end Schedule

/-! ## The core of tag 4 at the route -/

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CoreProg
open scoped BigOperators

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

/-- **The decoder of every vacuum is typed at the typing of the route** (for Lemma 14.13): the hypothesis
`decTyped` of the move of tag 4, at a folded extraction with the vacuum decoders and the vacuum letters of the table
(`routeTypingAt_vacDec`, the decoders being further labels of the route). -/
theorem routeTyping_decTyped {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hXd : Xf.vacDecoder = (routeTableInputs X).foldVacDecoder)
    (hXf : Xf.vacLetter = (routeTableInputs X).foldVacLetter) :
    ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne (Xf.vacDecoder ω) = false →
      (([] : Word), [(Xf.vacLetter ω, true), ((routeTable X (routeTyping X)).L.strand s', false)]) ∈
          (routeTyping X).types (Xf.vacDecoder ω) ∧
        (Xf.vacDecoder ω ∈ (routeTable X (routeTyping X)).oldLabels ∨ Xf.vacDecoder ω ∈ (routeTyping X).extraLabels) :=
  fun _ _ hω => routeTypingAt_vacDec X (routeTyping X) (routeTyping₀ X) (routeKeyData X (routeTyping₀ X)).extraLabels
    (routeRail X) routeStripShape (routeRail_bankLetter X) rfl
    (fun _ _ hd => List.mem_append_left _ (List.mem_append_right _ (mem_decoderLabels hd))) Xf hXd hXf hω

open scoped Classical in
/-- **A core step keeps the invariant at the route** (for Lemma 14.13): from a state good at a clock, a state after
the core that is route-typed, carries the anchor of the route, grows the state as `MoveGrowth` asks, keeps one nesting
entry per port, names no white leg of the live map after the cut, writes that live map as a shape with detached nodes,
and whose numbers are below every bound at least `5` and the labels of the invariant above which its coupon labels, two
to its word program, its names and its ports lie, is good after the core; its value times the value of its ledger is
that of the state when the scalar multiplying the value of the state is the one multiplying its ledger. -/
theorem routeGood_of_core (val : ScalarLedger G kG →* (routeLetters X).K.K) {Λ c : ℕ}
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    (active : clock < (trace D x).length) {s u : DirectState MacroState G kG}
    (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (typed : u.1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (anchored : RouteAnchor X u.1)
    (growth : MoveGrowth (routeTable X (routeTyping X)) c (inputMeasure (fun x => dartShore x) x) s u)
    (nested : u.1.nesting.length ≤ (portList u.1.1.2.2).length)
    (whiteLegs : ∀ i < (liveMapAt (fun x => dartShore x) x (clock + 1)).count,
      (liveMapAt (fun x => dartShore x) x (clock + 1)).black i = false →
        legName ((liveMapAt (fun x => dartShore x) x (clock + 1)).name i) ∉ u.1.1.ribbonNames)
    {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {detached' : List (List ℕ)} {physical' old' : List MacroVertex}
    (shape' : Shape (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x (clock + 1)) u.1 hostIn' legs' detached' physical' old')
    (num : ∀ B, 5 ≤ B → Λ ≤ B → s.1.NumbersBelow B → (∀ v ∈ u.1.1.2.2, ∀ l, v.1 = .inl l → l ≤ B) →
      (∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ B) → 2 ^ u.1.1.1.length ≤ B → u.1.nameBound ≤ B →
        (u.1.1.2.2.map fun v => v.2.length).sum ≤ B → u.1.NumbersBelow B)
    {sc : (routeLetters X).K.K}
    (value : macroDenote (routeTable X (routeTyping X)).alphabet s.1.1 =
      sc * macroDenote (routeTable X (routeTyping X)).alphabet u.1.1)
    (ledger : val u.2 = val s.2 * sc) :
    ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c (fun x => dartShore x)
        design x clock u ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1)) u.1 ∧
      val s.2 * stateDenote (routeTable X (routeTyping X)).alphabet s.1 =
        val u.2 * stateDenote (routeTable X (routeTyping X)).alphabet u.1 := by
  have hclock : 2 * clock < 2 * (trace D x).length := by omega
  obtain ⟨B, hB⟩ : ∃ B, B = (routeTable X (routeTyping X)).numberMax Λ c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) := ⟨_, rfl⟩
  have hpow : 2 ^ stateMeasure u ≤ B := by
    rw [hB]
    exact (good.bounds.step growth hclock).pow_measure_le_numberMax
  have hcount : u.1.1.1.length + (u.1.1.2.2.map fun v => v.2.length).sum ≤ u.1.objectCount := by
    unfold MacroState.objectCount
    omega
  have hobj : u.1.objectCount ≤ stateMeasure u := Nat.le_add_right _ _
  have hlt' := Nat.lt_two_pow_self (n := stateMeasure u)
  have hP : 2 ^ u.1.1.1.length ≤ B := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpow
  have hports : (u.1.1.2.2.map fun v => v.2.length).sum ≤ B := by
    omega
  have hnames : u.1.nameBound ≤ B := by
    rw [hB]
    exact (good.bounds.lt_numberMax_succ hclock growth.names).le
  have h5 : 5 ≤ B := by
    have e1 : 5 ≤ 11 ^ (2 * clock + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * clock + 1)).trans' (by norm_num)
    have e2 := Nat.le_mul_of_pos_left (11 ^ (2 * clock + 1))
      (by omega : 0 < (design.seed.run x).1.nameBound + 1 + c * (routeTable X (routeTyping X)).countBase c
        (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x) ^ 2)
    rw [hB]
    unfold ReplayTable.numberMax
    exact e1.trans (e2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hΛB : Λ ≤ B := by
    rw [hB]
    unfold ReplayTable.numberMax
    exact Nat.le_add_left _ _
  -- the coupon labels after the core are labels of the record: the state after it is a shape with detached nodes
  have noPass' : ∀ v ∈ physical', v.1 ≠ .inl (routeTable X (routeTyping X)).hostPass := fun v hv =>
    anchored.noHostPass v (shape'.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hinl : ∀ v ∈ u.1.1.2.2, ∀ l, v.1 = .inl l → l ≤ B := fun v hv l hl =>
    (hrec l (shape'.inl_mem_recordLabels noPass' v hv l hl)).trans hΛB
  have nB : s.1.NumbersBelow B := by
    rw [hB]
    exact good.numbers.mono (ReplayTable.numberMax_mono (by omega : 2 * clock ≤ 2 * clock + 1))
  have numbers := num B h5 hΛB nB hinl (fun l hl => (hrec l hl).trans hΛB) hP hnames hports
  rw [hB] at numbers
  refine ⟨ReplayGood.coreHalf good active typed anchored growth numbers nested whiteLegs, ⟨_, _, _, _, _, shape'⟩, ?_⟩
  unfold stateDenote
  rw [ledger, value]
  ring

open scoped Classical in
/-- **The core of the move of tag 4 keeps the invariant at the route** (for Lemma 14.13): from a
state good at a clock that writes the live map, at a row whose cut has tag 4, the white petal move
of the row gives a state good after the core that writes the live map after the cut, and the value of the state times
the value of its ledger is that of the state after the core, when the tables and the ledgers are those of a folded
extraction whose fusion is route-typed, whose vacua are not of list `1` and are typed at their currents only and whose
vacuum decoders are typed, the constant of the invariant is at least the growth constants of the white petal and of the
digon, and the labels of the invariant are above the labels of the record and the currents of the vacua. -/
theorem routeGood_tag4Core (tab : FuseTables) (lt : ScaleLedgers G kG)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (htab : tab.Correct (routeTable X (routeTyping X)) Xf) (hlt : lt.Correct Xf val)
    {Cx Cq : ℕ} (hX : Xf.FactorsRep val Cx)
    (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (FR : Xf.FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [(Xf.vacLetter ω, true)]))
    (decTyped : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne (Xf.vacDecoder ω) = false →
      (([] : Word), [(Xf.vacLetter ω, true), ((routeTable X (routeTyping X)).L.strand s', false)]) ∈
          (routeTyping X).types (Xf.vacDecoder ω) ∧
        (Xf.vacDecoder ω ∈ (routeTable X (routeTyping X)).oldLabels ∨ Xf.vacDecoder ω ∈ (routeTyping X).extraLabels))
    {Λ c : ℕ} (hc : tag4GrowthConst Xf.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cx lt.vacBound ≤ c)
    (hc₂ : tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ) (hvl : ∀ M ∈ Xf.vacLetters, M ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 4)
    {s : DirectState MacroState G kG} (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (den : StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x clock) s.1) :
    ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c (fun x => dartShore x)
        design x clock (tag4Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        (tag4Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)).1 ∧
      val s.2 * stateDenote (routeTable X (routeTyping X)).alphabet s.1 =
        val (tag4Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)).2 *
          stateDenote (routeTable X (routeTyping X)).alphabet
            (tag4Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)).1 := by
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  set u := tag4Core (routeTable X (routeTyping X)) tab lt s step with hu
  have : CharZero (routeLetters X).K.K := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  -- the live map, its cut and the white petal
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have col' : M'.Coloured := liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  have sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i :=
    liveMapAt_shored x (clock + 1)
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have mv : M.WhitePetalAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_whitePetalAt _ x clock active cut tag
  have cutStep : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair := by
    rw [hd]
    exact liveMapAt_succ_vertex _ x clock active cut (cut.kind_ne_one_of_tag4 tag)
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
  have P := routeTyping_physicalOne X
  have vacPorts : ∀ v ∈ old, (routeTable X (routeTyping X)).VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]) :=
    fun v hv => good.anchored.vacPorts v (oldIn v hv)
  have cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord (routeTable X (routeTyping X)).oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord (routeTable X (routeTyping X)).oldLetters (s.1.1.1.word w) :=
    fun v hv => good.anchored.cupsOld v (oldIn v hv)
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) →
      (routeTable X (routeTyping X)).MatesOn W := fun W h => (routeTable X (routeTyping X)).matesOn_old W h
  have hn : M.count ≤ inputMeasure (fun x => dartShore x) x :=
    (liveMapAt_count_le _ x clock active.le).trans (Nat.le_add_left _ _)
  have heq := tag4Core_eq (lt := lt) (tab := tab) Xf val htab hlt s hM W hcn mv
  -- the labels of the route after the core: the carrying of the labels by the white petal, and at a hub of degree
  -- two the labels carried by the black leaf petal at the corner `rot d` of the leaf
  have labels : (routeTable X (routeTyping X)).RouteLabels (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) u.1 :=
    tag4RouteLabels_of_eq (routeTable X (routeTyping X)) lt (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) Xf val
      (design.seed.run x).1 M M' s step hostIn legs physical old shape col sh noPass mv col' cutStep P FR good.typed
      vacOne vacTypes vacPorts cupsOld
      (fun _ n k j => (routeTable X (routeTyping X)).letterSrcAt_transportLabel _ n k j)
      (fun l hl _ n k j => (routeTable X (routeTyping X)).letterSrcAt_old hl n k j) (route_fuse_joins X Xf)
      (route_fuse_starts X Xf)
      (fun v hv r hr => tablesOnce_of_shaped (routeTable X (routeTyping X))
        (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
          (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne good.typed.2.2.2
        (routeCoreNodup X (routeTyping X)) v (oldIn v hv) r hr)
      (fun hub _ _ _ W' hs => by
        obtain ⟨cl, co⟩ := (routeTable X (routeTyping X)).tag2State_carriesOwners (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (design.seed.run x).1 M s.1 hostIn legs physical old _ _ _ shape W' (M.rot (stepDart step))
          (mv.terminal col (mv.hub_two_iff.mp hub)).1 mates
        exact ReplayTable.RouteLabels.of_carriesOn cl co hs)
      u (tag4CoreScale (routeTable X (routeTyping X)) Xf s step)
      (fun W' => tag4Core_eq (lt := lt) (tab := tab) Xf val htab hlt s hM W' hcn mv) good.anchored.labels
  have hvl' : ∀ B, Λ ≤ B → ∀ M ∈ Xf.vacLetters, M ≤ B := fun B h M hM => (hvl M hM).trans h
  by_cases hub : M.face (M.rot (stepDart step)) = M.pair (stepDart step)
  · -- the hub has degree two: the digon of tag 2 at the corner `rot d` of the leaf
    have hub2 : M.rot (M.rot (M.pair (stepDart step))) = M.pair (stepDart step) := mv.hub_two_iff.mp hub
    obtain ⟨bl, -, -, hcw⟩ := mv.terminal col hub2
    have z : M'.count = 0 := by
      have h' : M.face (M.rot cut.dart.val) = M.pair cut.dart.val := by
        rw [← hd]
        exact hub
      exact liveMapAt_succ_count_whitePetalTerminal _ x clock active cut tag h'
    have cut2 : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (M.rot (stepDart step))))
        (fun o => M.vertexSplice (M.rot (stepDart step)) (M.rot o)) M.pair :=
      ⟨by rw [hcw]; exact cutStep.count, fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega),
        fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega)⟩
    have rr : M.rot (M.rot (M.face (M.rot (stepDart step)))) = M.face (M.rot (stepDart step)) := by
      rw [hub]
      exact hub2
    obtain ⟨e₁, e₂, e₃⟩ := heq.2 hub
    have ecore : u.1 = (routeTable X (routeTyping X)).tag2State M hostIn legs root stem fringe
        (M.rot (stepDart step)) s.1 := by
      rw [hu, e₁]
    obtain ⟨hostIn', legs', detached', physical', old', shape'⟩ :=
      Shape.tag2State_next_of (routeTable X (routeTyping X)) (design.seed.run x).1 M M' s.1 hostIn legs
        physical old shape W (M.rot (stepDart step)) bl cut2 (fun _ => z) (fun h => absurd rr h)
    have v := (routeTable X (routeTyping X)).tag2State_value M s.1 hostIn legs physical old root stem fringe W
      (M.rot (stepDart step)) bl mates
    have ty := (routeTable X (routeTyping X)).tag2State_routeTyped (routeTyping X) P M s.1 hostIn legs physical old
      root stem fringe W (M.rot (stepDart step)) bl mates good.typed
    -- the growth of the digon, at the data written after it
    have hb : ∀ x ∈ s.1.1.2.1.map Prod.fst, x < s.1.freshBase := fun _ hx => s.1.drawingName_lt_freshBase hx
    have growth := (ReplayTable.Shape.tag2_moveGrowth_of_written (routeTable X (routeTyping X)) (design.seed.run x).1
      M M' s u hostIn legs physical old shape bl cut2 (fun _ => z) W (fun h => absurd rr h)
      (fun _ => (routeTable X (routeTyping X)).tag2WriteDigon_written M M' s.1.1 hostIn legs physical old root stem
        fringe W (M.rot (stepDart step)) bl rr s.1.freshBase hb mates oldNP cut2 z)
      val inj hqr hn ecore (by rw [hu, e₂, e₃])).mono hc₂
    -- the anchor after the core
    obtain ⟨σ, split, ext⟩ := (routeTable X (routeTyping X)).tag2State_split M s.1 hostIn legs physical old root stem
      fringe W (M.rot (stepDart step)) bl oldNP shape.oldPorts oldIn
    rw [← ecore] at split ext
    obtain ⟨a₁, a₂, a₃, a₄⟩ := (routeTable X (routeTyping X)).anchorNodes_renamed shape.wellFormed split ext
      good.anchored.noHostPass good.anchored.avoid good.anchored.vacPorts good.anchored.cupsOld
    have anchored : RouteAnchor X u.1 := ⟨labels, a₁, a₂, a₃, a₄, by
      rw [ecore]
      exact (routeTable X (routeTyping X)).tag2State_leafHistory (design.seed.run x).1 M s.1 hostIn legs physical old
        root stem fringe shape W (M.rot (stepDart step)) bl mates good.anchored.leaves⟩
    have whiteLegs : ∀ i < M'.count, M'.black i = false → legName (M'.name i) ∉ u.1.1.ribbonNames := by
      rw [ecore]
      exact (routeTable X (routeTyping X)).tag2State_whiteLegs M M' s.1 hostIn legs W bl cut2 good.whiteLegs
    have nested : u.1.nesting.length ≤ (portList u.1.1.2.2).length := by
      rw [ecore]
      unfold ReplayTable.tag2State
      split_ifs
      all_goals exact MacroState.afterMove_nested _ _ _
    rw [← ecore] at shape' ty
    refine routeGood_of_core X val hrec active good ty anchored growth nested whiteLegs shape'
      (fun B h5 hΛB nB hinl hrec' hP hnames hports => ?_) (sc := tag4CoreScale (routeTable X (routeTyping X)) Xf s step)
      (by rw [ecore, e₃]; exact v.1) e₂
    have shape'' := shape'
    rw [ecore] at shape'' hinl hP hnames hports ⊢
    exact nB.tag2State h5 shape.wellFormed shape'' hinl hrec' hP hnames hports
  · -- the hub has degree at least four: the move of the white petal
    have fuses := ReplayTable.Shape.tag4Fuses (routeTable X (routeTyping X)) Xf (design.seed.run x).1 M M' s.1 hostIn
      legs physical old shape mv hub P good.typed vacOne vacTypes vacPorts cupsOld col' cutStep W F
    obtain ⟨e₁, e₂, e₃⟩ := heq.1 hub fuses
    have ecore : u.1 = (routeTable X (routeTyping X)).tag4State Xf M hostIn legs root stem fringe (stepDart step)
        s.1 := by
      rw [hu, e₁]
    obtain ⟨hostIn', legs', physical', old', shape', ty, v, -⟩ := ReplayTable.Shape.tag4State_nextAt
      (routeTable X (routeTyping X)) Xf (design.seed.run x).1 M M' s.1 hostIn legs physical old shape mv hub P FR
      good.typed vacOne vacTypes vacPorts cupsOld decTyped col' sh' cutStep W F
    have growth := (tag4Core_moveGrowth tab lt Xf val inj htab hlt hX hlt.vac_rep (design.seed.run x).1 M M' s step
      hM hostIn legs physical old shape hcn mv hub col' sh' cutStep P FR good.typed vacOne vacTypes vacPorts cupsOld
      decTyped W F hn).mono hc
    -- the anchor after the core
    obtain ⟨a₁, a₂⟩ := ReplayTable.Shape.tag4State_anchor (routeTable X (routeTyping X)) Xf (design.seed.run x).1 M M'
      s.1 hostIn legs physical old shape mv hub P FR good.typed vacOne vacTypes decTyped col' sh' cutStep W F
      good.anchored.noHostPass ⟨good.anchored.avoid, good.anchored.vacPorts, good.anchored.cupsOld⟩
    rw [← ecore] at a₁ a₂
    have anchored : RouteAnchor X u.1 := ⟨labels, a₁, a₂.avoid, a₂.vacuumPorts, a₂.cupsOld, by
      rw [ecore]
      exact ReplayTable.Shape.tag4State_leafHistory (routeTable X (routeTyping X)) Xf (design.seed.run x).1 M M' s.1
        hostIn legs physical old shape mv hub P FR good.typed vacOne vacTypes vacPorts cupsOld decTyped col' sh' cutStep
        W F good.anchored.leaves⟩
    have whiteLegs : ∀ i < M'.count, M'.black i = false → legName (M'.name i) ∉ u.1.1.ribbonNames := by
      rw [ecore]
      exact (routeTable X (routeTyping X)).tag4State_whiteLegs Xf M M' s.1 hostIn legs W mv
        (fun hb _ e he => (fuses hb).in_names e (List.mem_append_left _ he)) cutStep good.whiteLegs
    have nested : u.1.nesting.length ≤ (portList u.1.1.2.2).length := by
      rw [ecore]
      unfold ReplayTable.tag4State MacroState.afterBorn
      exact Macro.length_nestingOf_le _
    rw [← ecore] at shape' ty
    refine routeGood_of_core X val hrec active good ty anchored growth nested whiteLegs shape'
      (fun B h5 hΛB nB hinl hrec' hP hnames hports => ?_) (sc := tag4CoreScale (routeTable X (routeTyping X)) Xf s step)
      (by rw [ecore, e₃]; exact v) e₂
    have shape'' := shape'
    rw [ecore] at shape'' hinl hP hnames hports ⊢
    exact nB.tag4State h5 Xf shape.wellFormed (hvl' B hΛB) shape'' hinl hrec' hP hnames hports

open scoped Classical in
/-- **The core of tag 4 is a core half at the route** (for Lemma 14.13): by `routeGood_tag4Core`, when
the core of tag 4 of the design runs as `CoreProg.tag4Core` on tables and ledgers of a folded extraction whose fusion
is route-typed, whose vacua are not of list `1` and are typed at their currents only and whose vacuum decoders and
letters are those of the table, the constant of the invariant is at least the growth constants of the move, and the
labels of the invariant are above the labels of the record and the currents of the vacua. -/
theorem routeCoreHalf_tag4 (tab : FuseTables) (lt : ScaleLedgers G kG)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (htab : tab.Correct (routeTable X (routeTyping X)) Xf) (hlt : lt.Correct Xf val)
    {Cx Cq : ℕ} (hX : Xf.FactorsRep val Cx)
    (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (FR : Xf.FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [(Xf.vacLetter ω, true)]))
    (hXd : Xf.vacDecoder = (routeTableInputs X).foldVacDecoder)
    (hXf : Xf.vacLetter = (routeTableInputs X).foldVacLetter)
    {Λ c : ℕ} (hc : tag4GrowthConst Xf.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cx lt.vacBound ≤ c)
    (hc₂ : tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ) (hvl : ∀ M ∈ Xf.vacLetters, M ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 4).run (s, step) = tag4Core (routeTable X (routeTyping X)) tab lt s step) :
    RouteCoreHalf X Λ c design val 4 := by
  intro x clock active cut tag s good den
  rw [hcore]
  exact routeGood_tag4Core X tab lt val inj htab hlt hX hqr FR vacOne vacTypes (routeTyping_decTyped X hXd hXf) hc hc₂
    hrec hvl active cut tag
    good den

end Route

end SymPlGH.Record.Direct
