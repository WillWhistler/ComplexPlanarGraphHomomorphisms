module

public import SymPlGH.Even.Direct.Route.RoutePrefixMoves
public import SymPlGH.Even.Direct.Tag3.Tag3Numbers
public import SymPlGH.Even.Direct.Tag3.Tag3Anchor
public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesB
public import SymPlGH.Even.Direct.Degree.DegreeTwoState
public import SymPlGH.Even.Direct.Core.CoreTag3Labels
public import SymPlGH.Even.Direct.FuseConnRoute
public import SymPlGH.Even.Direct.TerminalRange
public import SymPlGH.Even.Direct.Core.CoreTag3Leaves

/-!
# The core of the move of tag 3 keeps the invariant of the route

Theorem 14.10 and Lemmas 14.23 and 14.37.

The selected dart of a cut of tag 3 is a white bigon of the live map (`liveMapAt_whiteBigonAt`): its face has two
darts, it is white, and the two opposite black faces are distinct. No ribbon after the move of tag 3 carries the leg
name of a white dart of the live map after the cut, since its ribbons are ribbons of the state or have names `≡ 2 mod 3`
(`ReplayTable.tag3State_whiteLegs`).

At the route, from a state good at a clock whose cut has tag 3 (the white bigon move,
Theorem 14.10), the core of the move
gives a state good after the core (`routeGood_tag3Core`): it is route-typed, grows the state as
Lemma 14.23 asks and writes
the live map after the cut (`CoreProg.tag3Core_moveGrowth`, `CoreProg.tag3Core_next`); the value of the state times the
value of its ledger is that of the state after the core, since the scale of the gather and `q⁻¹` enter the value and
the ledger alike (`CoreProg.tag3Core_value`, `CoreProg.tag3Core_ledger`); it carries the four node clauses of the
anchor (`CoreProg.tag3Core_anchor`) and the labels of the route (`CoreProg.tag3Core_routeLabels`, with the transport
of the route continuing the letters it copies and the tables of a route-typed state read once). The core is the move
at the drawing data read off the state and the row (`CoreProg.tag3P_shape_run`), so the numbers of the state after it
are below the bound of the half step `2·clock + 1` (`MacroState.NumbersBelow.tag3State`): its coupon labels are labels
of the record, its written data being those of a shape with no host passage (`Shape.writtenData`), the labels `Λ` of the
invariant bound the labels of the record and the currents of the vacua, two to its word program and its ports are at
most its measure, and its names are bounded by its growth (`ReplayBounds.lt_numberMax_succ`). So the core of tag 3 is
a core half at the route (`routeCoreHalf_tag3`).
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

/-- **The selected dart of a cut of tag 3 is a white bigon** (Theorems 14.10 and 42.1): its face has
two darts, it is white,
and the two opposite black faces are distinct. -/
theorem liveMapAt_whiteBigonAt (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 3) :
    (liveMapAt shoreBit x clock).WhiteBigonAt cut.dart.val := by
  obtain ⟨count, rot, pair⟩ := liveMapAt_current shoreBit x clock active cut
  have phys := cut.physical
  rw [tag] at phys
  simp only [PermutationSystem.PhysicalMoveAt, ↓reduceIte, Fin.reduceEq] at phys
  obtain ⟨⟨two, _, apart⟩, colour⟩ := phys
  set M := liveMapAt shoreBit x clock with hM
  have black := liveMapAt_black shoreBit x clock active cut cut.dart
  have faceEq : ∀ a : Fin cut.current.dartCount, M.face a.val =
      ((cut.current.componentPermutationSystem cut.plane.1).left *
        (cut.current.componentPermutationSystem cut.plane.1).right) a := by
    intro a
    simp only [MapCode.componentPermutationSystem, Equiv.Perm.mul_apply, MapCode.pairingPermutation_apply,
      MapCode.rotationPermutation_apply, LiveMap.face]
    rw [pair a, rot]
  set φ := (cut.current.componentPermutationSystem cut.plane.1).left *
    (cut.current.componentPermutationSystem cut.plane.1).right with hφ
  have iter : ∀ (n : ℕ) (a : Fin cut.current.dartCount), M.face^[n] a.val = ((φ ^ n) a).val := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
        intro a
        rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply, faceEq]
  have pairEq : ∀ a : Fin cut.current.dartCount, M.pair a.val =
      ((cut.current.componentPermutationSystem cut.plane.1).right a).val := by
    intro a
    simp only [MapCode.componentPermutationSystem, MapCode.pairingPermutation_apply]
    exact pair a
  have lt : cut.dart.val < M.count := by rw [count]; exact cut.dart.isLt
  refine ⟨lt, by rw [black]; exact colour, ?_, fun n => ⟨fun e => apart ?_, fun e => apart ?_⟩⟩
  · rw [faceEq cut.dart, show ((φ cut.dart).val) = ((φ cut.dart : Fin _)).val from rfl, faceEq (φ cut.dart)]
    exact congrArg Fin.val two.second_to_first
  · refine ⟨n, ?_⟩
    simp only [zpow_natCast]
    apply Fin.ext
    rw [← iter, ← pairEq, ← pairEq, ← faceEq]
    exact e
  · refine Equiv.Perm.SameCycle.symm ⟨n, ?_⟩
    simp only [zpow_natCast]
    apply Fin.ext
    rw [← iter, ← pairEq, ← pairEq, ← faceEq]
    exact e

end Schedule

/-! ## The white legs after the move -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **No ribbon after the move of tag 3 carries the leg name of a white dart of the live map after
the cut** (Section 14): its ribbons are ribbons of the state or have names `≡ 2 mod 3`, and the
white darts after the cut are white
darts before it. -/
theorem tag3State_whiteLegs (X : T.FoldedExtraction) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (bg : M.WhiteBigonAt d)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false →
      legName (M'.name i) ∉ (T.tag3State X M hostIn legs root stem fringe d s).1.ribbonNames :=
  cut.whiteLegs white (T.tag3State_ribbons X M s hostIn legs W bg)

end ReplayTable

/-! ## The core of tag 3 at the route -/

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
/-- **The core of the move of tag 3 keeps the invariant at the route** (for Lemma 14.13): from a
state good at a clock that writes the live map, at a row whose cut has tag 3, the white bigon move
of the row gives a state good after the core that writes the live map after the cut, and the value of the state times
the value of its ledger is that of the state after the core, when the tables and the ledgers are those of a folded
extraction whose fusion is route-typed and whose vacua are not of list `1` and are typed at their currents only, the
constant of the invariant is at least the growth constant of the move, and the labels of the invariant are above the
labels of the record and the currents of the vacua. -/
theorem routeGood_tag3Core (tab : FuseTables) (lt : ScaleLedgers G kG)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (htab : tab.Correct (routeTable X (routeTyping X)) Xf) (hlt : lt.Correct Xf val)
    {Cx Cq : ℕ} (hX : Xf.FactorsRep val Cx)
    (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (FR : Xf.FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [(Xf.vacLetter ω, true)]))
    {Λ c : ℕ} (hc : tag3GrowthConst Xf.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cx Cq ≤ c)
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ) (hvl : ∀ M ∈ Xf.vacLetters, M ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 3)
    {s : DirectState MacroState G kG} (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (den : StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x clock) s.1) :
    ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c (fun x => dartShore x)
        design x clock (tag3Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        (tag3Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)).1 ∧
      val s.2 * stateDenote (routeTable X (routeTyping X)).alphabet s.1 =
        val (tag3Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)).2 *
          stateDenote (routeTable X (routeTyping X)).alphabet
            (tag3Core (routeTable X (routeTyping X)) tab lt s ((trace D x).get ⟨clock, active⟩)).1 := by
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  set u := tag3Core (routeTable X (routeTyping X)) tab lt s step with hu
  have : CharZero (routeLetters X).K.K := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  -- the live map, its cut and the bigon
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have col' : M'.Coloured := liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  have sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i :=
    liveMapAt_shored x (clock + 1)
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have bg : M.WhiteBigonAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_whiteBigonAt _ x clock active cut tag
  have cutStep : M.CutStep M' (dartCrosswalk M.count (M.bigonErased (stepDart step)))
      (fun o => M.bigonSplice (stepDart step) (M.rot o)) M.pair := by
    rw [hd]
    exact liveMapAt_succ_bigon _ x clock active cut (cut.bigon_kind (Or.inr tag))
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
  have P := routeTyping_physicalOne X
  have vacPorts : ∀ v ∈ old, (routeTable X (routeTyping X)).VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]) :=
    fun v hv => good.anchored.vacPorts v (oldIn v hv)
  have cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord (routeTable X (routeTyping X)).oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord (routeTable X (routeTyping X)).oldLetters (s.1.1.1.word w) :=
    fun v hv => good.anchored.cupsOld v (oldIn v hv)
  -- the move at the row is the move at the drawing data read off the state and the row
  have A := readDataTab_agree hM W hcn
  obtain ⟨hI, lg, rt, st, fr, W', ecore⟩ : ∃ hI lg rt st fr,
      WrittenData (routeTable X (routeTyping X)) M s.1.1 hI lg physical old rt st fr ∧
        u.1 = (routeTable X (routeTyping X)).tag3State Xf M hI lg rt st fr (stepDart step) s.1 :=
    ⟨_, _, _, _, _, W.of_agree A, by
      rw [hu]
      unfold tag3Core
      rw [t3Ctx_readMap hM W hcn bg]
      exact (tag3P_shape_run tab lt Xf val htab hlt (design.seed.run x).1 M s hostIn legs physical old shape col sh
        bg P good.typed vacOne vacTypes vacPorts cupsOld W F _ A).1⟩
  -- the state after the core: a route-typed shape of the live map after the cut, of bounded growth
  obtain ⟨hostIn', legs', physical', old', value, -, shape', typed⟩ := tag3Core_next tab lt Xf val htab hlt
    (design.seed.run x).1 M M' s step hM hostIn legs physical old shape hcn col sh bg col' sh' cutStep P FR good.typed
    vacOne vacTypes vacPorts cupsOld W F
  have ledger := tag3Core_ledger tab lt Xf val htab hlt (design.seed.run x).1 M s step hM hostIn legs physical old
    shape hcn col sh bg P good.typed vacOne vacTypes vacPorts cupsOld W F
  have hn : M.count ≤ inputMeasure (fun x => dartShore x) x :=
    (liveMapAt_count_le _ x clock active.le).trans (Nat.le_add_left _ _)
  have growth := (tag3Core_moveGrowth tab lt Xf val inj htab hlt hX hqr (design.seed.run x).1 M M' s step hM hostIn
    legs physical old shape hcn col sh bg col' sh' cutStep P FR good.typed vacOne vacTypes vacPorts cupsOld W F hn).mono
    hc
  -- the four node clauses of the anchor after the core
  obtain ⟨a₁, a₂, a₃, a₄⟩ := tag3Core_anchor tab lt Xf val htab hlt (design.seed.run x).1 M M' s step hM hostIn legs
    physical old shape hcn col sh bg col' sh' cutStep P FR good.typed vacOne vacTypes W F good.anchored.noHostPass
    good.anchored.avoid good.anchored.vacPorts good.anchored.cupsOld
  -- the labels of the route after the core: the transport continues the letters it copies, the old labels have no
  -- table source, and the owners of a route-typed state continue every letter at most once
  have labels := tag3Core_routeLabels tab lt (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) Xf val htab hlt
    (design.seed.run x).1 M s step hM hostIn legs physical old shape hcn col sh bg P FR good.typed vacOne vacTypes
    vacPorts cupsOld W F (route_transport_continues X)
    (fun l hl _ n k j => (routeTable X (routeTyping X)).letterSrcAt_old hl n k j)
    (fun v hv r hr => tablesOnce_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne good.typed.2.2.2
      (routeCoreNodup X (routeTyping X)) v (oldIn v hv) r hr)
    good.anchored.labels
  have anchored : RouteAnchor X u.1 := ⟨labels, a₁, a₂, a₃, a₄, by
    rw [hu]
    exact CoreProg.tag3Core_leafHistory tab lt Xf val htab hlt (design.seed.run x).1 M s step hM hostIn legs physical
      old shape hcn col sh bg P FR good.typed vacOne vacTypes vacPorts cupsOld W F good.anchored.leaves⟩
  -- no ribbon after the core carries the leg name of a white dart of the live map after the cut
  have whiteLegs : ∀ i < M'.count, M'.black i = false → legName (M'.name i) ∉ u.1.1.ribbonNames := by
    rw [ecore]
    exact (routeTable X (routeTyping X)).tag3State_whiteLegs Xf M M' s.1 hI lg W' bg cutStep good.whiteLegs
  -- one nesting entry per port
  have nested : u.1.nesting.length ≤ (portList u.1.1.2.2).length := by
    rw [ecore, ((routeTable X (routeTyping X)).tag3State_record Xf M s.1 hI lg rt st fr (stepDart step)).2.2]
    exact Macro.length_nestingOf_le _
  -- the numbers after the core, below the bound of the half step `2·clock + 1`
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
  -- the coupon labels after the core are labels of the record: the state after it has written data
  have noPass' : ∀ v ∈ physical', v.1 ≠ .inl (routeTable X (routeTyping X)).hostPass := fun v hv =>
    a₁ v (shape'.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  obtain ⟨root', stem', fringe', W''⟩ := shape'.writtenData col' sh' noPass'
  have hinl : ∀ v ∈ u.1.1.2.2, ∀ l, v.1 = .inl l → l ≤ B := fun v hv l hl =>
    (hrec l (W''.inl_mem_recordLabels shape'.oldNodes v hv l hl)).trans hΛB
  have numbers : u.1.NumbersBelow B := by
    have shape'' := shape'
    rw [ecore] at shape'' hinl hP hnames hports ⊢
    have nB : s.1.NumbersBelow B := by
      rw [hB]
      exact good.numbers.mono (ReplayTable.numberMax_mono (by omega : 2 * clock ≤ 2 * clock + 1))
    exact nB.tag3State h5 Xf shape.wellFormed shape'' hinl (fun l hl => (hrec l hl).trans hΛB)
      (fun M hM => (hvl M hM).trans hΛB) hP hnames hports
  rw [hB] at numbers
  refine ⟨ReplayGood.coreHalf good active typed anchored growth numbers nested whiteLegs, ⟨_, _, _, _, _, shape'⟩, ?_⟩
  unfold stateDenote
  rw [ledger, value]
  ring

open scoped Classical in
/-- **The core of tag 3 is a core half at the route** (for Lemma 14.13): by `routeGood_tag3Core`,
when the core of tag 3 of the design runs as `CoreProg.tag3Core` on tables and ledgers of a folded extraction whose
fusion is route-typed and whose vacua are not of list `1` and are typed at their currents only, the constant of the
invariant is at least the growth constant of the move, and the labels of the invariant are above the labels of the
record and the currents of the vacua. -/
theorem routeCoreHalf_tag3 (tab : FuseTables) (lt : ScaleLedgers G kG)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (htab : tab.Correct (routeTable X (routeTyping X)) Xf) (hlt : lt.Correct Xf val)
    {Cx Cq : ℕ} (hX : Xf.FactorsRep val Cx)
    (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (FR : Xf.FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [(Xf.vacLetter ω, true)]))
    {Λ c : ℕ} (hc : tag3GrowthConst Xf.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cx Cq ≤ c)
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ) (hvl : ∀ M ∈ Xf.vacLetters, M ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 3).run (s, step) = tag3Core (routeTable X (routeTyping X)) tab lt s step) :
    RouteCoreHalf X Λ c design val 3 := by
  intro x clock active cut tag s good den
  rw [hcore]
  exact routeGood_tag3Core X tab lt val inj htab hlt hX hqr FR vacOne vacTypes hc hrec hvl active cut tag good den

end Route

end SymPlGH.Record.Direct
