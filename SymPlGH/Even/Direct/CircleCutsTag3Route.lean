module

public import SymPlGH.Even.Direct.CircleCutsTag3
public import SymPlGH.Even.Direct.Route.RouteTag3
public import SymPlGH.Even.Direct.Route.RouteCircleCuts
public import SymPlGH.Even.Direct.FuseConnStmts
public import SymPlGH.Even.Direct.Tag3.Tag3Disk
public import SymPlGH.Even.Direct.Replay.ReplayFits

/-!
# The circle cuts of the core of tag 3 at the route

Theorem 14.10 and Lemmas 14.20 and 14.23.

The core of tag 3 adds at most two circle cuts per strand start of the state, four, and `gatherPoly` of the interior of
the chord the clearing reads (`ReplayTable.Shape.tag3State_circle`). At a state good at a clock the strand starts are
at most the bound on the measure of the run (`ReplayTable.measureMax`), and the ports, the nodes and the internal
ribbons of the interior are at most `403` times the quantity the counts of the run raise to powers
(`ReplayTable.countBase`, `ReplayTable.Shape.tag3Interior_le`). So the core of tag 3 adds at most
`ReplayTable.tag3CircleBound` circle cuts at the route (`routeCircleHalf_tag3`), a bound polynomial in the size of the
input (`polynomiallyBounded_tag3CircleBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped BigOperators

/-! ## The bound -/

section Bound

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The bound on `gatherPoly` of an interior whose ports, nodes and internal ribbons are at most `A`. -/
def gatherPolyMax (A : ℕ) : ℕ := (4 * A + 12) * A + 12 * A + 20

/-- **`gatherPoly` is at most `gatherPolyMax`** of a bound on the ports, the nodes and the internal ribbons. -/
theorem gatherPoly_le {O : List MacroVertex} {IO : List ℕ} {A : ℕ}
    (h : (O.flatMap Prod.snd).length + O.length + IO.length ≤ A) : gatherPoly O IO ≤ gatherPolyMax A := by
  unfold gatherPoly gatherPolyMax
  have e : (4 * (O.flatMap Prod.snd).length + 12) * IO.length ≤ (4 * A + 12) * A :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **The bound on the circle cuts the core of tag 3 adds** (Section 14) along a run of `H` half steps from
`s₀`, with the measure `n` of the input: two for each strand start, at most the bound on the measure of the run, four,
and `gatherPolyMax` of `403` times the quantity the counts of the run raise to powers. -/
def ReplayTable.tag3CircleBound (c n H : ℕ) (s₀ : DirectState MacroState G k) : ℕ :=
  2 * T.measureMax c n H s₀ + 4 + gatherPolyMax (403 * T.countBase c n H s₀)

variable {T}

/-- **The bound on the circle cuts the core of tag 3 adds is polynomial** in the size of the input
(Lemma 14.23), when the
measure of the input, the length of the run and the measure of the seed are. -/
theorem polynomiallyBounded_tag3CircleBound {α : Type} (size : α → ℕ) (c : ℕ) (n H : α → ℕ)
    (s₀ : α → DirectState MacroState G k) (hn : PolynomiallyBoundedBy n size) (hH : PolynomiallyBoundedBy H size)
    (hS : PolynomiallyBoundedBy (fun a => stateMeasure (s₀ a)) size) :
    PolynomiallyBoundedBy (fun a => T.tag3CircleBound c (n a) (H a) (s₀ a)) size := by
  have hD : PolynomiallyBoundedBy (fun a => T.decoderNodeCount (s₀ a).1.1) size :=
    hS.mono_output fun a => (decoderNodeCount_le T (s₀ a).1).trans (objectCount_le_measure (s₀ a))
  have hP : PolynomiallyBoundedBy (fun a => T.physNodeCount (s₀ a).1.1) size :=
    hS.mono_output fun a => (physNodeCount_le T (s₀ a).1).trans (objectCount_le_measure (s₀ a))
  have hc := PolynomiallyBoundedBy.const (source := size) c
  have h1 := PolynomiallyBoundedBy.const (source := size) 1
  have h2 := PolynomiallyBoundedBy.const (source := size) 2
  have hLM : PolynomiallyBoundedBy (fun a => T.leafMax (s₀ a) (H a)) size := hD.add (h2.mul hH)
  have hPM : PolynomiallyBoundedBy (fun a => T.physMax c (n a) (s₀ a) (H a)) size :=
    hP.add ((hc.mul hH).mul (((hn.add hD).add (h2.mul hH)).add h1))
  have hA : PolynomiallyBoundedBy (fun a => (s₀ a).1.1.macroSize) size :=
    hS.mono_output fun a => (macroSize_le_objectCount (s₀ a).1).trans (objectCount_le_measure (s₀ a))
  have hMM : PolynomiallyBoundedBy (fun a => T.macroMax c (n a) (s₀ a) (H a)) size :=
    hA.add ((hc.mul hH).mul ((((hn.add hPM).add hLM).add h1).pow 2))
  have hQ : PolynomiallyBoundedBy (fun a => T.countBase c (n a) (H a) (s₀ a)) size :=
    (((hn.add hPM).add hLM).add hMM).add h1
  have hM : PolynomiallyBoundedBy (fun a => T.measureMax c (n a) (H a) (s₀ a)) size :=
    hS.add ((hc.mul hH).mul (hQ.pow 3))
  have hQ' : PolynomiallyBoundedBy (fun a => 403 * T.countBase c (n a) (H a) (s₀ a)) size :=
    (PolynomiallyBoundedBy.const 403).mul hQ
  have hG : PolynomiallyBoundedBy (fun a => gatherPolyMax (403 * T.countBase c (n a) (H a) (s₀ a))) size :=
    (((((PolynomiallyBoundedBy.const 4).mul hQ').add (PolynomiallyBoundedBy.const 12)).mul hQ').add
      ((PolynomiallyBoundedBy.const 12).mul hQ')).add (PolynomiallyBoundedBy.const 20)
  exact ((h2.mul hM).add (PolynomiallyBoundedBy.const 4)).add hG

/-- The ports of a list of nodes, counted node by node. -/
theorem nodeSum_length_flatMap (O : List MacroVertex) :
    nodeSum (fun v => v.2.length) O = (O.flatMap Prod.snd).length := by
  rw [List.length_flatMap]
  rfl

/-- The arithmetic of the size of the interior. -/
theorem tag3Interior_arith {P O I A Q : ℕ} (h1 : P + O + I + 3 ≤ 403 * A) (h2 : A ≤ Q) : P + O + I ≤ 403 * Q := by
  omega

/-- The arithmetic of the circle cuts of the core of tag 3 at the route. -/
theorem tag3Route_arith {a b st g G μ Mm : ℕ} (h1 : a ≤ b + 2 * st + 4 + g) (h2 : g ≤ G) (h3 : st ≤ μ) (h4 : μ ≤ Mm) :
    a ≤ b + (2 * Mm + 4 + G) := by
  omega

end Bound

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

local notation "Tb" => routeTable X (routeTyping X)

/-- **The core of tag 3 adds at most `tag3CircleBound` circle cuts at the route** (Theorem 14.10 and
Lemmas 14.20 and 14.23): when the core of tag 3 of the design runs as `CoreProg.tag3Core` on tables
and ledgers of a folded
extraction whose fusion is route-typed and whose vacua are not of list `1` and are typed at their currents only, and
the owner recipes of every good state that writes the live map at a row of tag 3 continue every letter at most once.
The transport of the route continues the letters it copies, its vacua and old labels have no table source, and the
strand correspondence of the fusion holds at the route. -/
theorem routeCircleHalf_tag3 (tab : FuseTables) (lt : ScaleLedgers G kG)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (htab : tab.Correct (routeTable X (routeTyping X)) Xf) (hlt : lt.Correct Xf val)
    (FR : Xf.FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [(Xf.vacLetter ω, true)]))
    {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 3).run (s, step) = tag3Core (routeTable X (routeTyping X)) tab lt s step)
    (once : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = 3 →
      ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
      StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock)
        s.1 →
      ∀ v ∈ s.1.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1.1 (routeCutListOne X) (routeCutTsrc X)) :
    RouteCircleHalf X Λ c design (fun x => (routeTable X (routeTyping X)).tag3CircleBound c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x)) 3 := by
  intro x clock active cut tag s good den
  have hOnce := once x clock active cut tag s good den
  rw [hcore]
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  have : CharZero (routeLetters X).K.K := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  -- the counts of the state, at the half step `2·clock` of the run
  have hh : 2 * clock < 2 * (trace D x).length := by omega
  have b := good.bounds
  have hn : M.count ≤ inputMeasure (fun x => dartShore x) x :=
    (liveMapAt_count_le _ x clock active.le).trans (Nat.le_add_left _ _)
  have hDc : (Tb).decoderNodeCount s.1.1 ≤ (Tb).leafMax (design.seed.run x) (2 * (trace D x).length) := by
    unfold ReplayTable.leafMax
    have := b.leaves
    omega
  have hPc : (Tb).physNodeCount s.1.1 ≤ (Tb).physMax c (inputMeasure (fun x => dartShore x) x) (design.seed.run x)
      (2 * (trace D x).length) := by
    unfold ReplayTable.physMax
    refine b.phys.trans (Nat.add_le_add_left ?_ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hh.le) (by omega)
  have hAc : s.1.1.macroSize ≤ (Tb).macroMax c (inputMeasure (fun x => dartShore x) x) (design.seed.run x)
      (2 * (trace D x).length) := by
    unfold ReplayTable.macroMax
    exact b.macroSize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh.le)) _)
  have hQ : M.count + (Tb).physNodeCount s.1.1 + (Tb).decoderNodeCount s.1.1 + s.1.1.macroSize + 1 ≤
      (Tb).countBase c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x) := by
    unfold ReplayTable.countBase
    omega
  have hμ : stateMeasure s ≤ (Tb).measureMax c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length)
      (design.seed.run x) := by
    unfold ReplayTable.measureMax
    exact b.size.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh.le)) _)
  have hstr : s.1.strands.length ≤ stateMeasure s := by
    refine le_trans ?_ (objectCount_le_measure s)
    unfold MacroState.objectCount
    omega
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
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl (Tb).hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, rf, f₁, f₂, f₃, f₄⟩ := shape.writtenFaces Tb col sh noPass
  have F : StemFaces Tb M s.1.1 old stem fringe rf := ⟨f₁, f₂, f₃, f₄⟩
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have oldIn : ∀ v ∈ old, v ∈ s.1.1.2.2 := fun v hv => shape.nodes.symm.subset (List.mem_append_right _ hv)
  have P := routeTyping_physicalOne X
  have vacPorts : ∀ v ∈ old, (Tb).VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]) :=
    fun v hv => good.anchored.vacPorts v (oldIn v hv)
  have cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord (Tb).oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord (Tb).oldLetters (s.1.1.1.word w) :=
    fun v hv => good.anchored.cupsOld v (oldIn v hv)
  -- the core is the move at the drawing data read off the state and the row
  have A := readDataTab_agree hM W hcn
  obtain ⟨hu, -⟩ := tag3P_shape_run tab lt Xf val htab hlt (design.seed.run x).1 M s hostIn legs physical old shape col
    sh bg P good.typed vacOne vacTypes vacPorts cupsOld W F _ A
  have ecore : (tag3Core Tb tab lt s step).1 =
      (Tb).tag3State Xf M (tabHostIn (readDataTab (ofTable Tb) s.1.1.2.2 step))
      (tabLegs (readDataTab (ofTable Tb) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable Tb) s.1.1.2.2 step))
      (tabStem (readDataTab (ofTable Tb) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable Tb) s.1.1.2.2 step))
      (stepDart step) s.1 := by
    unfold tag3Core
    rw [t3Ctx_readMap hM W hcn bg, hu]
  have hnext := tag3Core_next tab lt Xf val htab hlt (design.seed.run x).1 M M' s step hM
    hostIn legs physical old shape hcn col sh bg col' sh' cutStep P FR good.typed vacOne vacTypes vacPorts cupsOld W F
  obtain ⟨hostIn', legs', physical', old', -, -, shape', -⟩ := hnext
  rw [circleCount_eq_nodeCutSum _ _ _ shape'.wellFormed.recipes, circleCount_eq_nodeCutSum _ _ _
    shape.wellFormed.recipes, ecore]
  -- the circle cuts of the move and the size of the interior, at the drawing data of the table
  have hcirc := ReplayTable.Shape.tag3State_circle (routeCutListOne X) (routeCutTsrc X) (routeCutRail X) Xf
    (design.seed.run x).1 M M' s.1 _ _ physical old (shape.of_agree col A.hostIn A.legs) col sh bg col' sh' cutStep P
    good.typed vacOne vacTypes vacPorts cupsOld (W.of_agree A) (F.of_agree A.stem A.fringe) (route_transport_continues X)
    (fun s' ω hω j => (Tb).letterSrcAt_old ((Tb).vacuaOld s' ω hω) 0 1 j)
    (fun l hl _ n k j => (Tb).letterSrcAt_old hl n k j)
    (route_fuse_joins X Xf) (route_fuse_starts X Xf) (fun v hv r hr => hOnce v (oldIn v hv) r hr) good.anchored.labels
  have hint := ReplayTable.Shape.tag3Interior_le Tb Xf (design.seed.run x).1 M s.1 _ _ physical old
    (shape.of_agree col A.hostIn A.legs) col sh bg P FR good.typed vacOne vacTypes vacPorts cupsOld (W.of_agree A)
    (F.of_agree A.stem A.fringe)
  -- the interior
  rw [nodeSum_length_flatMap] at hint
  have hG := gatherPoly_le (tag3Interior_arith hint hQ)
  show _ ≤ _ + (2 * (Tb).measureMax c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length)
    (design.seed.run x) + 4 + gatherPolyMax (403 * (Tb).countBase c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x)))
  exact tag3Route_arith hcirc hG hstr hμ

end Route

end SymPlGH.Record.Direct
