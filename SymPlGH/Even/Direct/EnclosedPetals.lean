module

public import SymPlGH.Even.Direct.EnclosedTag4
public import SymPlGH.Even.Direct.EnclosedTag3Route
public import SymPlGH.Even.Direct.CircleCutsPetals

/-!
# The enclosed strands of the core of tag 4 at the route

Lemmas 14.9, 14.11, 14.23 and 14.37.

The core of tag 4 at a white petal whose hub has degree two is the black leaf petal at the corner of the leaf, a step on
old nodes, which adds no enclosed strand; at a hub of degree at least four it is the move of the white petal
(`CoreProg.tag4Core_eq`), which adds none at a bare petal and otherwise at most one enclosed strand per strand start
and a number polynomial in the size of the interior of the petal (`ReplayTable.Shape.tag4State_enclosed`). At a state
good at a clock the strand starts are at most the bound on the measure of the run (`ReplayTable.measureMax`), and the
ports, the nodes and the internal ribbons of the interior are at most `40` times the quantity the counts of the run
raise to powers (`ReplayTable.countBase`, `ReplayTable.Shape.tag4State_counts`). So the core of tag 4 adds at most
`ReplayTable.tag4EnclosedBound` enclosed strands at the route (`routeEnclosedHalf_tag4`), a bound polynomial in the
size of the input (`polynomiallyBounded_tag4EnclosedBound`).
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

/-- **The bound on the enclosed strands the core of tag 4 adds** (Section 14) along a run of `H` half steps
from `s₀`, with the measure `n` of the input: one for each strand start, at most the bound on the measure of the run,
and `gatherPolyMaxEnc` of `40` times the quantity the counts of the run raise to powers. -/
def ReplayTable.tag4EnclosedBound (c n H : ℕ) (s₀ : DirectState MacroState G k) : ℕ :=
  T.measureMax c n H s₀ + gatherPolyMaxEnc (40 * T.countBase c n H s₀)

/-- `gatherPolyMaxEnc` is monotone. -/
theorem gatherPolyMaxEnc_mono {A B : ℕ} (h : A ≤ B) : gatherPolyMaxEnc A ≤ gatherPolyMaxEnc B := by
  unfold gatherPolyMaxEnc
  have e : (4 * A + 28) * A ≤ (4 * B + 28) * B := Nat.mul_le_mul (by omega) h
  omega

/-- The bound of tag 4 is at most that of tag 3. -/
theorem ReplayTable.tag4EnclosedBound_le (c n H : ℕ) (s₀ : DirectState MacroState G k) :
    T.tag4EnclosedBound c n H s₀ ≤ T.tag3EnclosedBound c n H s₀ := by
  unfold ReplayTable.tag4EnclosedBound ReplayTable.tag3EnclosedBound
  have e := gatherPolyMaxEnc_mono (show 40 * T.countBase c n H s₀ ≤ 403 * T.countBase c n H s₀ by omega)
  omega

variable {T}

/-- **The bound on the enclosed strands the core of tag 4 adds is polynomial** in the size of the
input (Lemma 14.23), when
the measure of the input, the length of the run and the measure of the seed are: it is at most the bound of tag 3. -/
theorem polynomiallyBounded_tag4EnclosedBound {α : Type} (size : α → ℕ) (c : ℕ) (n H : α → ℕ)
    (s₀ : α → DirectState MacroState G k) (hn : PolynomiallyBoundedBy n size) (hH : PolynomiallyBoundedBy H size)
    (hS : PolynomiallyBoundedBy (fun a => stateMeasure (s₀ a)) size) :
    PolynomiallyBoundedBy (fun a => T.tag4EnclosedBound c (n a) (H a) (s₀ a)) size :=
  (polynomiallyBounded_tag3EnclosedBound size c n H s₀ hn hH hS).mono_output fun a =>
    T.tag4EnclosedBound_le c (n a) (H a) (s₀ a)

/-- The polynomial of the move of tag 4 is at most `gatherPolyEnc` of the interior. -/
theorem tag4PolyEnc_le_gatherPolyEnc (O : List MacroVertex) (IO : List ℕ) :
    (4 * (O.flatMap Prod.snd).length + 28) * IO.length + 28 * O.length + 12 ≤ gatherPolyEnc O IO := by
  unfold gatherPolyEnc
  omega

end Bound

/-! ## The core of tag 4 at the route -/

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

/-- **The core of tag 4 adds at most `tag4EnclosedBound` enclosed strands at the route**
(Lemmas 14.11, 14.23 and 14.37): when the core of tag 4 of the design runs as `CoreProg.tag4Core` on
tables and ledgers of a folded extraction
whose fusion is route-typed, whose vacua are not of list `1` and are typed at their currents only and whose vacuum
decoders are typed, and the state after it is a shape with detached trees by the core half of tag 4. The
transport of the route continues the letters it copies and its vacua have no table source. -/
theorem routeEnclosedHalf_tag4 (tab : FuseTables) (lt : ScaleLedgers G kG)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (htab : tab.Correct (routeTable X (routeTyping X)) Xf) (hlt : lt.Correct Xf val)
    (FR : Xf.FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [(Xf.vacLetter ω, true)]))
    (decTyped : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne (Xf.vacDecoder ω) = false →
      (([] : Word), [(Xf.vacLetter ω, true), ((routeTable X (routeTyping X)).L.strand s', false)]) ∈
          (routeTyping X).types (Xf.vacDecoder ω) ∧
        (Xf.vacDecoder ω ∈ (routeTable X (routeTyping X)).oldLabels ∨ Xf.vacDecoder ω ∈ (routeTyping X).extraLabels))
    {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 4).run (s, step) = tag4Core (routeTable X (routeTyping X)) tab lt s step)
    (half : RouteCoreHalf X Λ c design val 4) :
    RouteEnclosedHalf X Λ c design (fun x => (routeTable X (routeTyping X)).tag4EnclosedBound c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x)) 4 := by
  intro x clock active cut tag s good den
  have hdet := (half x clock active cut tag s good den).2.1
  rw [hcore] at hdet ⊢
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  have : CharZero (routeLetters X).K.K := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  obtain ⟨_, _, _, _, _, shape'⟩ := hdet
  rw [enclosedCountOf_eq _ _ shape'.wellFormed.recipes, enclosedCountOf_eq _ _ shape.wellFormed.recipes]
  -- the counts of the state, at the half step `2·clock` of the run
  have hh : 2 * clock < 2 * (trace D x).length := by omega
  have b := good.bounds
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
  have hn : M.count ≤ inputMeasure (fun x => dartShore x) x :=
    (liveMapAt_count_le _ x clock active.le).trans (Nat.le_add_left _ _)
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
  have notBigon : cut.kind ≠ 1 := by
    intro hk
    have t := tag
    change checkerboardPhysicalMoveKind cut.kind (cut.colour.faceColour cut.dart) = 4 at t
    rw [hk] at t
    cases h : cut.colour.faceColour cut.dart <;> simp [checkerboardPhysicalMoveKind, h] at t
  have cutStep : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair := by
    rw [hd]
    exact liveMapAt_succ_vertex _ x clock active cut notBigon
  -- the written data of the state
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
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ (Tb).oldLetters) → (Tb).MatesOn W := fun W h => (Tb).matesOn_old W h
  have heq := tag4Core_eq (lt := lt) (tab := tab) Xf val htab hlt s hM W hcn mv
  by_cases hub : M.face (M.rot (stepDart step)) = M.pair (stepDart step)
  · -- the hub has degree two: the black leaf petal at the corner of the leaf, a step on old nodes
    rw [(heq.2 hub).1]
    obtain ⟨σ, hσ⟩ := (Tb).tag2State_oldSteps M s.1 hostIn legs physical old root stem fringe W (M.rot (stepDart step))
      (mv.blackLeafAt_rot col (mv.hub_two_iff.mp hub)) mates
    rw [(Tb).nodeEnclosedSum_oldSteps _ _ hσ shape.wellFormed.recipes]
    exact Nat.le_add_right _ _
  -- the hub has degree at least four: the move of the white petal
  have fuses := ReplayTable.Shape.tag4Fuses Tb Xf (design.seed.run x).1 M M' s.1 hostIn legs physical old shape mv hub
    P good.typed vacOne vacTypes vacPorts cupsOld col' cutStep W F
  rw [(heq.1 hub fuses).1]
  have hcirc := ReplayTable.Shape.tag4State_enclosed (routeCutListOne X) (routeCutTsrc X) Xf
    (design.seed.run x).1 M M' s.1 hostIn legs physical old shape mv hub P FR good.typed vacOne vacTypes vacPorts
    cupsOld decTyped col' sh' cutStep W F (route_transport_continues X)
    (fun s' ω hω j => (Tb).letterSrcAt_old ((Tb).vacuaOld s' ω hω) 0 1 j) good.anchored.labels
  by_cases hb : Tag4Bare M stem fringe (stepDart step)
  · rw [hcirc.1 hb]
    exact Nat.le_add_right _ _
  -- the interior of the petal
  have hcnt := (ReplayTable.Shape.tag4State_counts Tb Xf (design.seed.run x).1 M M' s.1 hostIn legs physical old shape
    mv hub P FR good.typed vacOne vacTypes vacPorts cupsOld decTyped col' sh' cutStep W F).2.2.2.2.2 hb
  rw [nodeSum_length_flatMap] at hcnt
  show _ ≤ _ + ((Tb).measureMax c (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length)
    (design.seed.run x) + gatherPolyMaxEnc (40 * (Tb).countBase c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x)))
  exact tag4Route_arith hcirc.2
    ((tag4PolyEnc_le_gatherPolyEnc _ _).trans (gatherPolyEnc_le (tag4Interior_arith hcnt hQ))) hstr hμ

end Route

end SymPlGH.Record.Direct
