module

public import SymPlGH.Even.Direct.Route.RouteShapesClosed
public import SymPlGH.Even.Direct.Route.RouteCutRailProgram
public import SymPlGH.Even.Direct.CircleCutsCores
public import SymPlGH.Even.Direct.Route.RouteKindsCut
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.TerminalRange

/-!
# The cuts of the circles of the route as a program of the input

For Lemmas 14.34 and 14.36 (every strand has a chosen start, at an end or
at a cut of a circle; the starts are polynomially many), Lemma 14.23 (the counts kept during
the replay) and Lemma 14.38 (the program and the variables of its record are constructed in
polynomial time).

The circles of the route are cut at old letters (`routeCutsOf`, at the node tables, the table sources and the cut test
of the route). Every move adds polynomially many circle cuts: the moves of tags 0, 1 and 2 add none, those of tags 3
and 4 at most `tag3CircleBound` and `tag4CircleBound` (`routeCircleHalf_tag0`, …, `routeCircleHalf_tag4`), the
retirement adds none (`circleCount_retireAll`) and the seed has none (`routeSeedCircles`); so the circle cuts of the
respelled final states are polynomially many in the size of the input (`routeCircleCutsAt`). The owners of a respelled
final state are typed for their circles: they read their own addresses with the labels of their ports and continue
every letter at most once (`routeFinal_circleTyped`, from `route_seg_facts`, `tablesOnce_of_shaped` and
`respellState_tablesOnce`). So the program of the cuts of a family at the unary bound of the polynomial count computes
the cuts of the respelled final state of every input (`routeCutsP`, `routeCutsP_run`), with the orbit identifier
programs of the route (`routeCutIds`, the kinds of the cores read by `coreTagProgram`), and every cut is a letter of its
word (`routeCuts_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.Record.Direct.CompileProg (NB LNB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
open scoped NumberField BigOperators

/-! ## The kinds of the cores as a program -/

/-- The kind numbers of a list of cores, in its order. -/
def coreTagList (ps : List (ℕ × CoreKind)) : List ℕ := ps.map fun p => JoinProg.coreTag (some p.2)

/-- **The kind number at the first index of a label is the kind number of its first core.** -/
theorem getD_coreTagList : ∀ (ps : List (ℕ × CoreKind)) (l : ℕ),
    (coreTagList ps).getD ((ps.map Prod.fst).idxOf l) 0 = JoinProg.coreTag (coreKindAt ps l)
  | [], l => by simp [coreTagList, coreKindAt, JoinProg.coreTag]
  | p :: ps, l => by
      by_cases h : p.1 = l
      · simp [coreTagList, coreKindAt, h]
      · simpa [coreTagList, coreKindAt, h, List.idxOf_cons] using getD_coreTagList ps l

/-- **The kind of the core of a label as a program**: the first index of the label among the labels of the cores, read
in the list of their kind numbers. -/
def coreTagProgram (ps : List (ℕ × CoreKind)) : Program ℕ ℕ NB NB :=
  getDP ((firstIndexFramedList NB).comp ((Program.identity NB).fanout (constant NB LNB (ps.map Prod.fst))))
    (constant NB LNB (coreTagList ps)) 0

/-- Running the program `coreTagProgram ps` on `l` returns `JoinProg.coreTag (coreKindAt ps l)`. -/
theorem coreTagProgram_run (ps : List (ℕ × CoreKind)) (l : ℕ) :
    (coreTagProgram ps).run l = JoinProg.coreTag (coreKindAt ps l) := by
  simp only [coreTagProgram, getDP_run, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstIndexFramedList_run]
  exact getD_coreTagList ps l

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The cuts of the circles of the route** (Lemma 14.34): the circle cuts of a state at the node tables and
the table sources of the route, at old letters only. -/
abbrev routeCutsOf : MacroState → List (ℕ × ℕ) := circleCuts (routeCutListOne X) (routeCutTsrc X) (routeCutRail X)

/-- **The orbit identifier programs of the route** (Lemma 14.34): `routeCutIdPrograms` with list `1` read by the node
table programs of the route and the kinds of the cores by `coreTagProgram`. -/
def routeCutIds :
    OrbitIdPrograms (routeOrbitIds (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeCutListOne X)
      (routeCutRailP (routeLetters X).letterCount).run) :=
  routeCutIdPrograms X _
    (coreTagProgram (coreList (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) _
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne_run
    (coreTagProgram_run (coreList (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))

/-- **The kinds of the variables of the text of the labelled route with the readers at the cuts, from a program of the
cuts of the input, at the route** (Lemmas 14.35 and 14.37, the field `kindProgram_eq` of the data of the labelled
route): at
the respelled final states of a replay that write the empty live map, are typed at the typing of the route and carry
cuts that are letters of their words, when the program of the cuts of the input computes the cuts of the respelled
final state of every input. -/
theorem routeKindProgramCI_eq (cutsOf : MacroState → List (ℕ × ℕ))
    (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
    {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k d : ℕ}
    {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits} {shoreBit : Input D → ℕ → Bool}
    (hcutsP : ∀ x, cutsP.run x = cutsOf (respellState (design.replay.run x).1))
    (den : ∀ x, StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt shoreBit x (trace D x).length) (design.replay.run x).1)
    (typed : ∀ x, (design.replay.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hcuts : ∀ x, ∀ c ∈ cutsOf (respellState (design.replay.run x).1),
      c.2 < ((respellState (design.replay.run x).1).1.1.word c.1).length) {V : Type} [Fintype V] [DecidableEq V]
    {TD : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding
      (typedNames V (routeKeyData X (routeTyping X)).names) (typedDimOf (routeTable X (routeTyping X)).alphabet.dim)}
    (s : Letter → Equiv.Perm V) (x : Input D) :
    (labelledKindProgramCI TD s (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table
        (routeTableSide X).NT (replayFinalProgram design) cutsP (routeNTPrograms X)).run x =
      List.ofFn (labelledKindOfC TD s (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
        (routeTableSide X).table (routeTableSide X).NT cutsOf (respellState (design.replay.run x).1)) := by
  have terminal := respellState_terminal (routeTable X (routeTyping X)) _
    (terminalState_of_denotes (liveMapAt_final_count shoreBit x) (den x)) (probesWithin_of_denotes (den x))
  have closed := (routeDatumAt X (routeTyping X)).routeCC_closed cutsOf (routeTable X (routeTyping X))
    (routeDatum_rangeSection X (routeTyping X)) rfl (routeNames_old X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT (fun _ _ => 1) terminal (hcuts x)
    (routeReplay_reps X cutsOf den typed x)
  have hP : ∀ y, cutsP.run y = cutsOf ((replayFinalProgram design).run y) := fun y => by
    rw [hcutsP y, replayFinalProgram_run]
  rw [← replayFinalProgram_run design x] at closed ⊢
  exact labelledKindProgramCI_run TD s (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT cutsOf (replayFinalProgram design) cutsP hP (routeNTPrograms X)
    (le_max_left _ _) x closed

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The circle cuts of the respelled final states of the route are polynomially many** in the size of the input
(Lemmas 14.23, 14.34 and 14.36): the seed has none, the retirement adds none, the moves of tags 0, 1 and
2 add none and those of tags 3 and 4 at most `tag3CircleBound` and `tag4CircleBound`, polynomial bounds. -/
theorem routeCircleCutsAt :
    CircleCutsPolynomial (routeDesignAt X d Cp finite) (routeCutListOne X) (routeCutTsrc X) (routeCutRail X) := by
  have halves := route_core_halves_at X d Cp finite
  have htab := (routeTableInputs X).fuseTables_correct (fixed := X.fixed) (finite := X.finite) (route_fd X)
    (routeTyping X) rfl
  obtain ⟨FR, vacOne, vacTypes⟩ := routeFusionFacts X
  set B₃ : Input D → ℕ := fun x => (routeTable X (routeTyping X)).tag3CircleBound (routeC X d)
    (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) ((routeDesignAt X d Cp finite).seed.run x)
    with hB₃
  set B₄ : Input D → ℕ := fun x => (routeTable X (routeTyping X)).tag4CircleBound (routeC X d)
    (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) ((routeDesignAt X d Cp finite).seed.run x)
    with hB₄
  have hB₃p : PolynomiallyBoundedBy B₃ (InputBits D).size :=
    polynomiallyBounded_tag3CircleBound (InputBits D).size (routeC X d) _ _ _
      (polynomiallyBounded_inputMeasure fun x => dartShore x)
      ((PolynomiallyBoundedBy.const 2).mul polynomiallyBounded_traceLength)
      (polynomiallyBounded_seed (routeDesignAt X d Cp finite).seed).1
  have hB₄p : PolynomiallyBoundedBy B₄ (InputBits D).size :=
    polynomiallyBounded_tag4CircleBound (InputBits D).size (routeC X d) _ _ _
      (polynomiallyBounded_inputMeasure fun x => dartShore x)
      ((PolynomiallyBoundedBy.const 2).mul polynomiallyBounded_traceLength)
      (polynomiallyBounded_seed (routeDesignAt X d Cp finite).seed).1
  have once : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = 3 →
      ∀ s, routeGood X (routeΛ X) (routeC X d) (fun x => dartShore x) (routeDesignAt X d Cp finite) x clock s →
      StateDenotes (routeTable X (routeTyping X)) ((routeDesignAt X d Cp finite).seed.run x).1
        (liveMapAt (fun x => dartShore x) x clock) s.1 →
      ∀ v ∈ s.1.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1.1 (routeCutListOne X) (routeCutTsrc X) :=
    fun _ _ _ _ _ _ good _ => tablesOnce_of_shaped _ _ (routeCutListOne X) good.typed.2.2.2
      (routeCoreNodup X (routeTyping X))
  have h0 : RouteCircleHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) (fun x => B₃ x + B₄ x) 0 :=
    routeCircleHalf_tag0 X (routeC_bounds X d).2.1
      (fun s step => replayDesign_core0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step) (routeLam_tag1 X (routeΛ_bounds X).1) _
  have h1 : RouteCircleHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) (fun x => B₃ x + B₄ x) 1 :=
    routeCircleHalf_tag1 X (routeReplayLedger X d).lt (routeDesign_core1 X _ _ _ _ _ _ _ _ _ _ _) _
  have h2 : RouteCircleHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) (fun x => B₃ x + B₄ x) 2 :=
    routeCircleHalf_tag2 X (routeReplayLedger X d).lt _ (fun s step => tag2CP_run _ _ s step) (halves 2) _
  have h3 : RouteCircleHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) B₃ 3 :=
    routeCircleHalf_tag3 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes
      (fun s step => replayDesign_core3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step) once
  have h4 : RouteCircleHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite) B₄ 4 :=
    routeCircleHalf_tag4 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes (routeTyping_decTyped X rfl rfl)
      (fun s step => tag4CP_run _ _ _ s step) (halves 4)
  have hcircle : ∀ t, RouteCircleHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite)
      (fun x => B₃ x + B₄ x) t := by
    intro t
    fin_cases t
    · exact h0
    · exact h1
    · exact h2
    · exact h3.mono X fun x => Nat.le_add_right _ _
    · exact h4.mono X fun x => Nat.le_add_left _ _
  refine circleCutsPolynomial_of_moves (routeCutListOne X) (routeCutTsrc X) (routeCutRail X)
    (routeMovesAt X d Cp finite) (fun x => B₃ x + B₄ x) (hB₃p.add hB₄p)
    (routeSeedCircles X Cp rfl) ?_
  intro x clock active cut s good den
  obtain ⟨g₁, w₁, -⟩ := halves cut.physicalTag x clock active cut rfl s good den
  have col : (liveMapAt (fun x => dartShore x) x (clock + 1)).Coloured :=
    liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  obtain ⟨-, den', -⟩ := (routeMovesAt X d Cp finite).step x clock active cut s good den
  rw [DirectDesign.move_run, routeDesignClosed_retire X d Cp finite _ _ _ col _ _ _ w₁ g₁.nested] at den' ⊢
  rw [circleCount_retireAll X (routeLetters X).K.complexEmbedding (routeLetters X).star_emb (routeIslands X)
    (routeIslandCandidates X) (routeOldWordCubes X) (routeDecoders_apart X) col w₁ den']
  exact hcircle cut.physicalTag x clock active cut rfl s good den

/-- **The owners of the respelled final states of the route are typed for their circles** (Lemma 14.34): they read their
own addresses, typed by the labels of their ports on their words, their tables continue their letters, and every table
continues every letter at most once (Lemma 14.23: the strands are paths). -/
theorem routeFinal_circleTyped (x : Input D) :
    ∀ v ∈ (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.2.2, ∀ r, v.1 = .inr r →
      r.CircleTyped (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1 (routeCutListOne X)
        (routeCutTsrc X) := by
  have den := routeFinal_denotes X d Cp finite x
  have good := routeFinal_good X d Cp finite x
  have hF := route_seg_facts X (terminalState_of_denotes (liveMapAt_final_count (fun x => dartShore x) x) den)
    (probesWithin_of_denotes den) good.typed good.anchored.labels.1
  have hOnce := respellState_tablesOnce (routeCutListOne X) (routeCutTsrc X) _ (routeFinal_within X d Cp finite x)
    (tablesOnce_of_shaped _ _ (routeCutListOne X) good.typed.2.2.2 (routeCoreNodup X (routeTyping X)))
  exact circleTyped_of_segFacts hF hOnce

/-- The constant and the degree of the polynomial count of the circle cuts of the route. -/
def routeCutsBound : ℕ × ℕ :=
  ((routeCircleCutsAt X d Cp finite).choose, (routeCircleCutsAt X d Cp finite).choose_spec.choose)

/-- The circle cuts of the route are bounded by the cut bound. -/
theorem routeCutsBound_spec (x : Input D) :
    (routeCutsOf X (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
      (routeCutsBound X d Cp finite).1 * ((InputBits D).size x + 1) ^ (routeCutsBound X d Cp finite).2 :=
  (routeCircleCutsAt X d Cp finite).choose_spec.choose_spec x

/-- **The cuts of the circles of the route as a program of the input** (Theorem 14.1 and
Lemma 14.34): the program of the
cuts of
the family of the respelled final states, at the unary bound of the polynomial count of the circle cuts. -/
def routeCutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)) :=
  familyCutsProgram (routeCutIds X) (InputBits D) (replayFinalProgram (routeDesignAt X d Cp finite))
    (routeCutsBound X d Cp finite).1 (routeCutsBound X d Cp finite).2

/-- **The program computes the cuts of the circles of the respelled final state of every input** (Lemma 14.34): the
owners are typed for their circles, the cut test is closed under the dual, and the number of the cuts is within the
bound. -/
theorem routeCutsP_run (x : Input D) :
    (routeCutsP X d Cp finite).run x = routeCutsOf X (respellState ((routeDesignAt X d Cp finite).replay.run x).1) := by
  have hrail := routeCutRailProgram_dual (routeLetters X).letterCount
  have hp := routeFinal_circleTyped X d Cp finite x
  have hB := routeCutsBound_spec X d Cp finite x
  have e : routeCutsOf X =
      circleCuts (routeCutListOne X) (routeCutTsrc X) (routeCutRailP (routeLetters X).letterCount).run := by
    rw [routeCutRailP_route X]
  rw [e] at hB ⊢
  simp only [routeCutsP, familyCutsProgram, Program.comp_run, Program.fanout_run, budgetProgram_run,
    replayFinalProgram_run]
  exact circleCutsProgram_run (routeCutIds X) hrail hp (by rw [List.length_replicate]; exact hB)

/-- **Every cut of a respelled final state of the route is a letter of its word** (Lemma 14.34). -/
theorem routeCuts_lt (x : Input D) :
    ∀ c ∈ routeCutsOf X (respellState ((routeDesignAt X d Cp finite).replay.run x).1),
      c.2 < ((respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1.word c.1).length :=
  fun _ hc => lt_of_mem_circleCuts _ _ _ hc

end Route

end SymPlGH.Record.Direct
