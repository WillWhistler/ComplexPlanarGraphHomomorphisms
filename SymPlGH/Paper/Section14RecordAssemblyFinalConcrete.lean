module

public import SymPlGH.Paper.Section14RecordAssemblyFinalEntrance
public import SymPlGH.Paper.Section14RecordMoveWBReadoutDepths
public import SymPlGH.Paper.Section14RecordAssemblyConcreteEntranceCover
public import SymPlGH.Paper.Section14RecordAssemblyConcreteEntranceForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedFormsConcrete
public import SymPlGH.Paper.Section14RecordAssemblyConcreteContractionFaces
public import SymPlGH.Paper.Section14RecordMoveWLPRouteSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVacSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeSpec
public import SymPlGH.Paper.Section14RecordMoveWBOneTerm
public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveScalarsGrow
public import SymPlGH.Paper.Section14RecordMoveScalarsLeaf
public import SymPlGH.Paper.Section14RecordMoveScalarsWB
public import SymPlGH.Paper.Section14RecordMoveScalarsWLP
public import SymPlGH.Paper.Section14RecordProgramOpsM2Spec
public import SymPlGH.Paper.Section14RecordProgramOpsM2Size
public import SymPlGH.Paper.Section14RecordMoveDetachedSmallShaded
public import SymPlGH.Paper.Section14RecordMoveDetachedSmallWB
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDetached
public import SymPlGH.Paper.Section14RecordMoveWLPDetached
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLaws
public import SymPlGH.Paper.Section14RecordRotSidesMoveM2
public import SymPlGH.Paper.Section14RecordRotSidesMoveShadedBigon
public import SymPlGH.Paper.Section14RecordRotSidesMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordRotSidesMoveWBConcrete
public import SymPlGH.Paper.Section14RecordRotSidesMoveWLP
public import SymPlGH.Paper.Section14RecordFormCodesTargetsEntrance
public import SymPlGH.Paper.Section14RecordFormCodesTargetsGrow
public import SymPlGH.Paper.Section14RecordFormCodesTargetsLeaf
public import SymPlGH.Paper.Section14RecordFormCodesTargetsWB
public import SymPlGH.Paper.Section14RecordFormCodesTargetsWLP
public import SymPlGH.Paper.Section14RecordProgramOpsM2Rot
public import SymPlGH.Paper.Section14RecordProgramLeafMachinesRoute
public import SymPlGH.Paper.Section14RecordProgramUbOp
public import SymPlGH.Paper.Section14RecordProgramShadedFRun
public import SymPlGH.Paper.Section14RecordProgramLeafWLPOpFull
public import SymPlGH.Paper.Section14RecordProgramRouteTest
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFacts
public import SymPlGH.Paper.Section14RecordMoveShadedSpec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareFinal
public import SymPlGH.Paper.Section14RecordMoveSizeLeafMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormsConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpOKConcrete
public import SymPlGH.Paper.Section14RecordShadedLeafRouteTestBoxes
public import SymPlGH.Paper.Section14RecordProgramLeafOpRun
public import SymPlGH.Paper.Section14RecordProgramEntranceRoute
public import SymPlGH.Paper.Section14RecordProgramEntranceSizeRoute
public import SymPlGH.Paper.Section14RecordDetachedSpec
public import SymPlGH.Paper.Section14RecordAssemblyFinalDetached
public import SymPlGH.Paper.Section14RecordAssemblyFinalPlus
public import SymPlGH.Paper.Section14RecordAssemblyFinalPlusNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageClearConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsHolds
public import SymPlGH.Paper.Section14RecordMoveWBClearSpec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPlus
public import SymPlGH.Paper.Section14RecordMoveWLPResidualSpec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPResidualReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteClear
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotForms
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws
public import SymPlGH.Paper.Section14RecordShadedLeafRouteMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteResidual
public import SymPlGH.Paper.Section14RecordKitRotation
public import SymPlGH.Paper.Section14RecordMoveSizeLeafKit
public import SymPlGH.Paper.Section14RecordMoveSizeShadedLeafBound
public import SymPlGH.Paper.Section14RecordMoveSizeShadedMove
public import SymPlGH.Paper.Section14RecordMoveSizeUbMove
public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormsConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVac
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddRuns

/-!
# The construction of Lemma 14.23 at the matrix of the datum

At the matrix of the datum the five moves of the run are
* the contraction `m2Op` (Lemma 14.8),
* the shaded bigon `sbF` (Lemma 14.9),
* the unshaded bigon `ubOp` with the clearing `wbClearRec`, the vacuum step `vacRec`, the host visit `visitRec` and the
  merge `mergeCloseRoot` (Theorem 14.10),
* the shaded leaf `shadedLeafOp` with the test of the detached trees at the route `routeTest` and the scale
  `dispScalar`
  (Lemma 14.11 with Lemma 14.22),
* the unshaded doubled leaf `wlpOp` with the emission `leafEmission` of the kit (Lemma 14.11),

all with the operations of the kit on base-vector forms `concreteFormOps` (`concreteOp`). `Section14ConcreteParts`
lists the clauses of the construction at this datum for these moves; `Section14ConcreteParts.concrete` assembles
`Section14Concrete` from them, the entrance (`concreteEntrance_spec`) and its machine (`concreteEntranceP`).

Every clause that is proved at the datum is supplied here: the moves of the contraction and the unshaded bigon from
their stages, the detached trees of every move but the unshaded bigon, the sides of the rotations of the contraction
and the shaded bigon, the fixed scalars of the contraction, the shaded bigon and the unshaded bigon below
`entranceScalarBound` (`concreteFormOps_constsBelow`), and the machine of the contraction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)

/-! ## The operations on forms along an equality of the banks -/

section Cast

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop}

theorem KitFormOps.rotWire_cast {b b' : Bool → ℕ → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) :
    (e ▸ ops).rotWire = ops.rotWire := by
  subst e
  rfl

theorem KitFormOps.rotConst_cast {b b' : Bool → ℕ → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) :
    (e ▸ ops).rotConst = ops.rotConst := by
  subst e
  rfl

theorem KitFormOps.gatherConst_cast {b b' : Bool → ℕ → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) :
    (e ▸ ops).gatherConst = ops.gatherConst := by
  subst e
  rfl

theorem KitFormOps.qConst_cast {b b' : Bool → ℕ → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) :
    (e ▸ ops).qConst = ops.qConst := by
  subst e
  rfl

end Cast

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-! ## The fixed scalars of the operations on forms -/

/-- **The fixed scalars of the operations of the kit on forms lie below `entranceScalarBound`.** -/
theorem concreteFormOps_constsBelow (r : ℕ) : (concreteFormOps X r).ConstsBelow (entranceScalarBound X r) where
  rot R L Q := by
    rw [show (concreteFormOps X r).rotConst = (routeFormOps X r).rotConst from KitFormOps.rotConst_cast _ _]
    exact rotConst_lt_bound X r R L Q
  gather R₁ L₁ R₂ L₂ := by
    rw [show (concreteFormOps X r).gatherConst = (routeFormOps X r).gatherConst from KitFormOps.gatherConst_cast _ _]
    exact gatherConst_lt_bound X r R₁ L₁ R₂ L₂
  q := by
    rw [show (concreteFormOps X r).qConst = (routeFormOps X r).qConst from KitFormOps.qConst_cast _ _]
    show qIdx X < _
    unfold qIdx entranceScalarBound
    omega

/-- **The scale of the box at the wire returned by the test at the route is below one bound**: the test returns the
bank wire type of a vacuum of the side. -/
theorem routeTest_scale_lt (W : RouteWireSystem X) (y : Bool × RTree × WordProgram) (N : ℕ)
    (h : routeTest W y = some N) : dispScalar N < 32 * routeBound X + 40 := by
  obtain ⟨s, t, ws⟩ := y
  unfold routeTest at h
  split_ifs at h with hg
  rw [listedTest_eq W s t ws hg.2] at h
  unfold DetachedTables.tableTest DetachedTables.outSym at h
  obtain ⟨ω, hω, rfl⟩ := Option.map_eq_some_iff.1 h
  split at hω
  · exact absurd hω (by simp)
  · have hm : ω ∈ (routeTable X (routeTyping X)).vacua s := List.mem_of_find?_eq_some hω
    have h₁ := le_sum_of_mem hm
    have h₂ : ((routeTable X (routeTyping X)).vacua s).sum + 1 ≤ routeBound X := by
      cases s <;> simp [routeBound] <;> omega
    have hs := Bool.toNat_le s
    show 4 * (4 * (2 * ω + s.toNat) + 2) + 1 < _
    omega

/-- **The fixed scalars of the operations of the kit on forms lie below every bound beyond `entranceScalarBound`.** -/
theorem concreteFormOps_constsBelow_add (r k : ℕ) :
    (concreteFormOps X r).ConstsBelow (entranceScalarBound X r + k) where
  rot R L Q := lt_of_lt_of_le ((concreteFormOps_constsBelow X r).rot R L Q) (Nat.le_add_right _ _)
  gather R₁ L₁ R₂ L₂ := lt_of_lt_of_le ((concreteFormOps_constsBelow X r).gather R₁ L₁ R₂ L₂) (Nat.le_add_right _ _)
  q := lt_of_lt_of_le (concreteFormOps_constsBelow X r).q (Nat.le_add_right _ _)

/-- **The wires and the fixed scalars of the rotations of the kit on forms are at most `routeRotBound`.** -/
theorem concreteFormOps_rot_le (r : ℕ) :
    (∀ s Q b, (concreteFormOps X r).rotWire s Q b ≤ routeRotBound X) ∧
      ∀ R L Q, (concreteFormOps X r).rotConst R L Q ≤ routeRotBound X := by
  rw [show (concreteFormOps X r).rotWire = (routeFormOps X r).rotWire from KitFormOps.rotWire_cast _ _,
    show (concreteFormOps X r).rotConst = (routeFormOps X r).rotConst from KitFormOps.rotConst_cast _ _]
  exact routeRot_le X r

/-! ## The moves at the matrix of the datum -/

/-- The unshaded bigon at the matrix of the datum, with its clearing, vacuum step, host visit and merge. -/
def concreteUbOp (r : ℕ) : Record → ℕ → Option Record :=
  ubOp (Record.wbClearRec (concreteFormOps X r))
    (fun r₀ i => let v := Record.vacRec (concreteFormOps X r) r₀ i
      (Record.visitRec (concreteFormOps X r) v i).mergeCloseRoot (concreteFormOps X r) i (v.hasQ i))
    normRec

/-- **The five moves at the matrix of the datum.** -/
def concreteOp (W : RouteWireSystem X) (r : ℕ) : MoveKind → Record → ℕ → Option Record
  | .contraction => m2Op (concreteFormOps X r)
  | .shadedBigon => fun r₀ d => some (r₀.sbF d (concreteFormOps X r))
  | .unshadedBigon => concreteUbOp X r
  | .shadedLeaf => shadedLeafOp (concreteFormOps X r) (routeTest W) dispScalar
  | .unshadedLeaf => wlpOp (concreteFormOps X r) (leafEmission (concreteFormOps X r) vacScalar routeDecoder) normRec

/-- The cleaning of the open states after a move: the strips removed, then `clean₃`. -/
abbrev concreteClean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E :=
  fun s => s.strip.clean₃ (concreteKt X)

/-- **The shaded bigon at the matrix of the datum is a move of the run** (Lemma 14.9 with Lemma 14.23). -/
theorem concrete_sbMove (W : RouteWireSystem X) :
    MoveSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedBigon (concreteOp X W Cp.tagPeriod .shadedBigon) :=
  sbF_moveSpec_of D (kitLaws W (routeBlocks X)) (recordKit_detachedLocal X Cp.tagPeriod)
    (recordKit_dim X Cp.tagPeriod) ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩
    (concreteFormOps X Cp.tagPeriod) (concreteFormOps_rotInv X Cp.tagPeriod) (recordKit_mapClosure X Cp.tagPeriod)
    (recordKit_bank_letters X Cp.tagPeriod)

/-- **The test at the route returns a bank wire type of the side**, whose box has its scale below one bound. -/
theorem routeTest_bank (W : RouteWireSystem X) (r : ℕ) (y : Bool × RTree × WordProgram) (N : ℕ)
    (h : routeTest W y = some N) :
    (recordKit X r).bank y.1 ((recordKit X r).wire N) ∧ dispScalar N < 32 * routeBound X + 40 := by
  have hsc := routeTest_scale_lt X W y N h
  refine ⟨?_, hsc⟩
  obtain ⟨s, t, ws⟩ := y
  unfold routeTest at h
  split_ifs at h with hg
  rw [listedTest_eq W s t ws hg.2] at h
  unfold DetachedTables.tableTest DetachedTables.outSym at h
  obtain ⟨ω, hω, rfl⟩ := Option.map_eq_some_iff.1 h
  split at hω
  · exact absurd hω (by simp)
  · have hm : ω ∈ (routeTable X (routeTyping X)).vacua s := List.mem_of_find?_eq_some hω
    exact ⟨rfl, List.mem_map_of_mem hm⟩

/-- **The shaded bigon keeps the records small at the matrix of the datum** (proof of Lemma 14.23). -/
theorem concrete_sbOp_size (W : RouteWireSystem X) :
    ∃ a, MoveSpecSize D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedBigon (concreteOp X W Cp.tagPeriod .shadedBigon) a := by
  obtain ⟨n₁, -, n₃, n₄, -, -, n₇⟩ := concreteFormOps_nums X Cp.tagPeriod
  obtain ⟨hl, hb⟩ := route_letters_banks_le X Cp.tagPeriod
  exact ⟨_, sbF_size (concreteFormOps X Cp.tagPeriod) (concrete_sbMove X Cp W)
    (Wb := routeOpsBound X + routeLetterBound X) (Wt := routeGatherBound X (routeOpsBound X + routeLetterBound X))
    (fun s Q b => (n₁ s Q b).trans (Nat.le_add_right _ _)) (fun R L Q => (n₃ R L Q).trans (Nat.le_add_right _ _))
    (fun R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄ => n₇ _ R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄)
    (fun R₁ L₁ R₂ L₂ => (n₄ R₁ L₁ R₂ L₂).trans (Nat.le_add_right _ _))
    (fun a ha => (hl a ha).trans (Nat.le_add_left _ _)) (fun s N h => (hb s N h).trans (Nat.le_add_left _ _))⟩

/-- **The shaded doubled leaf keeps the records small at the matrix of the datum** (proof of Lemma 14.23). -/
theorem concrete_slOp_size (W : RouteWireSystem X) :
    ∃ a, MoveSpecSize D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .shadedLeaf (concreteOp X W Cp.tagPeriod .shadedLeaf) a := by
  obtain ⟨n₁, -, n₃, n₄, n₅, n₆, n₇⟩ := concreteFormOps_nums X Cp.tagPeriod
  obtain ⟨hl, hb⟩ := route_letters_banks_le X Cp.tagPeriod
  have hq := (concreteFormOps_constsBelow X Cp.tagPeriod).q
  exact ⟨_, shadedLeafOp_size (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar (concrete_slMove X Cp W)
    (Wb := routeOpsBound X + routeLetterBound X + routeGatherBound X (routeLetterBound X) +
      entranceScalarBound X Cp.tagPeriod + (32 * routeBound X + 40))
    (fun s Q b => (n₁ s Q b).trans (by omega)) (fun R L Q => (n₃ R L Q).trans (by omega))
    (fun R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄ => (n₇ (routeLetterBound X) R₁ L₁ R₂ L₂ (fun w hw => hb true w (h₁ w hw))
      (fun w hw => hb false w (h₂ w hw)) (fun w hw => hb true w (h₃ w hw)) (fun w hw => hb false w (h₄ w hw))).trans
      (by omega))
    (fun R₁ L₁ R₂ L₂ => (n₄ R₁ L₁ R₂ L₂).trans (by omega)) (n₅.trans (by omega)) (by omega)
    (fun s Q b h => by
      have e : (concreteFormOps X Cp.tagPeriod).rotWire = rotWire X :=
        routeFormOps_cast_rotWire X Cp.tagPeriod (recordKit_bank_eq X Cp.tagPeriod).symm
      rw [e]
      exact recordKit_bank_iff.2 (rotWire_bank (recordKit_bank_iff.1 h) Q))
    (fun _ _ h => h)
    (fun y N h => by
      obtain ⟨hbk, hsc⟩ := routeTest_bank X W Cp.tagPeriod y N h
      have hN := hb y.1 N hbk
      exact ⟨hbk, (n₆ N).trans (by omega), by omega, by omega⟩)
    (fun a ha => (hl a ha).trans (by omega)) (fun s N h => (hb s N h).trans (by omega))⟩

/-- **The vacuum step of the unshaded bigon keeps the invariant of the expansion and the cover of the faces at the
matrix of the datum** (Theorem 14.10 with Lemma 14.23). -/
theorem concrete_wbVacPlusCover :
    WBVacPlusCover (concreteCat X) (concreteKt X) (recordKit X Cp.tagPeriod) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (routeBanks X).vac (concreteClean X)
      (wbTermOf (recordKit X Cp.tagPeriod) (recordKit X Cp.tagPeriod).wire)
      (Record.vacRec (concreteFormOps X Cp.tagPeriod)) :=
  wbVacPlusCover_of_at (concreteFormOps X Cp.tagPeriod)
    (vacPlusCoverAt_of (vac := (routeBanks X).vac) (concreteFormOps X Cp.tagPeriod) (concreteFormOps_rotInv X Cp.tagPeriod)
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concreteCat_rotCovered' X Cp.tagPeriod)
      (concreteCat_formsCovered X Cp.tagPeriod) (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
      (concrete_bankWires_not_colour (X := X) Cp.tagPeriod) (plusCatalogue_lettersSpelled X)
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
      (vacTailRuns_holds (vac := (routeBanks X).vac) (concreteFormOps X Cp.tagPeriod)
        (concreteFormOps_rotInv X Cp.tagPeriod)
        (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
        (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
        (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
        (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
        (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X)
        (fun b s hb => by
          show ((routeBlocks X).wl b).length = 1
          rw [(routeBanks X).bankWord s b (recordKit_bank_iff.1 hb)]
          rfl))
      (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
      (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X)))

/-- **The clauses of the construction of Lemma 14.23 at the matrix of the datum** for the moves `concreteOp`, that
are not supplied by the datum itself (`Section14ConcreteParts.concrete`): the runs and the rotation runs after the move
of the shaded leaf. -/
structure Section14ConcreteParts (W : RouteWireSystem X) : Prop where
  slRuns : SLRunsPlus D (concreteCat X) (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar

variable {X Cp}

/-- **The five moves at the matrix of the datum are moves of the run.** -/
theorem Section14ConcreteParts.moves {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ kind, MoveSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => concrete_contraction_move W
  | .shadedBigon => (concrete_sbMove X Cp W)
  | .unshadedBigon => concrete_unshadedBigon W (wbVisitOutShape (concreteKt X) (routeBanks X).vac)
      (Record.wbClearRec (concreteFormOps X Cp.tagPeriod)) (Record.vacRec (concreteFormOps X Cp.tagPeriod))
      (Record.visitRec (concreteFormOps X Cp.tagPeriod))
      (fun vis r i => r.mergeCloseRoot (concreteFormOps X Cp.tagPeriod) i vis) (wbClearSpec_rec _ (recordKit_detachedLocal X Cp.tagPeriod) (recordKit_bank_letters X Cp.tagPeriod))
      (wbVacSpec_holds _ (concreteFormOps_rotInv X Cp.tagPeriod))
      (wbVisitSpec_holds _ (concreteFormOps_rotInv X Cp.tagPeriod))
      (wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X Cp.tagPeriod))
      (wbOneTerm _ _ _ _ _ _ _) (concrete_ubOp_depths X Cp.tagPeriod W)
  | .shadedLeaf => concrete_slMove X Cp W
  | .unshadedLeaf => concrete_unshadedLeaf X Cp.tagPeriod W (concrete_wlpResidualSpec X Cp.tagPeriod W)
      (wlpOp_moveSpecDepths _ _ _ _ _ _ _ _)

/-- **The five moves at the matrix of the datum keep the invariant of the expansion, the cover of the faces, the split
readout leaves and their node shape.** -/
theorem Section14ConcreteParts.plus {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ kind, MoveSpecPlusCoverN (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X)
      (routeBlocks X).letters (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => concrete_m2PlusN W (m2RotForms_holds (concreteCat X) (concreteKt X) (recordKit X Cp.tagPeriod)
      (routeBlocks X).letters (routeBlocks X).decs (concretePM X) (concreteFormOps X Cp.tagPeriod)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concreteCat_rotCovered' X Cp.tagPeriod)
      (plusCatalogue_lettersSpelled X) (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
      (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X)))
  | .shadedBigon => concrete_sbPlusN W (concrete_sbMove X Cp W) (sbRunsPlus_holds _ _ _ _ _ _ _) (concrete_sbFormsPlus Cp.tagPeriod) (sbCoverPlus_holds _ _ _ _ _ _ _)
  | .unshadedBigon => concrete_ubPlusN W (concrete_wbClearPlusCover X Cp.tagPeriod) (concrete_wbVacPlusCover X Cp) (concrete_wbVisitPlusCover Cp.tagPeriod)
      (concrete_ubMergeGatherRuns (W := W) (r := Cp.tagPeriod))
  | .shadedLeaf => concrete_slPlus W (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters) (fun _ d hI => (Record.sl_cfineString hI d).1) H.slRuns (concrete_slFormsPlus W Cp.tagPeriod (concrete_slMove X Cp W)) (concrete_slCover W (concrete_slMove X Cp W))
  | .unshadedLeaf => concrete_wlpPlusN W (concrete_wlpClearPlusF X Cp.tagPeriod)
      (wlpStepPlusF_of (wlpStepAligned_holds (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
        (routeBlocks X).decs (concretePM X)) (concrete_wlpStepRuns X Cp.tagPeriod W)
        (concrete_wlpStepCovered X Cp.tagPeriod) (concrete_wlpStepForms X Cp.tagPeriod))
      (concrete_wlpClearCover X Cp.tagPeriod)
      (wlpStepCover_of (wlpStepAligned_holds (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
        (routeBlocks X).decs (concretePM X)) (concrete_wlpStepFaceCover X Cp.tagPeriod W))
      (concrete_wlpResidualPlusF X Cp.tagPeriod W) (concrete_wlpResidualCoverF X Cp.tagPeriod W)
      (concrete_wlpResidualReadouts (X := X) (rk := Cp.tagPeriod) (Cat := concreteCat X) W)

set_option maxHeartbeats 1600000 in
/-- **The five moves at the matrix of the datum keep the detached trees small.** -/
theorem Section14ConcreteParts.detached {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ kind, MoveSpecDetached D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => m2_moveSpecDetached _ _ _ _ _ D (concreteFormOps X Cp.tagPeriod)
  | .shadedBigon => sbF_moveSpecDetached D _ _ _ _ _ (concreteFormOps X Cp.tagPeriod)
  | .unshadedBigon => ubOp_moveSpecDetached D _ _ _ _ _ (noNewDetached_wbClearRec (concreteFormOps X Cp.tagPeriod))
      (Record.noNewDetached_vacRec (concreteFormOps X Cp.tagPeriod))
      (visitR := Record.visitRec (concreteFormOps X Cp.tagPeriod)) (fun r i => by
        unfold Record.visitRec
        split
        · exact WBVisitKeys.noNewDetached_visitRecord r _ (concreteFormOps X Cp.tagPeriod)
        · exact Record.NoNewDetached.refl r)
      (fun vis r i => noNewDetached_mergeCloseRoot (concreteFormOps X Cp.tagPeriod) r i vis)
  | .shadedLeaf => sl_moveSpecDetached D _ _ _ _ _ (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
  | .unshadedLeaf => wlpOp_moveSpecDetached D _ _ _ _ _ (concreteFormOps X Cp.tagPeriod) (leafEmission_noDetached _ _ _)

/-- **The five moves at the matrix of the datum keep the sides of the rotations.** -/
theorem Section14ConcreteParts.rotSides {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ kind, MoveSpecRotSides D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => m2_moveSpecRotSides D _ _ (concreteFormOps X Cp.tagPeriod) (concreteFormOps_rotInv X Cp.tagPeriod)
  | .shadedBigon => sbF_moveSpecRotSides D _ _ (concreteFormOps X Cp.tagPeriod) (concreteFormOps_rotInv X Cp.tagPeriod)
  | .unshadedBigon => concrete_unshadedBigon_rotSides (X := X) (r := Cp.tagPeriod) W (wbClearSpec_rec _ (recordKit_detachedLocal X Cp.tagPeriod) (recordKit_bank_letters X Cp.tagPeriod))
  | .shadedLeaf => shadedLeaf_moveSpecRotSides D _ _ (concreteFormOps X Cp.tagPeriod) (concreteFormOps_rotInv X Cp.tagPeriod) (routeTest W) dispScalar
  | .unshadedLeaf => concrete_unshadedLeaf_rotSides (X := X) (rk := Cp.tagPeriod) W

/-- **The five moves at the matrix of the datum keep the shapes of the targets of the expressions.** -/
theorem concrete_tgtShape {W : RouteWireSystem X} :
    ∀ kind, MoveSpecTgtShape D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => m2_moveSpecTgtShape (concreteFormOps X Cp.tagPeriod)
  | .shadedBigon => sbF_moveSpecTgtShape (concreteFormOps X Cp.tagPeriod)
  | .unshadedBigon => ubOp_moveSpecTgtShape (concreteFormOps X Cp.tagPeriod)
  | .shadedLeaf => shadedLeafOp_moveSpecTgtShape (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
  | .unshadedLeaf => wlpOp_moveSpecTgtShape (concreteFormOps X Cp.tagPeriod) vacScalar routeDecoder

/-- **The fixed scalars written by the five moves at the matrix of the datum lie below one bound.** -/
theorem Section14ConcreteParts.scalars {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ kind, ∃ m, MoveSpecScalars D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind) m
  | .contraction => ⟨_, m2Op_scalars (concreteFormOps X Cp.tagPeriod)
      (concreteFormOps_constsBelow X Cp.tagPeriod).rot⟩
  | .shadedBigon => ⟨_, sbF_scalars (concreteFormOps X Cp.tagPeriod) (concreteFormOps_constsBelow X Cp.tagPeriod)⟩
  | .unshadedBigon => ⟨_, ubOp_scalars (concreteFormOps X Cp.tagPeriod) (concreteFormOps_constsBelow X Cp.tagPeriod)⟩
  | .shadedLeaf => ⟨_, shadedLeafOp_scalars (concreteFormOps X Cp.tagPeriod) (concreteFormOps_constsBelow_add X Cp.tagPeriod (32 * routeBound X + 40))
      (routeTest W) dispScalar fun y N h =>
        lt_of_lt_of_le (routeTest_scale_lt X W y N h) (Nat.le_add_left _ _)⟩
  | .unshadedLeaf => ⟨_, wlpOp_scalars (ops := concreteFormOps X Cp.tagPeriod)
      (hc := concreteFormOps_constsBelow_add X Cp.tagPeriod (32 * routeBound X + 4 * routeRotBound X + 36))
      (cT := vacScalar) (hT := fun s M h => by
        have hM := ((routeBlocks X).mem_letters.1 (recordKit_bank_letters X Cp.tagPeriod s M h)).1
        change M < 8 * routeBound X + 8 at hM
        unfold vacScalar
        omega)
      (hTr := fun s Q b => by
        have hb := (concreteFormOps_rot_le X Cp.tagPeriod).1 s Q b
        unfold vacScalar
        omega) (dT := routeDecoder)⟩

/-- **The records grow by a bounded amount at every move at the matrix of the datum.** -/
theorem Section14ConcreteParts.size {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ kind, ∃ a, MoveSpecSize D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind) a
  | .contraction => ⟨_, m2Op_size (concreteFormOps X Cp.tagPeriod) (concrete_contraction_move W)
      (Wb := routeRotBound X) (concreteFormOps_rot_le X Cp.tagPeriod).1 (concreteFormOps_rot_le X Cp.tagPeriod).2⟩
  | .shadedBigon => concrete_sbOp_size X Cp W
  | .unshadedBigon => ⟨_, concrete_ubOp_size X Cp.tagPeriod W⟩
  | .shadedLeaf => concrete_slOp_size X Cp W
  | .unshadedLeaf => ⟨_, concrete_wlpOp_size X Cp.tagPeriod W⟩

/-- The index `4 N` of the fixed scalar of the vacuum on the bank wire type `N`, by a machine. -/
def vacScalarP : Program ℕ ℕ NB NB := natMulProgram (natProgram 4) (Program.identity NB)

theorem vacScalarP_run (b : ℕ) : vacScalarP.run b = vacScalar b := by
  simp [vacScalarP, vacScalar, Program.identity]

/-- The readout `2 ω + 1` of the vacuum of the bank wire type `N = 4 (2 ω + s) + 2`, by a machine. -/
def routeDecoderP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB :=
  twoMulAddOne.comp (divTwo.comp (divTwo.comp (divTwo.comp (projectSecond BB NB))))

theorem routeDecoderP_run (s : Bool) (b : ℕ) : routeDecoderP.run (s, b) = routeDecoder s b := by
  simp only [routeDecoderP, Program.comp_run, Function.comp_apply, projectSecond_run, divTwo_run,
    twoMulAddOne_run, routeDecoder]
  omega

/-- **The machine of the contraction at the matrix of the datum.** -/
theorem concrete_contractionP {W : RouteWireSystem X} :
    ∃ P : Program (Record × ℕ) (Option Record) (prodBitEncoding recordData natBitEncoding)
      (optionBitEncoding recordData), ∀ r e, P.run (r, e) = shapedOp (concreteOp X W Cp.tagPeriod .contraction) r e :=
  ⟨M2.m2OpP (concreteDispLeafMachines X Cp.tagPeriod).rot, fun r e => M2.m2OpP_run _ r e⟩

/-- **The machines of the five moves at the matrix of the datum.** -/
theorem Section14ConcreteParts.progs' {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ kind, ∃ P : Program (Record × ℕ) (Option Record) (prodBitEncoding recordData natBitEncoding)
      (optionBitEncoding recordData), ∀ r e, P.run (r, e) = shapedOp (concreteOp X W Cp.tagPeriod kind) r e
  | .contraction => concrete_contractionP
  | .shadedBigon => ⟨shapedSbFP (concreteDispLeafMachines X Cp.tagPeriod) (routeRotBound X), fun r e =>
      shapedSbFP_run _ _ (concreteFormOps_rot_le X Cp.tagPeriod).1 (concreteFormOps_rot_le X Cp.tagPeriod).2 r e⟩
  | .unshadedBigon => ⟨shapedUbOpP (concreteDispLeafMachines X Cp.tagPeriod) (routeRotBound X), fun r e =>
      shapedUbOpP_run (M := concreteDispLeafMachines X Cp.tagPeriod) (Wb := routeRotBound X)
        (concreteFormOps_rot_le X Cp.tagPeriod).1 (concreteFormOps_rot_le X Cp.tagPeriod).2 r e⟩
  | .shadedLeaf => ⟨shapedLeafOpP (concreteDispLeafMachines X Cp.tagPeriod) (routeRotBound X) (routeTestP W),
      fun r e => shapedLeafOpP_run _ _ (routeTestP W) (routeTest W) (routeTestP_run W)
        (concreteFormOps_rot_le X Cp.tagPeriod).1 (concreteFormOps_rot_le X Cp.tagPeriod).2 r e⟩
  | .unshadedLeaf => ⟨shapedWlpOpP (concreteDispLeafMachines X Cp.tagPeriod) vacScalarP routeDecoderP, fun r e =>
      shapedWlpOpP_run _ _ _ vacScalar vacScalarP_run routeDecoder routeDecoderP_run r e⟩

/-- **The construction of Lemma 14.23 at the matrix of the datum** from its clauses at the moves `concreteOp`. -/
def Section14ConcreteParts.concrete {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    Section14Concrete X Cp where
  entrance_spec := concreteEntrance_spec X Cp W (fun x => concreteEntrance_plusInv X x Cp W)
  entranceCover := concreteEntrance_coverSpecN (X := X) Cp (concreteEntrance_spec X Cp W (fun x => concreteEntrance_plusInv X x Cp W))
  op := concreteOp X W Cp.tagPeriod
  moves := H.moves
  movesPlus := H.plus
  movesDetached := H.detached
  movesRotSides := H.rotSides
  entranceTgtShape x := concreteEntrance_tgtShape (X := X) (Cp := Cp) x
  movesTgtShape := concrete_tgtShape
  entProgram := concreteEntranceP X Cp
  entProgram_run := concreteEntranceP_run X Cp
  opP k := (H.progs' k).choose
  opP_run k := (H.progs' k).choose_spec
  movesSize := H.size
  movesScalars := H.scalars

end Route

end SymPlGH.Paper.Section14Record
