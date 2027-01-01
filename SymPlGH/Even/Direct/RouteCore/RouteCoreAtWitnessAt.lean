module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataRoute
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Even.Direct.RouteCore.RouteCoreAtWitness
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataRoute
public import SymPlGH.Even.Direct.Route.RouteEnvInParts
public import SymPlGH.Util.InlineProofsAll

/-!
# The facts of the visited island cores at the data of the route

Lemmas 14.36 and 14.37.

At the data of the route (the arguments of `RouteWitnessOpenAt` at the environment `LT.env` of an entry ledger `LT`)
and at the tables and programs of `LT`, the facts of a context and of a visited core of the walk of the support witness
(`RouteCoreAtXCtxW`, `RouteCoreAtXCoreW`) are `RouteCoreAtXCtxR` and `RouteCoreAtXCoreR`; the programs of the parts of
    the
entry are those of `routeEnvIn` (`routeEnvIn_eq`), and its island programs are their parameters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits LedgerOps WEnvL wenvLBits SubAt Tok WFrame WRes wgFrBits
  wgRsBits colBits LiftSt liftStBits svColBits)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

attribute [local instance] Classical.propDecidable
attribute [local instance] RouteEnvTables.instΛ
attribute [local instance] routeFoldGFintype
attribute [local irreducible] CExpr.PortsMoved TypedMergedL WordNodesFit RouteOwnerShapes RouteStripFits
  CExpr.CoreTablesIn fieldedCheckerboardReplayProgram Program.restrictInput respellState
set_option maxHeartbeats 3200000

theorem RouteCoreAtWitnessAt.env_pair_of_fst {A B D : Type} (e : ((A × DecoProgram) × B) × D)
    {x : A} {p : DecoProgram} {y : B} (h : e.1 = ((x, p), y)) :
    ∃ (P₀ : DecoProgram) (b : D), e = (((x, P₀), y), b) ∧ eraseDecorated P₀ = eraseDecorated p :=
  ⟨p, e.2, Prod.ext h rfl, rfl⟩
open RouteCoreAtWitnessAt

with_proofs_inline_all
/-- **The facts of a context of the walk of the support witness at the data of the route** (Lemma 14.36):
`RouteCoreAtXCtxW` at the arguments of `RouteWitnessOpenAt` at `LT.env`, the tables, the cups, caps, transports,
lifts, letters and leaf flags of the entry ledger `LT`, the rails of the route and its transport label. -/
abbrev RouteCoreAtXCtxR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (leafRPC leafOPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (WRes (Fin (routeML X).blocks → LT.Tb.Entry) (List (Tok
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) ×
        ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) LT.Tb
        (EvenProg.scalarLedgerOps Γ k)))
    (islandColPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C))))) × List (Tok (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
        (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → LT.Tb.Entry) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
        (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k)))
    (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    {d₀C : ℕ}
    (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))).Perms ↪ Fin d₀C)
    (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
    (sliceLPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
        ℕ) (List CToken) (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) (listBitEncoding ctokenBits))
    {r : ℕ} (Sh : RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj :=
      starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl)
      (eI := InputBits D) (r := r) (d := textLabelCount (routeTDatum X)))
    (Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r (fun x => textBlockArity (routeTD X
        (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
        (routeTD_laws X (routeTyping X)) (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X
        (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC
        (routeCutsOf X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide
        X).table (routeTableSide X).NT (routeCutsOf X)) (respellState ((routeDesignAt X d Cp
        finite).replay.run x).1)) (stripDescBits (finTypeBits (CoreShape
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) *
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
        ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail
        X))))) (dirDescBits (routeML X).blocks))
    (x : Input D) : Type 1 :=
  RouteCoreAtXCtxW X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
          (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
          (LT.env).ME)
      (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb :=
          (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
          finite (LT.env))
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := (LT.env).instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (hco :=
      fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp :=
      routeEnv_hexp X d Cp finite)
    (TbC := LT.Tb) (LBC := EvenProg.scalarLedgerOps Γ k) (GlC := LT.Gl) (trPC := LT.trProgram) (leafPC := LT.leafP) (LKC :=
        LT.LK) (cupFbPC := LT.cupFbP) (capFbPC := LT.capFbP) (clPC := LT.clP) (trFbPC := LT.trFbP) (FbWC := LT.FbW)
        (KsC := LT.Ks) (tlPC := LT.tlP) (htlC := LT.htl) (slot0C := routeFamSlot0 X (routeReaders_pos X (routeML X)))
        (loPC := LT.loProgram) (railPC := routeRailP X) (hrailC := routeRailProgram_dual X) (leafFlagPC := LT.leafFlagP) (trLabelC
        := (routeTable X (routeTyping X)).transportLabel) (c₀C := LT.c₀) (exprPC := routeEnvExprP X d Cp finite) (PcPC
        := routeEnvPcP X d Cp finite) (phiPC := routeEnvPhiP X d Cp finite) (sharedPC := routeEnvSharedP X d Cp
        finite) (origTPC := routeEnvOrigTP X d Cp finite) (origIPC := routeEnvOrigIP X d Cp finite) (marksPC :=
        routeEnvMarksP X d Cp finite) (leafRPC := leafRPC) (leafOPC := leafOPC) (islandColPC := islandColPC)
        (islandTokPC := islandTokPC) (code₀C := code₀C) (mateC := mateC) (sliceLPC := sliceLPC) (x := x) (Sh := Sh) (Kd
        := Kd)

/-- **The facts of a visited core of the walk of the support witness at the data of the route**
(Lemmas 14.36 and 14.37): `RouteCoreAtXCoreW` over the facts `Cx` of its context (`RouteCoreAtXCtxR`). -/
abbrev RouteCoreAtXCoreR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (leafRPC leafOPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (WRes (Fin (routeML X).blocks → LT.Tb.Entry) (List (Tok
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) ×
        ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) LT.Tb
        (EvenProg.scalarLedgerOps Γ k)))
    (islandColPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C))))) × List (Tok (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
        (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → LT.Tb.Entry) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
        (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k)))
    (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    {d₀C : ℕ}
    (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))).Perms ↪ Fin d₀C)
    (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
    (sliceLPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
        ℕ) (List CToken) (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) (listBitEncoding ctokenBits))
    {r : ℕ} (Sh : RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj :=
      starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl)
      (eI := InputBits D) (r := r) (d := textLabelCount (routeTDatum X)))
    {Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r (fun x => textBlockArity (routeTD X
        (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
        (routeTD_laws X (routeTyping X)) (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X
        (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC
        (routeCutsOf X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide
        X).table (routeTableSide X).NT (routeCutsOf X)) (respellState ((routeDesignAt X d Cp
        finite).replay.run x).1)) (stripDescBits (finTypeBits (CoreShape
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) *
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
        ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail
        X))))) (dirDescBits (routeML X).blocks)}
    {x : Input D} (Cx : RouteCoreAtXCtxR X d Cp finite LT code₀' leafRPC leafOPC islandColPC islandTokPC code₀C mateC
      sliceLPC Sh Kd x) : Type 1 :=
  RouteCoreAtXCoreW X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
          (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
          (LT.env).ME)
      (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb :=
          (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
          finite (LT.env))
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := (LT.env).instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (hco :=
      fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp :=
      routeEnv_hexp X d Cp finite)
    (TbC := LT.Tb) (LBC := EvenProg.scalarLedgerOps Γ k) (GlC := LT.Gl) (trPC := LT.trProgram) (leafPC := LT.leafP) (LKC :=
        LT.LK) (cupFbPC := LT.cupFbP) (capFbPC := LT.capFbP) (clPC := LT.clP) (trFbPC := LT.trFbP) (FbWC := LT.FbW)
        (KsC := LT.Ks) (tlPC := LT.tlP) (htlC := LT.htl) (slot0C := routeFamSlot0 X (routeReaders_pos X (routeML X)))
        (loPC := LT.loProgram) (railPC := routeRailP X) (hrailC := routeRailProgram_dual X) (leafFlagPC := LT.leafFlagP) (trLabelC
        := (routeTable X (routeTyping X)).transportLabel) (c₀C := LT.c₀) (exprPC := routeEnvExprP X d Cp finite) (PcPC
        := routeEnvPcP X d Cp finite) (phiPC := routeEnvPhiP X d Cp finite) (sharedPC := routeEnvSharedP X d Cp
        finite) (origTPC := routeEnvOrigTP X d Cp finite) (origIPC := routeEnvOrigIP X d Cp finite) (marksPC :=
        routeEnvMarksP X d Cp finite) (leafRPC := leafRPC) (leafOPC := leafOPC) (islandColPC := islandColPC)
        (islandTokPC := islandTokPC) (code₀C := code₀C) (mateC := mateC) (sliceLPC := sliceLPC) (x := x) (Sh := Sh) (Kd
        := Kd)
        (Cx := Cx)

with_proofs_inline_all
/-- **The facts of the read descriptors of the island cores at an input of the walk of the support witness at the
data of the route by their parts** (Lemma 14.36): `RouteCoreHDataIn` at the arguments of `RouteCoreAtXCtxR`. -/
abbrev RouteCoreHDataInR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (leafRPC leafOPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (WRes (Fin (routeML X).blocks → LT.Tb.Entry) (List (Tok
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) ×
        ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) LT.Tb
        (EvenProg.scalarLedgerOps Γ k)))
    (islandColPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C))))) × List (Tok (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
        (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → LT.Tb.Entry) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
        (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k)))
    (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    {d₀C : ℕ}
    (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))).Perms ↪ Fin d₀C)
    (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
    (sliceLPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
        ℕ) (List CToken) (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) (listBitEncoding ctokenBits))
    {r : ℕ} (Sh : RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj :=
      starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl)
      (eI := InputBits D) (r := r) (d := textLabelCount (routeTDatum X)))
    (Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r (fun x => textBlockArity (routeTD X
        (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
        (routeTD_laws X (routeTyping X)) (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X
        (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC
        (routeCutsOf X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide
        X).table (routeTableSide X).NT (routeCutsOf X)) (respellState ((routeDesignAt X d Cp
        finite).replay.run x).1)) (stripDescBits (finTypeBits (CoreShape
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) *
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
        ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail
        X))))) (dirDescBits (routeML X).blocks))
    (x : Input D) : Type 1 :=
  RouteCoreHDataIn X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
          (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
          (LT.env).ME)
      (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb :=
          (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
          finite (LT.env))
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := (LT.env).instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (hco :=
      fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp :=
      routeEnv_hexp X d Cp finite)
    (TbC := LT.Tb) (LBC := EvenProg.scalarLedgerOps Γ k) (GlC := LT.Gl) (trPC := LT.trProgram) (leafPC := LT.leafP) (LKC :=
        LT.LK) (cupFbPC := LT.cupFbP) (capFbPC := LT.capFbP) (clPC := LT.clP) (trFbPC := LT.trFbP) (FbWC := LT.FbW)
        (KsC := LT.Ks) (tlPC := LT.tlP) (htlC := LT.htl) (slot0C := routeFamSlot0 X (routeReaders_pos X (routeML X)))
        (loPC := LT.loProgram) (railPC := routeRailP X) (hrailC := routeRailProgram_dual X) (leafFlagPC := LT.leafFlagP) (trLabelC
        := (routeTable X (routeTyping X)).transportLabel) (c₀C := LT.c₀) (exprPC := routeEnvExprP X d Cp finite) (PcPC
        := routeEnvPcP X d Cp finite) (phiPC := routeEnvPhiP X d Cp finite) (sharedPC := routeEnvSharedP X d Cp
        finite) (origTPC := routeEnvOrigTP X d Cp finite) (origIPC := routeEnvOrigIP X d Cp finite) (marksPC :=
        routeEnvMarksP X d Cp finite) (leafRPC := leafRPC) (leafOPC := leafOPC) (islandColPC := islandColPC)
        (islandTokPC := islandTokPC) (code₀C := code₀C) (mateC := mateC) (sliceLPC := sliceLPC) (x := x) (Sh := Sh) (Kd
        := Kd)

/-- **The other facts of a context at the data of the route**: `RouteCoreCtxRestW` at the arguments of
`RouteCoreHDataInR`. -/
abbrev RouteCoreCtxRestR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (leafRPC leafOPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (WRes (Fin (routeML X).blocks → LT.Tb.Entry) (List (Tok
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) ×
        ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) LT.Tb
        (EvenProg.scalarLedgerOps Γ k)))
    (islandColPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C))))) × List (Tok (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
        (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → LT.Tb.Entry) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
        (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k)))
    (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    {d₀C : ℕ}
    (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))).Perms ↪ Fin d₀C)
    (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
    (sliceLPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
        ℕ) (List CToken) (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) (listBitEncoding ctokenBits))
    {r : ℕ} (Sh : RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj :=
      starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl)
      (eI := InputBits D) (r := r) (d := textLabelCount (routeTDatum X)))
    (x : Input D) (b₀ : EvenProg.TDBase LT.Tb LT.Gl)
    (Dz : (Fin ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) x).length → Fin (textLabelCount
      (routeTDatum X))) → Prop)
    (bZ : (Fin ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) x).length → Fin (textLabelCount
      (routeTDatum X))) → EvenProg.TDBase LT.Tb LT.Gl) : Type 1 :=
  RouteCoreCtxRestW X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
          (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
          (LT.env).ME)
      (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb :=
          (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
          finite (LT.env))
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := (LT.env).instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (hco :=
      fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp :=
      routeEnv_hexp X d Cp finite)
    (TbC := LT.Tb) (LBC := EvenProg.scalarLedgerOps Γ k) (GlC := LT.Gl)
         (railPC := routeRailP X) (leafFlagPC := LT.leafFlagP) (trLabelC
        := (routeTable X (routeTyping X)).transportLabel) (exprPC := routeEnvExprP X d Cp finite) (PcPC
        := routeEnvPcP X d Cp finite) (phiPC := routeEnvPhiP X d Cp finite) (sharedPC := routeEnvSharedP X d Cp
        finite) (origTPC := routeEnvOrigTP X d Cp finite)
        (islandTokPC := islandTokPC) (code₀C := code₀C) (mateC := mateC)
        (Sh := Sh) (x := x) (b₀ := b₀) (Dz := Dz) (bZ := bZ)

/-- **The open facts of a context at the data of the route**: `RouteCoreCtxOpenW` at the arguments of
`RouteCoreHDataInR`. -/
abbrev RouteCoreCtxOpenR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (leafRPC leafOPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (WRes (Fin (routeML X).blocks → LT.Tb.Entry) (List (Tok
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) ×
        ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) LT.Tb
        (EvenProg.scalarLedgerOps Γ k)))
    (islandColPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C))))) × List (Tok (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
        (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → LT.Tb.Entry) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
        (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k)))
    (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    {d₀C : ℕ}
    (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))).Perms ↪ Fin d₀C)
    (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
    (sliceLPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
        ℕ) (List CToken) (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) (listBitEncoding ctokenBits))
    {r : ℕ} (Sh : RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj :=
      starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl)
      (eI := InputBits D) (r := r) (d := textLabelCount (routeTDatum X)))
    (x : Input D) (b₀ : EvenProg.TDBase LT.Tb LT.Gl)
    (Dz : (Fin ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) x).length → Fin (textLabelCount
      (routeTDatum X))) → Prop)
    (bZ : (Fin ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) x).length → Fin (textLabelCount
      (routeTDatum X))) → EvenProg.TDBase LT.Tb LT.Gl) : Type 1 :=
  RouteCoreCtxOpenW X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
          (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
          (LT.env).ME)
      (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb :=
          (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
          finite (LT.env))
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := (LT.env).instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (hco :=
      fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp :=
      routeEnv_hexp X d Cp finite)
    (TbC := LT.Tb) (LBC := EvenProg.scalarLedgerOps Γ k) (GlC := LT.Gl)
         (railPC := routeRailP X) (trLabelC
        := (routeTable X (routeTyping X)).transportLabel) (exprPC := routeEnvExprP X d Cp finite) (PcPC
        := routeEnvPcP X d Cp finite) (phiPC := routeEnvPhiP X d Cp finite) (sharedPC := routeEnvSharedP X d Cp
        finite) (origTPC := routeEnvOrigTP X d Cp finite)
         (code₀C := code₀C) (mateC := mateC)
        (Sh := Sh) (x := x) (b₀ := b₀) (Dz := Dz) (bZ := bZ)

with_proofs_inline_all
/-- **The facts of the visited cores of a context at the data of the route** (Lemmas 14.36 and 14.37):
`RouteCoreKcW` at the arguments of `RouteCoreHDataInR`. -/
abbrev RouteCoreKcR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (leafRPC leafOPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (WRes (Fin (routeML X).blocks → LT.Tb.Entry) (List (Tok
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) ×
        ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) LT.Tb
        (EvenProg.scalarLedgerOps Γ k)))
    (islandColPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C))))) × List (Tok (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
        (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → LT.Tb.Entry) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
        (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k)))
    (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    {d₀C : ℕ}
    (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))).Perms ↪ Fin d₀C)
    (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
    (sliceLPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
        ℕ) (List CToken) (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) (listBitEncoding ctokenBits))
    {r : ℕ} (Sh : RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj :=
      starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl)
      (eI := InputBits D) (r := r) (d := textLabelCount (routeTDatum X)))
    (Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r (fun x => textBlockArity (routeTD X
        (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
        (routeTD_laws X (routeTyping X)) (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X
        (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC
        (routeCutsOf X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide
        X).table (routeTableSide X).NT (routeCutsOf X)) (respellState ((routeDesignAt X d Cp
        finite).replay.run x).1)) (stripDescBits (finTypeBits (CoreShape
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) *
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
        ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail
        X))))) (dirDescBits (routeML X).blocks))
    (x : Input D)
    (Cx : RouteCoreAtXCtxR X d Cp finite LT code₀' leafRPC leafOPC islandColPC islandTokPC code₀C mateC sliceLPC Sh
      Kd x) : Type 1 :=
  RouteCoreKcW X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
          (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
          (LT.env).ME)
      (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb :=
          (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
          finite (LT.env))
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := (LT.env).instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (hco :=
      fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp :=
      routeEnv_hexp X d Cp finite)
    (TbC := LT.Tb) (LBC := EvenProg.scalarLedgerOps Γ k) (GlC := LT.Gl) (trPC := LT.trProgram) (leafPC := LT.leafP) (LKC :=
        LT.LK) (cupFbPC := LT.cupFbP) (capFbPC := LT.capFbP) (clPC := LT.clP) (trFbPC := LT.trFbP) (FbWC := LT.FbW)
        (KsC := LT.Ks) (tlPC := LT.tlP) (htlC := LT.htl) (slot0C := routeFamSlot0 X (routeReaders_pos X (routeML X)))
        (loPC := LT.loProgram) (railPC := routeRailP X) (hrailC := routeRailProgram_dual X) (leafFlagPC := LT.leafFlagP) (trLabelC
        := (routeTable X (routeTyping X)).transportLabel) (c₀C := LT.c₀) (exprPC := routeEnvExprP X d Cp finite) (PcPC
        := routeEnvPcP X d Cp finite) (phiPC := routeEnvPhiP X d Cp finite) (sharedPC := routeEnvSharedP X d Cp
        finite) (origTPC := routeEnvOrigTP X d Cp finite) (origIPC := routeEnvOrigIP X d Cp finite) (marksPC :=
        routeEnvMarksP X d Cp finite) (leafRPC := leafRPC) (leafOPC := leafOPC) (islandColPC := islandColPC)
        (islandTokPC := islandTokPC) (code₀C := code₀C) (mateC := mateC) (sliceLPC := sliceLPC)
        (Sh := Sh) (Kd := Kd) (x := x) (Cx := Cx)

/-- **The labels of the read descriptors of the island cores with the readings at the word offsets at the data of
the route** (Lemma 14.36): `routeCoreKdW` at the arguments of `RouteCoreHDataInR`. -/
abbrev routeCoreKdR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (leafRPC leafOPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (WRes (Fin (routeML X).blocks → LT.Tb.Entry) (List (Tok
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) ×
        ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) LT.Tb
        (EvenProg.scalarLedgerOps Γ k)))
    (islandColPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
        X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
        X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR
        C)) × (Equiv.Perm (ClassVariant D DL DR C))))) × List (Tok (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
        (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → LT.Tb.Entry) (prodBitEncoding (wenvLBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
        (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
        (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits
        LT.Tb (EvenProg.scalarLedgerOps Γ k)))
    (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    {d₀C : ℕ}
    (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))).Perms ↪ Fin d₀C)
    (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
    (sliceLPC : Program (WEnvL LT.Tb LT.Gl (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
        ℕ) (List CToken) (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (((routeDatumAt X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm
        (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) (listBitEncoding ctokenBits))
    {r : ℕ} (Sh : RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj :=
      starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl)
      (eI := InputBits D) (r := r) (d := textLabelCount (routeTDatum X)))
    (N : ℕ) (turnOffP : Program ((Input D × List (Fin (textLabelCount (routeTDatum X)))) × ℕ)
      (List (Fin (textLabelCount (routeTDatum X))))
      (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding
        (textLabelCount (routeTDatum X))))) NB)
      (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (Bt : ℕ) (enc : Option (Fin (textLabelCount (routeTDatum X))) → Fin r)
    (codesP : Program (Input D × List (Fin (routeTDatum X).slotWidth)) (List (Fin (textLabelCount (routeTDatum X))))
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth)))
      (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X))))) :
    DescLabels (InputBits D) (routeTDatum X).slotWidth r (fun x => textBlockArity (routeTD X
        (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
        (routeTD_laws X (routeTyping X)) (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X
        (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC
        (routeCutsOf X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide
        X).table (routeTableSide X).NT (routeCutsOf X)) (respellState ((routeDesignAt X d Cp
        finite).replay.run x).1)) (stripDescBits (finTypeBits (CoreShape
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) *
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
        (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
        ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail
        X))))) (dirDescBits (routeML X).blocks) :=
  routeCoreKdW X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
          (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
          (LT.env).ME)
      (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb :=
          (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
          finite (LT.env))
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := (LT.env).instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (hco :=
      fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp :=
      routeEnv_hexp X d Cp finite)
    (TbC := LT.Tb) (LBC := EvenProg.scalarLedgerOps Γ k) (GlC := LT.Gl) (trPC := LT.trProgram) (leafPC := LT.leafP) (LKC :=
        LT.LK) (cupFbPC := LT.cupFbP) (capFbPC := LT.capFbP) (clPC := LT.clP) (trFbPC := LT.trFbP) (FbWC := LT.FbW)
        (KsC := LT.Ks) (tlPC := LT.tlP) (htlC := LT.htl) (slot0C := routeFamSlot0 X (routeReaders_pos X (routeML X)))
        (loPC := LT.loProgram) (railPC := routeRailP X) (hrailC := routeRailProgram_dual X) (leafFlagPC := LT.leafFlagP) (trLabelC
        := (routeTable X (routeTyping X)).transportLabel) (c₀C := LT.c₀) (exprPC := routeEnvExprP X d Cp finite) (PcPC
        := routeEnvPcP X d Cp finite) (phiPC := routeEnvPhiP X d Cp finite) (sharedPC := routeEnvSharedP X d Cp
        finite) (origTPC := routeEnvOrigTP X d Cp finite) (origIPC := routeEnvOrigIP X d Cp finite) (marksPC :=
        routeEnvMarksP X d Cp finite) (leafRPC := leafRPC) (leafOPC := leafOPC) (islandColPC := islandColPC)
        (islandTokPC := islandTokPC) (code₀C := code₀C) (sliceLPC := sliceLPC)
        (Sh := Sh) (N := N) (turnOffP := turnOffP) (Bt := Bt) (enc := enc)
        (codesP := codesP)

open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits svColBits)

/-- **The shared data of the island cores at the data of the route** (Lemmas 14.36 and 14.37): the probe
tables of the ledger `LT`, the start `1` and the input shape `CoreShape.inLetter` of the walk of the cores and the
bound of the readers by the text labels, with the label programs, the reading programs of the cores and the readings
of the word subdivisions as parameters. -/
def routeCoreSharedR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {r : ℕ}
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ((WEnvL LT.Tb LT.Gl ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) ×
      WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) ((routeTD X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Perms) (List (Tok ((routeTD X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) × ((Equiv.Perm (ClassVariant D DL DR C)) ×
      (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin (routeML X).blocks → StripVal LT.Pt) (prodBitEncoding (wenvLBits
      LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
      (wgFrBits (liftStBits ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits ((routeTD X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) (Equiv.Perm (ClassVariant D DL DR C)))))
      (svColBits LT.Pt (EvenProg.scalarLedgerOps Γ k)))
    (wt : (ScalarLedger Γ k) → ℕ)
    (Cons : (Equiv.Perm (ClassVariant D DL DR C)) → ∀ {u v : List (Fin ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letters)} (e :
      SymPlGH.Evaluation.Odd.Record.Expr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v), SymPlGH.Evaluation.Odd.Record.Expr.Labels ((routeTD X
      (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Perms ((routeDatumAt
      X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).readerCount e →
      Prop)
    (lift : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)).letters → (Equiv.Perm (ClassVariant D DL DR C)))
    (ty : List (Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)).letters) → (Equiv.Perm (ClassVariant D DL DR C)) → List (Fin ((routeTD X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letters))
    (lmatL : (Equiv.Perm (ClassVariant D DL DR C)) → ∀ {u v : List (Fin ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letters)} (e :
      SymPlGH.Evaluation.Odd.Record.Expr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v), SymPlGH.Evaluation.Odd.Record.Expr.Labels ((routeTD X
      (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Perms ((routeDatumAt
      X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).readerCount e →
      ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Perms →
      (Equiv.Perm (ClassVariant D DL DR C)) → (routeML X).LMat)
    (prowL : (Equiv.Perm (ClassVariant D DL DR C)) → ∀ {u v : List (Fin ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letters)} (e :
      SymPlGH.Evaluation.Odd.Record.Expr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v), SymPlGH.Evaluation.Odd.Record.Expr.Labels ((routeTD X
      (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Perms ((routeDatumAt
      X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).readerCount e →
      ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Perms →
      (Equiv.Perm (ClassVariant D DL DR C)) → ∀ tv : List (Σ a : Fin ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letters, Fin (((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).readerCount a)), tv.map Sigma.fst
      = v → Fin (routeML X).blocks → (routeML X).PRow)
    (inLP : Program (VisitIn ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) ((WEnvL LT.Tb LT.Gl ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
      × ℕ) (List (Tok ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) × ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C))))) (Equiv.Perm
      (ClassVariant D DL DR C))) (List (Σ a : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)).letters, Fin (((routeDatumAt X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).readerCount a))) (vilBits (R := ((routeTD X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (prodBitEncoding (wenvLBits LT.Tb
      (EvenProg.scalarLedgerOps Γ k) LT.Gl ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB)
      (aToksBits ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (Equiv.Perm (ClassVariant D DL DR C))) (Equiv.Perm (ClassVariant D DL DR C))) (lettersBits ((routeDatumAt
      X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).readerCount))
    (hcap : shapeCap ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)).readerCount (textLabelCount (routeTDatum X)) ((routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)).leafNVR (routeRail X) + (routeIslandCReplayOld X (routeTwist_laws X (routeTyping
      X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).turnKR (routeRail X) * (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X))
      (coreDirN LT.Pt) ≤ r)
    (dD : ℕ × ℕ × Fin (routeML X).blocks)
    (sP : Program (Input D) (List (ℕ × ℕ × (CoreShape ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).leafNVR (routeRail X) + (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR
      (routeRail X) *
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X)) ×
      Option ℕ))) (InputBits D) (listBitEncoding (stripDescBits (finTypeBits (CoreShape ((routeIslandCReplayOld X
      (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d
      Cp finite) (route_shapes_at X d Cp finite)).leafNVR (routeRail X) + (routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)).turnKR (routeRail X) * (routeIslandCReplayOld X (routeTwist_laws X (routeTyping
      X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR
      (routeRail X) + (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X)))))))
    (valsS : List (Fin r))
    (stripQ : Program (((Input D) × ℕ) × List (Fin (textLabelCount (routeTDatum X)))) (Fin r) (labelQueryBits (InputBits
      D) (textLabelCount (routeTDatum X))) (finBitEncoding r))
    (hlocL : ∀ l, locLP.run l = ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).closeL l ||
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).localL l))
    (hstripL : ∀ l, stripLP.run l = (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).stripL l)
    (hleafL : ∀ l, leafLP.run l = (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafL l)
    (ok : (Equiv.Perm (ClassVariant D DL DR C)) → Fin (routeML X).blocks → Prop)
    :
    RouteCoreShared (TDd := routeTD X (routeTyping X)) (fd := rangeSection (routeLetters X).K) (cj := starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl) (eI := InputBits
      D) (r := r) (d := textLabelCount (routeTDatum X)) where
  Pt := LT.Pt
  locLP := locLP
  stripLP := stripLP
  leafLP := leafLP
  K0 := K0
  K1 := K1
  Cw := Cw
  ew := ew
  stripVPL := stripVPL
  hr := readerCount_le_textLabelCount (routeTDatum X)
  wt := wt
  Cons := Cons
  lift := lift
  ty := ty
  lmatL := lmatL
  prowL := prowL
  inLP := inLP
  hcap := hcap
  σ₀ := 1
  ξIn := CoreShape.inLetter
  dD := dD
  sP := sP
  valsS := valsS
  stripQ := stripQ
  hlocL := hlocL
  hstripL := hstripL
  hleafL := hleafL
  ok := ok

end Route

end SymPlGH.Record.Direct
