module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInSharedA
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryInputOracle
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenFields
public import SymPlGH.Even.Direct.Route.RouteEnvInCongr

/-!
# The environment and the word-offset programs of an entry of the route at the kept table

See Lemmas 14.36 and 14.37.

The program of the environment of an entry of the route at its ledger (`routeEnvIn`) agrees at every input with the
program of the environment at the key of the island cores and the expansion at their kept table
(`routeEnvIn_eq_kept`): the key of the ledger is that of the island cores (the field `hKK` of the premises of the
entry), and the two expansions read the same leaf letters on the pure moves of the turns and of the inputs
(`routeEnvParts_hpureT`, `routeEnvParts_hpureI`, `routeEnvInP_run_congr`). So the programs of the strip readings and
of the turns at the word offsets of the shared data are those at the kept table (`routeSharedStripOffP_eq_kept`,
`routeSharedTurnOffP_eq_kept`).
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
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits LedgerOps WEnvL wenvLBits SubAt Tok WFrame WRes wgFrBits wgRsBits
  colBits LiftSt liftStBits)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "Recipe" => SymPlGH.Record.Direct.Expr
local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TLab) (coreOf := CO) LO
local notation "SK" => routeEnvS X d Cp finite
local notation "SSt" => routeEnvSs X d Cp finite
local notation "RDs" => routeEnvRd X d Cp finite
local notation "CRB" x:max => (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (PF x)) HP TLab CO (routeRail X) LO TS (respellState (PF x)) TPr (SSt x) (RDs x)).build
local notation "PCW" x:max => compactDecoW (respellState (PF x)) (slpChains (respellState (PF x)) (SK x))
  (routeRecipeDatum X (PF x)).cuts
local notation "PHI" x:max => phiTableW (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x))
  (slpChains (respellState (PF x)) (SK x)) (routeRecipeDatum X (PF x)).cuts
local notation "PFE" => routeFamPf X PFf HP (fun _ => TPr) SSt RDs SK
local notation "𝐘" => List (Fin (textLabelCount (routeTDatum X)))
local notation "𝐃𝐑" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
  (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
  x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
local notation "𝐗𝐊𝐑" => 𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (𝐃𝐑).keptTable
local notation "𝐒𝐋𝐑" => routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

/-- Two programs with the same runs are equal. -/
theorem route_run_ext {A B : Type} {i : BitEncoding A} {o : BitEncoding B} {P Q : Program A B i o}
    (h : ∀ a, P.run a = Q.run a) : P = Q := by
  cases P
  cases Q
  simp only [Program.mk.injEq]
  exact funext h

/-- The input origins of the environment of an entry at an input are those of the replay of the route. -/
theorem routeEnvOrigIP_run_at (x : Input D) (y : 𝐘) :
    (routeEnvOrigIP X d Cp finite).run (x, y) = routeInputOriginTable X (PF x) HP := by
  simp only [routeEnvOrigIP, Program.comp_run, projectFirst_run]
  kernel_exact routeEnv_origI X d Cp finite x

/-- The moves of the input origins of the environment of an entry are pure at the compact program. -/
theorem routeEnvParts_hpureI (x : Input D) (y : 𝐘) :
    ∀ o ∈ moveOrigins ((routeEnvPhiP X d Cp finite).run (x, y)) ((routeEnvOrigIP X d Cp finite).run (x, y)),
      ∀ tq ∈ o.2, PiecePure (compactProg ((routeEnvSharedP X d Cp finite).run (x,y))
        ((routeEnvPcP X d Cp finite).run (x,y))) (routeRailP X).run tq := by
  have hst := routeFamStates_env X d Cp finite x
  rw [routeEnvPhiP_run_at X d Cp finite x y, routeEnvOrigIP_run_at X d Cp finite x y,
    routeEnvSharedP_run_at X d Cp finite x y, routeEnvPcP_run_at X d Cp finite x y, routeRailProgram_run_eq X]
  kernel_exact routeFam_hpureI X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups HP hst.hS (CRB x)

/-- The moves of the turn origins of the environment of an entry are pure at the compact program. -/
theorem routeEnvParts_hpureT (x : Input D) (y : 𝐘) :
    ∀ o ∈ moveOrigins ((routeEnvPhiP X d Cp finite).run (x, y)) ((routeEnvOrigTP X d Cp finite).run (x, y)),
      ∀ tq ∈ o.2, PiecePure (compactProg ((routeEnvSharedP X d Cp finite).run (x,y))
        ((routeEnvPcP X d Cp finite).run (x,y))) (routeRailP X).run tq := by
  rw [routeEnvSharedP_run_at X d Cp finite x y, routeEnvPcP_run_at X d Cp finite x y]
  kernel_exact routeEnvParts_hpure X d Cp finite x y

local notation "EVK" => routeEnvInP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (textLabelCode (routeTDatum X))
  LT.trProgram LT.leafP LT.LK LT.cupFbP LT.capFbP LT.clP LT.trFbP LT.FbW LT.Ks ((𝐃𝐑).keyK (routeRail X))
  TT (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐗𝐊𝐑
  (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) 𝐭𝐥 LT.tlP LT.htl 𝔞
  LT.env.slot0 LT.loProgram (routeRailP X) (routeRailProgram_dual X) LT.leafFlagP (InputBits D) (routeEnvExprP X d Cp finite)
  (routeEnvPcP X d Cp finite) (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite)
  (routeEnvOrigTP X d Cp finite) (routeEnvOrigIP X d Cp finite) (routeEnvMarksP X d Cp finite)
  (routeTable X (routeTyping X)).transportLabel 𝐒𝐋𝐑 LT.env.c₀

/-- **The environment of an entry of the route at the kept table** (Lemma 14.37): the program
`routeEnvIn` is `routeEnvInP` at the key of the island cores and the expansion at their kept table. -/
theorem routeEnvIn_eq_kept {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) :
    routeEnvIn X d Cp finite LT.env = EVK := by
  have hKK : LT.env.K = (𝐃𝐑).keyK (routeRail X) := O.hKK
  rw [routeEnvIn_eq X d Cp finite LT.env, hKK]
  apply route_run_ext
  rintro ⟨x,y⟩
  kernel_exact routeEnvInP_run_congr LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (textLabelCode (routeTDatum X))
    LT.trProgram LT.leafP LT.LK LT.cupFbP LT.capFbP LT.clP LT.trFbP LT.FbW LT.Ks ((𝐃𝐑).keyK (routeRail X))
    TT (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐭𝐥 LT.tlP LT.htl 𝔞 LT.env.slot0
    LT.loProgram (routeRailP X) (routeRailProgram_dual X) LT.leafFlagP (InputBits D) (routeEnvExprP X d Cp finite)
    (routeEnvPcP X d Cp finite) (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite)
    (routeEnvOrigTP X d Cp finite) (routeEnvOrigIP X d Cp finite) (routeEnvMarksP X d Cp finite)
    (routeTable X (routeTyping X)).transportLabel 𝐒𝐋𝐑 (X := routeEx X) (X' := 𝐗𝐊𝐑) rfl
    (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
    (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
    O.hloP LT.env.c₀ (x,y) (routeEnvParts_hpureT X d Cp finite x y) (routeEnvParts_hpureI X d Cp finite x y)

/-- The leg environment program of an entry at the full expansion is that at the kept table. -/
theorem routeEnvLP_eq_kept {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀') :
    EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl TT 𝐗 (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) 𝔞 code₀' =
    EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl TT 𝐗𝐊𝐑 (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) 𝔞 code₀' := by
  apply route_run_ext
  rintro ⟨⟨⟨c,P⟩,y⟩,b⟩
  kernel_exact envLP_run_congr LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl TT (textLabelCode (routeTDatum X)) 𝔞
    code₀' (X := 𝐗) (X' := 𝐗𝐊𝐑) rfl
    (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
    (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) c P y b

/-- **The strip readings at the word offsets of the shared data at the kept table** (Lemma 14.36). -/
theorem routeSharedStripOffP_eq_kept {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) :
    routeSharedStripOffP X d Cp finite LT code₀' =
  fiStripOffProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) TT 𝔞 (InputBits D) (EVK) 𝐗𝐊𝐑 (routeNTPrograms
      X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' (routeIslandTokP X code₀')
      (routeCarry X) (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP 1 1
    (routeIslOccP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) (EvenProg.leafTestTokProgram code₀' (routeLocLP (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) LT.leafFlagP) (routeCarry X))
    (finTypeBits (CoreShape ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR
      (routeRail X) + ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X)) *
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X)) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X))))
      (CoreShape.closure 1) (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 2) (routeSharedTurnLP X d Cp finite LT) := by
  unfold routeSharedStripOffP fiStripOffProgram routeWalkEnvP
  rw [routeEnvIn_eq_kept X d Cp finite LT code₀' O, routeEnvLP_eq_kept X d Cp finite LT code₀']

/-- **The turns at the word offsets of the shared data at the kept table** (Lemma 14.36). -/
theorem routeSharedTurnOffP_eq_kept {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) :
    routeSharedTurnOffP X d Cp finite LT code₀' =
  turnOffEP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) TT 𝔞 (InputBits D) (EVK) 𝐗𝐊𝐑 (routeNTPrograms
      X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀'
    (readerCount_le_textLabelCount (routeTDatum X)) (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 1) := by
  unfold routeSharedTurnOffP turnOffEP
  rw [routeEnvIn_eq_kept X d Cp finite LT code₀' O, routeEnvLP_eq_kept X d Cp finite LT code₀']

end Route
end SymPlGH.Record.Direct
