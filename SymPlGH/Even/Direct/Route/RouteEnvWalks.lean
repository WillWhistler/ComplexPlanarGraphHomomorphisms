module

public import SymPlGH.Even.Direct.Route.RouteEnvAt
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataOf
public import SymPlGH.Even.Direct.Route.RouteOwnerTables
public import SymPlGH.Even.Direct.Route.RouteOwnersCopyFree
public import SymPlGH.Even.Direct.Route.RouteShapesClosed
public import SymPlGH.Even.Direct.Route.RouteFinalLabels
public import SymPlGH.Even.Direct.Route.RouteNodeStarted
public import SymPlGH.Even.Direct.Route.RoutePositionsBuild
public import SymPlGH.Even.Direct.TrackTablesRoute

/-!
# The environment of the walks of the route on the input

Lemmas 14.34 and 14.37 (Lemma 14.24): the environment of an entry of the
route on the input of the family of final states of the replay of the design (`routeEnvIn`), `routeEnvFP` at the
programs of the route (`RouteEnvAt`) and at tables of an entry on a ledger (`RouteEnvTables`), and the data of the
walks it computes: the straight-line program of the keys (`routeEnvS`, giving the keys of the recipe words,
`routeEnvS_ok`, within the unary bound, `routeEnvS_budget`), the starting ends and the read lists (`routeEnvSs`,
`routeEnvRd`); the unary bound covers the circle cuts and the letters keyed by their own copies (`routeEnvBd_spec`);
the owners of the respelled final states read list `1` at transports, COPY or island cores and never COPY
(`routeEnv_hcases`, `routeEnv_hnocopy`). At every input the programs of the parts compute the parts of the walk: the
expression (`routeEnv_expr`), the compressed program and its address map (`routeEnv_pc`), the positions with sharing
(`routeEnv_positions`, at a starts list and read lists of the final state, `routeEnvSs_starts`, `routeEnvRd_reads`),
so the environment returns the expression and the compressed program of the walk (`routeEnvIn_fst`), where the
expression expands closed (`routeEnv_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP KeySLPOK termKey keySLPBits compactDecoW phiTableW slpChains)
open SymPlGH.Record.Direct.TrackW (derivedExprTables)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "RT" => routeTDatum X
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "HV" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 1000000 in
/-- **The tables of an entry of the route on a ledger** (Lemma 14.37): the Morita lines and the tables of
the island evaluation on a ledger, and the programs of the leaves, the cups, the caps and the transports of an entry,
of the lifts of the letters, of the first slots, of the letters and of the leaf flags, with the expression of the
base. -/
structure RouteEnvTables : Type 1 where
  lawsE : (RT).Laws
  ME : MoritaLines (RT) lawsE
  hsizeE : ∀ b, 0 < ME.size b
  Λ : Type
  instΛ : CommGroup Λ
  val : Λ →* (routeLetters X).K.Kˣ
  Tb : EvenTables ME hsizeE Λ val
  LB : LedgerOps Λ
  Gl : List ℕ
  trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB
  leafP : Program ((RT).Perms × SelWord (RT)) (Fin ME.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)
  LK : ℕ
  cupFbP : Program (Word × (RT).Perms × SelWord (RT) × Fin ME.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding ME.blocks)))) (eBits Tb LB)
  capFbP : Program (Word × (RT).Perms × SelWord (RT) × SelWord (RT) × Fin ME.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding ME.blocks))))) (eBits Tb LB)
  clP : Program ℕ (Fin (RT).letters) NB (finBitEncoding (RT).letters)
  trFbP : Program (Word × ℕ × (RT).Perms × SelWord (RT) × Fin ME.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding ME.blocks))))) (eBits Tb LB)
  FbW : ℕ
  Ks : ℕ
  K : ℕ
  tlP : Program (Letter × HV) Letter (prodBitEncoding PB (liftBits HV)) PB
  htl : ∀ x l, tlP.run (x, l) = 𝐭𝐥 x l
  slot0 : (a : Fin (routeRd X).letters) → Fin ((routeRd X).readerCount a)
  loProgram : Program Letter (Fin (routeRd X).letters) letterBits (finBitEncoding (routeRd X).letters)
  leafFlagP : Program ℕ Bool NB BB
  c₀ : CExpr (RT).signature

/-- The rails of the route as a program are closed under the dual. -/
theorem routeRailProgram_dual (a : Letter) : (routeRailP X).run (dualLetter a) = (routeRailP X).run a := by
  rw [routeRailProgram_run, routeRailProgram_run, routeRail_dual]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The environment of an entry of the route on the input of the family of final states**
(Lemmas 14.34 and 14.37): `routeEnvFP` at the programs of the route, the tables `ET`, the codes of
the slot permutations among
the labels of the text (`textLabelCode`) and the unary bound of the route. -/
def routeEnvIn (ET : RouteEnvTables X) :
    letI := ET.instΛ
    Program (Input D × List (Fin (textLabelCount (RT))))
      (((CExpr (routeRd X).signature × DecoProgram) × List (Fin (textLabelCount (RT)))) × TDBase ET.Tb ET.Gl)
      (entryInBits (InputBits D) (textLabelCount (RT)))
      (envLInBits ET.Tb ET.LB ET.Gl (R₀ := routeRd X) (d := textLabelCount (RT))) :=
  letI := ET.instΛ
  routeEnvFP (Tb := ET.Tb) (LB := ET.LB) (Gl := ET.Gl) (code := textLabelCode (RT))
    (trProgram := ET.trProgram) (leafP := ET.leafP) (LK := ET.LK) (cupFbP := ET.cupFbP) (capFbP := ET.capFbP) (clP := ET.clP)
    (trFbP := ET.trFbP) (FbW := ET.FbW) (Ks := ET.Ks) (K := ET.K) (T := TLr)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (X := routeEx X)
    (letterP := (routeNTPrograms X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (tl := 𝐭𝐥)
    (tlP := ET.tlP) (htl := ET.htl)
    (act := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (slot0 := ET.slot0) (loProgram := ET.loProgram) (railP := routeRailP X) (hrail := routeRailProgram_dual X)
    (leafFlagP := ET.leafFlagP) (P := routeNTPrograms X) (Q := routeEnvQ X) (O := routeEnvO X) (B0 := couponBound X)
    (nsP := routeEnvNsProgram X) (rsP := routeEnvRsProgram X) (cutsRP := routeEnvCutsRP X) (legsRP := routeEnvLegsRP X)
    (slsProgram := slsProgram) (ttP := routeEnvTtProgram X) (tbP := routeEnvTbProgram X) (piecesP := routeEnvPiecesProgram X)
    (listOneP := (routeNTPrograms X).listOne) (ntOneP := (routeNTPrograms X).listOne)
    (kdP := kdOfTagProgram (routeEnvTagProgram X)) (tlab := (routeTable X (routeTyping X)).transportLabel)
    (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (xt := routeTableXt X (routeReaders_pos X (routeML X))) (bw := routeTableBw X) (Kp := routeLeafBound X)
    (stsP := routeEnvStsProgram X) (nslP := routeEnvNslProgram X) (keyP := routeEnvKeyProgram X) (enc := InputBits D)
    (stP := routeEnvStProgram X d Cp finite) (cB := (routeEnvCE X d Cp finite).1) (eB := (routeEnvCE X d Cp finite).2)
    ET.c₀

/-- **The straight-line program of the keys of the walk at an input**: the program of the keys of the route at the
unary bound of the input and the respelled final state. -/
abbrev routeEnvS (x : Input D) : KeySLP :=
  (routeEnvKeyProgram X).run (routeEnvBd X d Cp finite x, respellState ((routeDesignAt X d Cp finite).replay.run x).1)

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1

/-- **The unary bound of an input covers the circle cuts at the rails and without a rail and the letters keyed by
their own copies of the respelled final state.** -/
theorem routeEnvBd_spec (x : Input D) :
    (circleCuts LO TS (routeRail X) (respellState (PF x))).length ≤ (routeEnvBd X d Cp finite x).length ∧
      (circleCuts LO TS OrbitKeys.noRail (respellState (PF x))).length ≤ (routeEnvBd X d Cp finite x).length ∧
        (KeyRuns.repLetters LO TS (respellState (PF x))).length ≤ (routeEnvBd X d Cp finite x).length := by
  have h := routeEnvCE_spec X d Cp finite x
  simp only [budgetProgram_run] at h
  exact h

/-- **The straight-line program of the keys of the walk at an input gives the keys of the recipe words**
(Lemma 14.34) at a terminal final state: `routeKeyWordBP_ok` at the nodes of the owners (`ownerKeysProgram_hO`). -/
theorem routeEnvS_ok (x : Input D) (hT : TerminalState (routeTable X (routeTyping X)) (PF x))
    (hprobes : ∀ q ∈ (PF x).probes, q.Within (PF x).1.1.length)
    (typed : (PF x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hlabels : OwnerLabels LO TS (PF x)) :
    KeySLPOK (respellState (PF x)) (termKey LO TS (respellState (PF x))) (routeEnvS X d Cp finite x) :=
  OrbitKeys.routeKeyWordBP_ok X (routeEnvOP X) hT hprobes typed hlabels
    (letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO) (routeOrbitIds TL CO LO OrbitKeys.noRail)
    (OrbitKeys.ownerKeysProgram_hO (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeEnvONo X)
      (letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO) (routeEnvPiecesProgram_run X)
      (routeNTPrograms X).listOne_run (respellState (PF x)))
    (routeEnvBd_spec X d Cp finite x).2.1

/-- **The copies of the program of the keys of the walk at an input are covered by the unary bound** (Lemma 14.34):
they are at most the letters keyed by their own copies (`routeKeyWordBP_budget`). -/
theorem routeEnvS_budget (x : Input D) (hT : TerminalState (routeTable X (routeTyping X)) (PF x))
    (hprobes : ∀ q ∈ (PF x).probes, q.Within (PF x).1.1.length)
    (typed : (PF x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hlabels : OwnerLabels LO TS (PF x)) :
    ((routeEnvS X d Cp finite x).2.1.map fun r => r.2.2).sum ≤ (routeEnvBd X d Cp finite x).length :=
  (OrbitKeys.routeKeyWordBP_budget X (routeEnvOP X) hT hprobes typed hlabels
    (letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO) (routeOrbitIds TL CO LO OrbitKeys.noRail)
    (OrbitKeys.ownerKeysProgram_hO (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeEnvONo X)
      (letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO) (routeEnvPiecesProgram_run X)
      (routeNTPrograms X).listOne_run (respellState (PF x)))
    (routeEnvBd_spec X d Cp finite x).2.1).trans (routeEnvBd_spec X d Cp finite x).2.2

/-- **A coupon of list `1` of an owner of the respelled final state is a transport, COPY on one strand or a coupon of
an island core at the words of its kind** (Lemmas 14.34 and 14.37; the hypothesis `hcases` of the tracked tables):
`listOne_owner_cases` at the respelled state, which is route-typed. -/
theorem routeEnv_hcases {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ∈ routeCoreListOne (routeTable X (routeTyping X)) TL (routeTable X (routeTyping X)).islandLabel →
      c.1 = TL ∨ (c.1 = (routeTable X (routeTyping X)).L.copy ∧ (respellState p).1.1.word c.2.1 = [] ∧
        OnOneStrand (routeTable X (routeTyping X)) (routeTyping X).rail ((respellState p).1.1.word c.2.2)) ∨
      ∃ k, CO c.1 = some k ∧ coreShapeAt (routeTable X (routeTyping X))
        (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
          (routeKeyData X (routeTyping X)).extraTypes) (routeTable X (routeTyping X)).islandLabel k
          ((respellState p).1.1.word c.2.1, (respellState p).1.1.word c.2.2) :=
  fun _ hv _ hr _ hc hL => listOne_owner_cases (routeTable X (routeTyping X))
    (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes)
    (MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed).2.2.2
    (fun _ _ _ h => h) (routeCoreNodup X (routeTyping X)) hv hr hc hL

/-- **No owner of the respelled final state of the replay reads COPY** (Lemma 14.34; the hypothesis `hnocopy` of the
tracked tables): the final state carries the anchor of the route (`routeFinal_good`). -/
theorem routeEnv_hnocopy (x : Input D) (hT : TerminalState (routeTable X (routeTyping X)) (PF x)) :
    ∀ v ∈ (respellState (PF x)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ≠ (routeTable X (routeTyping X)).L.copy :=
  routeNoCopy_terminal X hT (routeFinal_good X d Cp finite x).anchored


/-! ## The starts, the reads and the parts of an entry at the final states -/

local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO
local notation "BD" x:max => routeEnvBd X d Cp finite x

/-- **The starting ends of the walk at an input**: those of the representative starts listed off the labels the nodes
start, the cuts of the circles and the free legs of the respelled final state, at the unary bound of the input. -/
abbrev routeEnvSs (x : Input D) : List CEnd :=
  (startsRepList ((routeEnvNsProgram X).run (respellState (PF x), ((routeEnvCutsRP X).run (BD x, respellState (PF x)),
      (routeEnvLegsRP X).run (respellState (PF x))))) (respellState (PF x))
    ((routeEnvCutsRP X).run (BD x, respellState (PF x))) ((routeEnvLegsRP X).run (respellState (PF x)))).map Prod.fst

/-- **The read lists of the walk at an input**: the reset positions of the ports of the respelled final state. -/
abbrev routeEnvRd (x : Input D) : ℕ → ℕ → List (ℕ × ℕ) :=
  rdOf ((routeEnvRsProgram X).run (respellState (PF x)))

/-- **The free legs of the respelled final state, with representatives giving their starts** (Lemma 14.34):
`legsRP_route` and `legsRP_rep_route` at the programs of the route. -/
theorem routeEnv_legs (x : Input D) :
    (∀ s, s ∈ ((routeEnvLegsRP X).run (respellState (PF x))).map Prod.fst ↔
        LegStart LO TS (routeRail X) (respellState (PF x)) s) ∧
      ∀ sr ∈ (routeEnvLegsRP X).run (respellState (PF x)),
        repStart (respellState (PF x)) sr.2 = (endLetter (routeDeco X (PF x)) (respellState (PF x)) sr.1).2.1 :=
  ⟨(legsRP_route (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeRailP X) X (routeFinal_terminal X d Cp finite x)
      (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
      (routeFinal_labelComponents X d Cp finite x) (routeNTPrograms X).listOne_run TPr (routeEnvPiecesProgram_run X)
      (routeRailProgram_run X)).1,
    legsRP_rep_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
      (routeFinal_labelComponents X d Cp finite x) (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeRailP X)
      (routeNTPrograms X).listOne_run TPr (routeEnvPiecesProgram_run X) (routeRailProgram_run X)⟩

/-- **The cuts of the circles of the respelled final state, by the program at the unary bound** (`cutsRP_route`). -/
theorem routeEnv_cuts (x : Input D) :
    ∀ y, y ∈ ((routeEnvCutsRP X).run (BD x, respellState (PF x))).map Prod.fst ↔
      y ∈ circleCuts LO TS (routeRail X) (respellState (PF x)) :=
  (cutsRP_route (routeEnvPiecesProgram X) (routeNTPrograms X).listOne X (routeFinal_terminal X d Cp finite x)
    (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeNTPrograms X).listOne_run TPr (routeEnvPiecesProgram_run X) (routeEnvO X) (routeEnvBd_spec X d Cp finite x).1).1

/-- **The reset starts of the respelled final state, by the program at the unary bound** (Lemma 14.34,
`stsRouteP_route`). -/
theorem routeEnv_sts (x : Input D) :
    (routeEnvStsProgram X).run (BD x, respellState (PF x)) =
      resetLabelStarts (routeTableSide X).NT (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x)) :=
  stsRouteP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (routeNTPrograms X) (routeEnvb_pos X) (routeEnvLegsRP X)
    (routeEnv_legs X d Cp finite x).1 (routeEnv_legs X d Cp finite x).2 _

/-- **The labels the nodes of the respelled final state start, by the program** (`nsRouteP_route`). -/
theorem routeEnv_ns (x : Input D) :
    ∀ y lab, positionLabel (respellState (PF x)) y = some lab →
      (lab ∈ (routeEnvNsProgram X).run (respellState (PF x), ((routeEnvCutsRP X).run (BD x, respellState (PF x)),
          (routeEnvLegsRP X).run (respellState (PF x)))) ↔
        (routeDeco X (PF x)).NodeStarted (routeTableSide X).NT (respellState (PF x)) lab) :=
  nsRouteP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (routeNTPrograms X) (routeEnvb_pos X) _
    (routeEnv_legs X d Cp finite x).1 (routeEnv_legs X d Cp finite x).2

/-- **The reset positions of the ports of the respelled final state, by the program** (`rsRouteP_route`). -/
theorem routeEnv_rs (x : Input D) :
    ∀ v < (respellState (PF x)).1.2.2.length, ∀ k < (vertexAt (respellState (PF x)) v).2.length,
      routeEnvRd X d Cp finite x v k =
        portResetsOf (routeTableSide X).NT (routeDeco X (PF x)) (respellState (PF x)) v k :=
  rsRouteP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (routeNTPrograms X) (routeEnvb_pos X) (routeEnvLegsRP X)
    (routeEnv_legs X d Cp finite x).1 (routeEnv_legs X d Cp finite x).2

/-- **The starting ends of the walk at an input are a starts list of the respelled final state** (Lemma 14.34;
`positionsRouteP_starts`). -/
theorem routeEnvSs_starts (x : Input D) :
    StartsList (routeTableSide X).NT (routeDeco X (PF x)) (routeRail X) LO TS (respellState (PF x))
      (routeEnvSs X d Cp finite x) :=
  positionsRouteP_starts X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (routeEnvCutsRP X) (routeEnvLegsRP X) (BD x) _
    (routeEnv_ns X d Cp finite x) (routeEnv_cuts X d Cp finite x) (routeEnv_legs X d Cp finite x).1

/-- **The read lists of the walk at an input are read lists of the respelled final state** (Lemma 14.34;
`positionsRouteP_reads`). -/
theorem routeEnvRd_reads (x : Input D) :
    ReadsList (routeTableSide X).NT (routeDeco X (PF x)) (respellState (PF x)) (routeEnvRd X d Cp finite x) :=
  positionsRouteP_reads X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (routeEnvRsProgram X) (routeEnv_rs X d Cp finite x)

/-- **The facts of the tables at the leaves of the owners of the respelled final state** (`keySegFacts_derived_route`
with `routeEnv_hcases`, `routeEnv_hnocopy`). -/
theorem routeEnv_keySegFacts (x : Input D) :
    ∀ v r, (vertexAt (respellState (PF x)) v).1 = .inr r →
      KeySegFacts (routeEx X) (routeTableSide X).NT (routeDeco X (PF x)) HP TL CO (respellState (PF x))
        (routeTableXt X HP) (routeTableBw X) (routeLeafBound X)
        (wcTabW (routeTableSide X).NT (routeEnvb X)
          (derivedExprTables (fun _ => routeRecipeDatum X (PF x)) (routeEnvb X) (respellState (PF x)))
          (respellState (PF x)))
        (iwTabW (routeTableSide X).NT
          (derivedExprTables (fun _ => routeRecipeDatum X (PF x)) (routeEnvb X) (respellState (PF x)))
          (respellState (PF x))) r :=
  keySegFacts_derived_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (route_shapes_at X d Cp finite x) HP (routeNTPrograms X)
    (routeEnvb_pos X) (routeEnv_hcases X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x))
    (routeEnv_hnocopy X d Cp finite x (routeFinal_terminal X d Cp finite x))

/-- **The tables of the tracked nodes of the respelled final state, by the program at the unary bound**
(`trackTablesP_route_full` at the representative starts, `routeEnvLsProgram`). -/
theorem routeEnv_tb (x : Input D) :
    ((routeEnvTbProgram X).run (BD x, respellState (PF x))).Of (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO (routeRail X) (routeEnvb X) (respellState (PF x)) :=
  trackTablesP_route_full X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (route_shapes_at X d Cp finite x) HP (routeNTPrograms X)
    (routeEnvb_pos X) (routeEnvQ X)
    (routeEnv_hcases X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x))
    (routeEnv_hnocopy X d Cp finite x (routeFinal_terminal X d Cp finite x)) (routeEnvO X) (routeRailP X)
    (routeRailProgram_run X) (routeNTPrograms X).listOne (routeNTPrograms X).listOne_run (kdOfTagProgram (routeEnvTagProgram X))
    (kdOfTagProgram_run (routeEnvTagProgram_run X)) (routeEnvLkProgram X)
    (fun _ hv _ hr _ hy => letterKeyProgram_route X (routeEnvPiecesProgram X) (routeNTPrograms X).listOne
      (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x)
      (routeFinal_ownerLabels X d Cp finite x) (routeNTPrograms X).listOne_run TPr (routeEnvPiecesProgram_run X) hv hr hy)
    routeEnvLsProgram (BD x) (routeEnvBd_spec X d Cp finite x).1 (routeEnvLsProgram_run _ _)

/-- **The expression of an entry at an input is the expression of the walk**
(Lemmas 14.34 and 14.37; `routeExprFP_route`). -/
theorem routeEnv_expr (x : Input D) :
    (routeExprFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeNTPrograms X).listOne
        (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) (routeEnvStsProgram X)
        (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x =
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
        (routeRail X) (respellState (PF x))).1 :=
  routeExprFP_route X (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2 x (routeEnvStProgram_run X d Cp finite x)
    (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x)
    (routeFinal_ownerLabels X d Cp finite x) (routeFinal_labelComponents X d Cp finite x) HP (routeNTPrograms X)
    (routeEnvb_pos X) (routeEnvQ X) _ (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X)
    (routeRailProgram_run X) _ (routeNTPrograms X).listOne_run _ (kdOfTagProgram_run (routeEnvTagProgram_run X)) _ _ _
    (routeEnvStsProgram X) (BD x) rfl (routeEnvBd_spec X d Cp finite x).1 (routeEnv_sts X d Cp finite x)
    (routeEnv_keySegFacts X d Cp finite x)

/-- **The compressed program and the table of its address map of an entry at an input** (Lemma 14.34;
`routePcFP_route` at the straight-line program of the keys `routeEnvS`). -/
theorem routeEnv_pc (x : Input D) :
    (routePcFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
        (routeEnvCE X d Cp finite).2).run x =
        compactDecoW (respellState (PF x)) (slpChains (respellState (PF x)) (routeEnvS X d Cp finite x))
          (routeRecipeDatum X (PF x)).cuts ∧
      (routePhiFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
          (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x =
        phiTableW (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x))
          (slpChains (respellState (PF x)) (routeEnvS X d Cp finite x)) (routeRecipeDatum X (PF x)).cuts :=
  routePcFP_route X (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2 x (routeEnvStProgram_run X d Cp finite x)
    (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x)
    (routeFinal_ownerLabels X d Cp finite x) (routeFinal_labelComponents X d Cp finite x) (routeEnvO X)
    (routeEnvKeyProgram X) (BD x) rfl (routeEnvBd_spec X d Cp finite x).1
    (routeEnvS_ok X d Cp finite x (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x))
    (routeEnvS_budget X d Cp finite x (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x))

/-- **The positions with sharing of an entry at an input are the build of the reads of the cut graph of the walk**
(Lemmas 14.34 and 14.37; `positionsRouteP_build` at the starting ends `routeEnvSs` and the read lists `routeEnvRd`). -/
theorem routeEnv_positions (x : Input D) :
    (positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
        (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
        (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
        (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
        (routeEnvCE X d Cp finite).2).run x =
      (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
        (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x)
        (routeEnvRd X d Cp finite x)).build := by
  have hB := (routeEnvBd_spec X d Cp finite x).1
  have h0 := positionsFamilyProgram_run (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
    (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
    (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2 x
  rw [h0, routeEnvStProgram_run]
  have h1 := positionsRouteP_build X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (route_shapes_at X d Cp finite x) HP (routeNTPrograms X)
    (routeEnvb_pos X) (routeEnvQ X) _ (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvCutsRP X)
    (routeEnvLegsRP X) (routeEnvNsProgram X) (routeEnvRsProgram X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X)
    (routeRailProgram_run X) (routeEnvPiecesProgram X) _ _ _ _ _ _ TPr (routeEnvPiecesProgram_run X) (routeNTPrograms X).listOne_run
    (routeNTPrograms X).listOne_run (kdOfTagProgram_run (routeEnvTagProgram_run X)) (BD x) hB (routeEnv_cuts X d Cp finite x)
    (routeEnv_legs X d Cp finite x).1 (routeEnv_ns X d Cp finite x) (routeEnv_rs X d Cp finite x)
    (slsP_route X (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeRailP X) (routeFinal_terminal X d Cp finite x)
      (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
      (routeFinal_labelComponents X d Cp finite x) (routeNTPrograms X).listOne_run TPr (routeEnvPiecesProgram_run X)
      (routeRailProgram_run X) (routeEnvO X) _ hB)
    (tracksP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
      (routeFinal_labelComponents X d Cp finite x) (routeEnvO X) (routeEnvStsProgram X) (BD x) hB
      (routeEnv_sts X d Cp finite x))
    (routeEnv_tb X d Cp finite x)
    (keySegFacts0_route X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
      (route_shapes_at X d Cp finite x) HP
      (routeEnv_hcases X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x))
      (routeEnv_hnocopy X d Cp finite x (routeFinal_terminal X d Cp finite x)))
  kernel_exact h1

/-- **The environment of an entry of the route at an input returns the expression and the compressed program of the
walk** (Lemmas 14.34 and 14.37): the expression of an entry over the compressed program of the cut
graph of the respelled final
state, at the keys `routeEnvS`, the starting ends `routeEnvSs` and the read lists `routeEnvRd`. -/
theorem routeEnvIn_fst (ET : RouteEnvTables X) (x : Input D) (y : List (Fin (textLabelCount (RT)))) :
    ((routeEnvIn X d Cp finite ET).run (x, y)).1 =
      ((routeFamCf X PFf HP (routeEnvS X d Cp finite) x,
        routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
          (routeEnvS X d Cp finite) x), y) := by
  letI := ET.instΛ
  unfold routeEnvIn
  have e1 := routeEnvFP_run_fst (Tb := ET.Tb) (LB := ET.LB) (Gl := ET.Gl) (code := textLabelCode (RT))
      (trProgram := ET.trProgram) (leafP := ET.leafP) (LK := ET.LK) (cupFbP := ET.cupFbP) (capFbP := ET.capFbP) (clP := ET.clP)
      (trFbP := ET.trFbP) (FbW := ET.FbW) (Ks := ET.Ks) (K := ET.K) (T := TLr)
      (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (X := routeEx X)
      (letterP := (routeNTPrograms X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (tl := 𝐭𝐥)
      (tlP := ET.tlP) (htl := ET.htl)
      (act := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (slot0 := ET.slot0) (loProgram := ET.loProgram) (railP := routeRailP X) (hrail := routeRailProgram_dual X)
      (leafFlagP := ET.leafFlagP) (P := routeNTPrograms X) (Q := routeEnvQ X) (O := routeEnvO X) (B0 := couponBound X)
      (nsP := routeEnvNsProgram X) (rsP := routeEnvRsProgram X) (cutsRP := routeEnvCutsRP X) (legsRP := routeEnvLegsRP X)
      (slsProgram := slsProgram) (ttP := routeEnvTtProgram X) (tbP := routeEnvTbProgram X) (piecesP := routeEnvPiecesProgram X)
      (listOneP := (routeNTPrograms X).listOne) (ntOneP := (routeNTPrograms X).listOne)
      (kdP := kdOfTagProgram (routeEnvTagProgram X)) (tlab := (routeTable X (routeTyping X)).transportLabel)
      (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (xt := routeTableXt X (routeReaders_pos X (routeML X))) (bw := routeTableBw X) (Kp := routeLeafBound X)
      (stsP := routeEnvStsProgram X) (nslP := routeEnvNslProgram X) (keyP := routeEnvKeyProgram X) (enc := InputBits D)
      (stP := routeEnvStProgram X d Cp finite) (cB := (routeEnvCE X d Cp finite).1) (eB := (routeEnvCE X d Cp finite).2)
      ET.c₀ x y
  rw [e1]
  have h2 :
      (routeExprFP (L := (routeLetters X).K) (R := routeRd X) (routeNTPrograms X) (routeEnvQ X) (routeEx X)
          (routeNTPrograms X).readLetter
          (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeNTPrograms X).listOne
          (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) (routeEnvStsProgram X)
          (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x =
        (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
          (routeRail X) (respellState (PF x))).1 := by
    kernel_exact routeEnv_expr X d Cp finite x
  have h4 :
      (positionsFamilyProgram (L := (routeLetters X).K) (R := routeRd X) (routeNTPrograms X) (routeEnvQ X) (routeEx X)
          (routeNTPrograms X).readLetter
          (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
          (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
          (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
          (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
          (routeEnvCE X d Cp finite).2).run x =
        (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
          (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x)
          (routeEnvRd X d Cp finite x)).build := by
    kernel_exact routeEnv_positions X d Cp finite x
  rw [h2, (routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2, h4]
  rfl

/-- **The expression of an entry of the route at an input expands closed over the compressed program of the walk**
(Lemma 14.34; `routeEntry_closed`). -/
theorem routeEnv_closed (x : Input D) :
    ∃ (e : OExpr (routeRd X).signature [] []) (ps : List ℕ),
      CExpr.expandVars (routeEx X)
          (eraseDecorated (routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
            (routeEnvS X d Cp finite) x))
          (routeFamCf X PFf HP (routeEnvS X d Cp finite) x) = some (⟨[], [], e⟩, ps) := by
  obtain ⟨e, ps, h⟩ := routeEntry_closed X (InputBits D) (routeEnvStProgram X d Cp finite)
    (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2 x
    (routeEnvStProgram_run X d Cp finite x) (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) HP (routeNTPrograms X) (routeEnvb_pos X) (routeEnvQ X) _
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeRailProgram_run X) _
    (routeNTPrograms X).listOne_run _ (kdOfTagProgram_run (routeEnvTagProgram_run X)) (routeTableXt X HP) (routeTableBw X)
    (routeLeafBound X) (routeEnvStsProgram X) (routeEnvKeyProgram X) (BD x) rfl (routeEnvBd_spec X d Cp finite x).1
    (routeEnv_sts X d Cp finite x) (routeEnv_keySegFacts X d Cp finite x)
    (routeEnvS_ok X d Cp finite x (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x))
    (routeEnvS_budget X d Cp finite x (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x))
    (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
      (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x)).build
  rw [routeEnv_expr, (routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2] at h
  exact ⟨e, ps, h⟩

end Route

end SymPlGH.Record.Direct
