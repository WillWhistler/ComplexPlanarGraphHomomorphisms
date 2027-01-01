module

public import SymPlGH.Util.KernelRw
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataRoute
public import SymPlGH.Even.Direct.Route.RouteEnvRoute
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReadRouteE
public import SymPlGH.Even.Direct.Leaf.LeafUnivProgram
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteReaderHandle
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.MapAddrFlow
public import SymPlGH.Even.Direct.Route.RouteIslandCoreWords
public import SymPlGH.Even.Direct.Route.RouteReplayOccRead
public import SymPlGH.Even.Direct.Route.RouteOccReadText

/-!
# The base of the environment of an entry of the route at the walk of the input

Lemma 14.37: the program of the typing starts of
the family computes the start marks of the walk (`routeEnv_marks`), so the base of the environment of an entry of the
route on the input is the base of the walk at the typed
reading of the tuple, with the typed values of the decorations (`routeEntry_envBase`; `routeEnvIn_base_walk` with
the parts of the environment computed at the input: `routeEnv_expr`, `routeEnv_pc`, `routeEnv_positions`), and the
windows of that base are those of the typed program of the walk (`routeEntry_wins`, from `routeEnvIn_facts`), and the
layers of readers of the expression of the walk have at most `couponArity` letters (`routeEntry_layersLE`), and its
occurrences have the island-aware condition when the recipes of the owners have it (`routeEntry_ho`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms lensOf windowsOf)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

section Layers

variable {n : ℕ} {S : CouponSignature n} {m : ℕ}

/-- **Moving the addresses keeps the layers of readers**: `mapAddr` changes the ports only. -/
theorem layersLE_mapAddr (f : ℕ × Bool → ℕ × Bool) : ∀ c : CExpr S, c.LayersLE m → (c.mapAddr f).LayersLE m
  | .comp a b, ⟨ha, hb⟩ => ⟨layersLE_mapAddr f a ha, layersLE_mapAddr f b hb⟩
  | .tensor a b, ⟨ha, hb⟩ => ⟨layersLE_mapAddr f a ha, layersLE_mapAddr f b hb⟩
  | .select _, h => h
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (closeL : ℕ → Bool)

/-- **Moving the addresses keeps the island-aware condition of the occurrences** (`isIslandC_mapAddr`,
`occReadS_mapAddr`, `occReadNode_mapAddr`). -/
theorem occReadOI_mapAddr (φ : ℕ × Bool → ℕ × Bool) : ∀ c : CExpr S, CExpr.OccReadOI carries (isIslandC closeL) c →
    CExpr.OccReadOI carries (isIslandC closeL) (c.mapAddr φ)
  | .comp f g, h => by
      rcases h with ⟨hi, hs⟩ | hn | ⟨hf, hg⟩
      · exact Or.inl ⟨(isIslandC_mapAddr (closeL := closeL) φ (.comp f g)).trans hi,
          occReadS_mapAddr (carries := carries) φ _ hs⟩
      · exact Or.inr (Or.inl ((occReadNode_mapAddr carries φ f g).trans hn))
      · exact Or.inr (Or.inr ⟨occReadOI_mapAddr φ f hf, occReadOI_mapAddr φ g hg⟩)
  | .tensor f g, ⟨hf, hg⟩ => ⟨occReadOI_mapAddr φ f hf, occReadOI_mapAddr φ g hg⟩
  | .occ _, h => h
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

end Layers

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

attribute [local irreducible] respellState fieldedCheckerboardReplayProgram Program.restrictInput

/-- The typed datum of the route. -/
local notation "RT" => routeTDatum X
/-- The lifted letters of the route. -/
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The rows of list `1` of the table side of the route. -/
local notation "LO" => (routeTableSide X).NT.listOne
/-- The letters of the transport at the core of the route. -/
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
/-- The transport label of the route. -/
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
/-- The cores of the route. -/
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
/-- The final state of the replay of the design at an input. -/
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The final states of the replay of the design. -/
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "HP" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO
/-- The compressed program of the walk at an input. -/
local notation "PFX" x:max => routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite) x
/-- The expression of the walk at an input. -/
local notation "CFX" x:max => routeFamCf X PFf HP (routeEnvS X d Cp finite) x
/-- The shared words of the walk at an input. -/
local notation "WSX" x:max => routeFamWs X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) x
/-- The values of the shared group words at the leaves of a tuple. -/
local notation "VZX" x:max y:max => fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (WSX x)
  (liftLeaf TLr (textLabelCode RT) (EvenProg.outPC TLr (routeEx X) (eraseDecorated (PFX x))) (CFX x) y) h).left
/-- The twists of the decorations from the typing table of the start marks. -/
local notation "KAX" x:max => routeKappaL TLr (routeEx X) (eraseDecorated (PFX x)) (CFX x) (routeFamMk X PFf x) (WSX x)
  (PFX x)
/-- The program of the typing starts of the family. -/
local notation "MKP" => routeTypingMarksFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X)
  (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X)
  (routeEnvNslProgram X) (routeEnvTtProgram X) (routeEnvTbProgram X) (routeNTPrograms X).listOne (InputBits D)
  (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2

/-- **The program of the typing starts of the family computes the start marks of the walk** (Lemmas 14.34 and 14.37;
`routeTypingMarksFamilyP_route` at the respelled final state, with the legs, the labels started by the nodes, the
tracks and the tables of the tracked nodes of the environment). -/
theorem routeEnv_marks (x : Input D) : (MKP).run x = routeFamMarks X (PF x) := by
  kernel_exact routeTypingMarksFamilyP_route X (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2 x (routeEnvStProgram_run X d Cp finite x) (routeFinal_terminal X d Cp finite x)
      (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
      (routeFinal_labelComponents X d Cp finite x) (route_shapes_at X d Cp finite x) (routeEx X)
      (routeTable X (routeTyping X)) HP (routeNTPrograms X) (routeEnvb_pos X) (routeEnvQ X)
      (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X)
      (routeEnvNslProgram X) (routeEnvTtProgram X) (routeEnvTbProgram X) (routeNTPrograms X).listOne (routeNTPrograms X).listOne_run
      (routeEnvBd X d Cp finite x) rfl (routeEnvBd_spec X d Cp finite x).1 (routeEnv_legs X d Cp finite x).1
      (fun lab ⟨y, _, hy⟩ => routeEnv_ns X d Cp finite x y lab hy)
      (tracksP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
        (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
        (routeFinal_labelComponents X d Cp finite x) (routeEnvO X) (routeEnvStsProgram X) (routeEnvBd X d Cp finite x)
        (routeEnvBd_spec X d Cp finite x).1 (routeEnv_sts X d Cp finite x))
      (routeEnv_tb X d Cp finite x) (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])

/-- **The base of the environment of an entry of the route at an input is the base of the walk** (Lemma 14.37): over
tables `ET` whose letter program reads the letters of the expansion and with a positive slot bound, the base
returned by the environment of the input and a tuple is the base of the environment at the typed program of the walk
of the input, at the typed reading of the tuple (the reading of the start marks of the walk, the values of the
shared group words at the leaves of the tuple, the twists of the typing table), with the typed values of the
decorations. -/
theorem routeEntry_envBase (ET : RouteEnvTables X)
    (hloP : ∀ a, ET.loProgram.run a = (routeEx X).letterOf a) (hKs : 1 ≤ ET.Ks) (x : Input D)
    (y : List (Fin (textLabelCount RT))) :
    letI := ET.instΛ
    EvenProg.EnvBase ET.Tb ET.Gl (textLabelCode RT) [] ET.c₀ (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 (PFX x))
      (tdReading (marksReading (routeEx X).letterOf ET.slot0 (routeFamMarks X (PF x)) y (routeFamVals X))
        (routeTD X (routeTyping X)).lo (routeUntyped X (routeTyping X))
        (routeUntyped_readerCount X (routeTyping X) _ _) (VZX x y) (PFX x) 𝔞 (KAX x))
      (lensOf (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 (PFX x))) (typedDecoVals (VZX x y) (PFX x) 𝔞 (KAX x))
      ET.Ks (EvenProg.tdEnv ET.Tb ET.Gl (textLabelCode RT) (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 (PFX x))
        ET.c₀ [] ((routeEnvIn X d Cp finite ET).run (x, y)).2) := by
  letI := ET.instΛ
  have h := routeEnvIn_base_walk (R₀ := routeRd X) (Tb := ET.Tb) (LB := ET.LB) (Gl := ET.Gl) (code := textLabelCode RT)
    (trProgram := ET.trProgram) (leafP := ET.leafP) (LK := ET.LK) (cupFbP := ET.cupFbP) (capFbP := ET.capFbP) (clP := ET.clP)
    (trFbP := ET.trFbP) (FbW := ET.FbW) (Ks := ET.Ks) (K := ET.K) (T := TLr)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (X := routeEx X)
    (letterP := (routeNTPrograms X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X))
    (tl := 𝐭𝐥) (tlP := ET.tlP) (htl := ET.htl) (act := 𝔞) (slot0 := ET.slot0) (loProgram := ET.loProgram)
    (railP := routeRailP X) (hrail := routeRailProgram_dual X) (leafFlagP := ET.leafFlagP) (eI := InputBits D)
    (exprP := (routeExprFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeNTPrograms X).listOne
      (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) (routeEnvStsProgram X)
      (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (PcP := (routePcFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (phiP := (routePhiFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (sharedP := (positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
      (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (origTP := (routeOrigTFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
      (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (origIP := (routeOrigIFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne TL (routeTableBw X) (InputBits D)
      (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (marksProgram := (MKP).comp (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (trLabel := TL) (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (hact := (routeSlotTwistR X).act) (hmul := (routeSlotTwistR X).mul) ET.c₀ (x, y) hloP
    (routeUntyped_readerCount X (routeTyping X) _ _) (fun _ => 1) (routeWord_hlo X)
    (routeUntyped_lo X (routeTyping X) _ _ (routePerm X)) (routeWord_hdual X) (routeWord_hmate X) hKs
    (routeFamVals X) ET.c₀ []
  have hv := routeDecoValsProgram_run (R₀ := routeRd X) (textLabelCode RT) TLr (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) 𝔞 (InputBits D)
    ((routeExprFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeNTPrograms X).listOne
      (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) (routeEnvStsProgram X)
      (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    ((routePcFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    ((routePhiFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    ((positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
      (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    ((MKP).comp (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (x, y)
  rw [hv] at h
  have hw := routeWordVals_getD (code := textLabelCode RT) (T := TLr) (X := routeEx X) (act := 𝔞)
    (hact := (routeSlotTwistR X).act) (hmul := (routeSlotTwistR X).mul)
  simp only [Program.comp_run, projectFirst_run, hw] at h
  rw [routeEnv_positions X d Cp finite x, (routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2,
    routeEnv_expr X d Cp finite x, routeEnv_marks X d Cp finite x] at h
  revert h
  rw_kernel (routeEnvKappa_eq (R₀ := routeRd X) (code := textLabelCode RT) (T := TLr) (X := routeEx X) (act := 𝔞)
    (eraseDecorated (PFX x)) (CFX x) y
    (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
      (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x)).build
    (PFX x) (routeFamMarks X (PF x)))
  intro h
  kernel_exact h

/-- **The windows of the base returned by the environment are those of the typed program of the walk** (Lemma 14.37;
the fact `hwins` of the island hook of the walk): at an input and a tuple, the windows of the typed decorated
program of the walk of the input at the bound `K` of the tables (`routeEnvIn_facts`). -/
theorem routeEntry_wins (ET : RouteEnvTables X) (x : Input D) (y : List (Fin (textLabelCount RT))) :
    letI := ET.instΛ
    ((routeEnvIn X d Cp finite ET).run (x, y)).2.2.1 =
      windowsOf ET.K (eraseDecorated (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 (PFX x))) := by
  letI := ET.instΛ
  have h := routeEnvIn_facts (Tb := ET.Tb) (LB := ET.LB) (Gl := ET.Gl) (code := textLabelCode RT)
    (trProgram := ET.trProgram) (leafP := ET.leafP) (LK := ET.LK) (cupFbP := ET.cupFbP) (capFbP := ET.capFbP) (clP := ET.clP)
    (trFbP := ET.trFbP) (FbW := ET.FbW) (Ks := ET.Ks) (K := ET.K) (T := TLr)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (X := routeEx X)
    (letterP := (routeNTPrograms X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X))
    (tl := 𝐭𝐥) (tlP := ET.tlP) (htl := ET.htl) (act := 𝔞) (slot0 := ET.slot0) (loProgram := ET.loProgram)
    (railP := routeRailP X) (hrail := routeRailProgram_dual X) (leafFlagP := ET.leafFlagP) (eI := InputBits D)
    (exprP := (routeExprFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeNTPrograms X).listOne
      (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) (routeEnvStsProgram X)
      (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (PcP := (routePcFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (phiP := (routePhiFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (sharedP := (positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
      (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (origTP := (routeOrigTFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
      (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (origIP := (routeOrigIFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne TL (routeTableBw X) (InputBits D)
      (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (marksProgram := (MKP).comp (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (trLabel := TL) (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    ET.c₀ (y := (x, y)) (c := ((routeEnvIn X d Cp finite ET).run (x, y)).1.1.1)
    (P := ((routeEnvIn X d Cp finite ET).run (x, y)).1.1.2) (y' := ((routeEnvIn X d Cp finite ET).run (x, y)).1.2)
    (b := ((routeEnvIn X d Cp finite ET).run (x, y)).2) (by simp only [Prod.mk.eta]; kernel_refl)
  obtain ⟨hP, -, hw, -⟩ := h
  simp only [Program.comp_run, projectFirst_run] at hP
  rw [routeEnv_positions X d Cp finite x, (routeEnv_pc X d Cp finite x).1] at hP
  exact hw.trans (congrArg (fun P => windowsOf ET.K (eraseDecorated (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 P)))
    hP.symm)

/-- **The layers of readers of the expression of the walk of an input have at most `couponArity` letters**
(Section 14): the expression is the compiled expression of the respelled state with its ports moved
(`routeExpr_decoFinalW`), whose layers are those of the nodes of list `1` of the catalogue (none) and of the compiled
caps of the cuts (`layersLE_compressReplayC`, `layersLE_catalogue_listOneNode`, `layersLE_cutCap`). -/
theorem routeEntry_layersLE (x : Input D) : (CFX x).LayersLE (couponArity (routeRd X).signature) := by
  unfold routeFamCf
  rw [routeExpr_decoFinalW]
  exact layersLE_mapAddr _ _ (layersLE_compressReplayC le_rfl _ (routeTableSide X).NT (fun _ _ _ _ => trivial)
    _ _ _ _ _ _
    (fun _ => layersLE_cutCap _ _ _))

/-- **The expression of the walk of an input has the island-aware condition of the occurrences**
(Lemmas 14.34 and 14.37; the field `ho` of the data of an entry): the expression is the compiled expression of the
respelled state with its ports moved (`routeExpr_decoFinalW`, `occReadOI_mapAddr`); the compiled expression has the
condition at every node (`occReadOI_compressReplayC`, `occReadOI_nodeExprC`): the nodes of list `1` are identities
(`routeTableSide_listOneNode`) and the recipes of the owners have it (`hrec`). -/
theorem routeEntry_ho (carriesC : Fin (routeRd X).signature.coupons → Bool) (closeL : ℕ → Bool) (x : Input D)
    (hrec : ∀ v ∈ (respellState (PF x)).1.2.2, ∀ r, v.1 = .inr r →
      RecipeOI carriesC (isIslandC closeL) ((routeDeco X (PF x)).raOf (respellState (PF x)))
        (couponExpr (routeTableSide X).NT (compressWords (routeDeco X (PF x)).progOf (routeDeco X (PF x)).addrOf
          (respellState (PF x))))
        (decoCapOf (routeTableSide X).NT (routeDeco X (PF x)) (respellState (PF x))) r) :
    CExpr.OccReadOI carriesC (isIslandC closeL) (CFX x) := by
  unfold routeFamCf
  rw [routeExpr_decoFinalW]
  refine occReadOI_mapAddr carriesC closeL _ _ (occReadOI_compressReplayC carriesC (isIslandC closeL) _ _ _ _ _ _ _ _
    fun v hv => occReadOI_nodeExprC carriesC (isIslandC closeL) _ _ _ _ _ _ _ v ?_ (hrec v hv))
  intro l _ _
  rw [routeTableSide_listOneNode X]
  trivial

end Route

end SymPlGH.Record.Direct
