module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOracleAt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleRouteAt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleNil
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefWords
public import SymPlGH.Even.Direct.WordNodesOffsets

/-!
# The strip values of the oracle of the base of an entry of the route are read by reference

See Lemma 14.37, at the lifts of the letters (Lemma 14.37).

At every strip table of the expression of the walk of an entry of the route at an input, the oracle of the base of the
walk (`routeBaseOr`) is the strip value of one typed copy of a node `n` and its genuine dual (`stripVal`; the split
merged value of a nonempty node, `CutGraph.routeStrips_stripOracle_routeAt`, and of an empty node,
`tdOracleL_normTurns_strip_nil`), and
the strip word of the coupon is the word of the letters of `n`: the target of the strip entry is the left outer word
`F`, the enlarged leg and `Fᵛ` (`CutGraph.routeStrip_ports`), so the entry carries the strip word of `F`
(`RouteIslandC.stripOf_of_target`), and `n` reads `F` (`keyWords_of_letters`), the strip word of its typed copy read in
the untyped letters of the typed letters (`stripWord_typed`). So the oracle reads the strips by reference at every word
node of the expression (`routeEntry_stripRefShapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains)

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
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

attribute [local irreducible]
  CExpr.AddrsIn Program.restrictInput fieldedCheckerboardReplayProgram respellState Program.comp Program.fanout
  Program.transport projectFirst projectSecond

/-- The typed datum of the route. -/
local notation "RT" => routeTDatum X
/-- The rows of list `1` of the table side of the route. -/
local notation "LO" => (routeTableSide X).NT.listOne
/-- The letters of the transport at the core of the route. -/
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
/-- The transport label of the route. -/
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
/-- The cores of the route. -/
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
/-- The leaf labels of the cores of the route. -/
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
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
/-- The merged table of the walk at an input, split by the kinds of its word nodes. -/
local notation "TMX" x:max => routeFamTm X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite) x
/-- The group words of the merged table of the walk at an input. -/
local notation "WOX" x:max => routeFamWo X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite) x

/-- **The strip values of the oracle of the base of an entry of the route are read by reference**
(Lemma 14.37): at every
word node of the expression of the walk at an input, at every tuple, the value of the oracle of the base at a strip
table is the strip value of a typed copy of a node and its genuine dual, the node carrying the strip word of the coupon,
for data `DI` of the island cores at the table side of the route whose strip labels contain the island strips (`hDs`)
and a reading `wl` of the typed letters through their untyped letters (`hwl`). -/
theorem routeEntry_stripRefShapes (x : Input D) (y : List (Fin (textLabelCount RT))) (leafFlag : ℕ → Bool)
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated (PFX x)) (CFX x) = some (E, ps))
    {M : MoritaLines RT (routeTD_laws X (routeTyping X))} {states : Set MacroState}
    (DI : RouteIslandC (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))
      (routeTwist X (routeTyping X)) M (routeRail X) (routeTableSide X).table (routeTable X (routeTyping X))
      (routeTableSide X).NT states)
    (hDs : ∀ l, routeStripL X l = true → DI.stripL l = true)
    (wl : Letter → Fin (routeRd X).letters)
    (hwl : ∀ z l, wl (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X) z l) =
      (routeEx X).letterOf z) :
    ShapesAt (R := routeRd X) (fun c' off' => StripRefAt (eraseDecorated (PFX x))
      (typedDecoProgram (routeTL X) (routeEx X).letterOf
        (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PFX x))
      wl (routeStripL X) DI.stripOf c' (routeBaseOr X (PFX x) (CFX x) (TMX x) (WOX x) leafFlag y off')) (CFX x) 0 := by
  have hT := routeFinal_terminal X d Cp finite x
  have hprobes := routeFinal_probes X d Cp finite x
  have typed := routeFinal_typed X d Cp finite x
  have hlabels := routeFinal_ownerLabels X d Cp finite x
  have hLC := routeFinal_labelComponents X d Cp finite x
  have hcaps : PureCapsAt (routeRail X) (PF x) := (route_shapes_at X d Cp finite x).pure_caps
  have hcups := routeCupsOffAt X d Cp finite x
  have hS := routeEnvS_ok X d Cp finite x hT hprobes typed hlabels
  have hss := routeEnvSs_starts X d Cp finite x
  have hrd := routeEnvRd_reads X d Cp finite x
  have mate := tablePerm_dual D DL DR C X.fixed X.finite
  set val : ℕ → (RT).Perms := fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (WOX x)
    (liftLeaf (routeTL X) (textLabelCode RT) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (PFX x)))
      (CFX x) y) m).left with hvdef
  have hval : val 0 = 1 := by
    rw [hvdef]
    unfold routeFamWo routeFamMerged
    refine pairValue_left_zero (routeSlotTwistR X).act (routeSlotTwistR X).mul ?_ _
    exact routeMerged_words_zero _ _ _ _ _ _ (build_words_zero _)
  have key := CutGraph.routeStrips_stripOracle_routeAt X hT hprobes typed hlabels hLC (route_shapes_at X d Cp finite x)
    hcups HP hS TPr hss hrd val hval
  have hex := wordNodesFit_expands (T := routeTL X) (X := routeEx X) (ws := eraseDecorated (PFX x)) (CFX x) 1 0 hE
  have hletM := routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups HP hS TPr hss hrd (routeTL X) 1
  have hkd := wordNodesFit_kinds_self (routeStripL X) TL (routeTL X) (routeEx X) (eraseDecorated (PFX x)) 1 (CFX x)
  have hlt := wordNodesFit_lt_nWord (routeTL X) (routeEx X) (eraseDecorated (PFX x)) 1 (CFX x)
  refine shapesAt_of_wordNodesFit (routeTL X) (routeEx X) (eraseDecorated (PFX x)) ?_ 1 (CFX x) 0
    (WordNodesFit.and 1 _ 0 (WordNodesFit.and 1 _ 0 (WordNodesFit.and 1 _ 0 (WordNodesFit.and 1 _ 0 key hex) hletM)
      hkd) hlt)
  rintro ρ J off ⟨⟨⟨⟨hk1, hex1⟩, hlet1⟩, hkd1⟩, hlt1⟩
  cases J with
  | table l a b =>
      intro hsl
      obtain ⟨n, hlk, hsp⟩ := hk1 l a b rfl hsl
      obtain ⟨E', ps', hE'⟩ := hex1
      have hoff : off < nWord (CFX x) := hlt1 trivial
      have hk3 : (wordKinds (routeStripL X) TL (CFX x)).getD off 0 = 3 := by
        rw [hkd1]
        simp [wordKinds, hsl, routeStripL_ne_transportLabel X hsl]
      -- the value of the oracle at the strip
      have hv : ∃ l₁ : Equiv.Perm (ClassVariant D DL DR C),
          routeBaseOr X (PFX x) (CFX x) (TMX x) (WOX x) leafFlag y off =
            stripVal ((PFX x).len n) (typedAddr n l₁) 1 true (typedAddr n l₁) 1 (!true) := by
        unfold routeBaseOr
        have e0 := routeOracleExt_of_lt (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table (routeTL X)
          (fun l a => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X) l a) (eraseDecorated (PFX x))
          (PFX x) (TMX x) val leafFlag (CFX x) hoff
        by_cases hn : (PFX x).len n = 0
        · refine ⟨1, e0.trans ((tdOracleL_normTurns_strip_nil (routeTL X) (routeEx X).letterOf
            (fun l a => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X) l a) (PFX x) _ _ val hval _
            off n hlk hk3 hn).trans ?_)⟩
          simp only [stripVal, hn, ↓reduceIte, Bool.not_true]
        · refine ⟨ρ, e0.trans ((hsp hn).trans ?_)⟩
          simp only [stripVal, hn, ↓reduceIte, Bool.not_true]
      obtain ⟨l₁, hv⟩ := hv
      -- the strip word
      obtain ⟨A, F, ha, hb, hr⟩ := CutGraph.routeStrip_ports X hE' hsl
      obtain ⟨e', he', rfl⟩ := table_of_expandVars hE'
      have hsof := DI.stripOf_of_target (F := F) (hDs l hsl) he' (by rw [hb, ha])
      have hwp : turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (PFX x)) (.table l a b) =
          readSlots e' := by
        erw [turnCoords_table_eq, he']
        rfl
      have hlet := (decoSelLetters_of_nodeLetterFit (routeEx X) (eraseDecorated (PFX x)) _ _ (PFX x) hlet1 hE'
        hwp).trans hr
      rw [hlk] at hlet
      obtain ⟨k1, -⟩ := keyWords_of_letters (routeEx X).letterOf (PFX x) n (0 : ℕ) hlet
      have hsw := stripWord_typed (routeTL X) (routeEx X).letterOf
        (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (routeTL_mate X)
        (routeTypedLetter_dual (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) mate) wl hwl (PFX x) n l₁
      simp only [List.map_map] at k1
      refine ⟨typedAddr n l₁, true, 1, 1, ?_, ?_⟩
      · rw [hv, len_typedAddr_deco (routeTL X) (routeEx X).letterOf
          (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PFX x) (routeTL_mate X)
          (routeTypedLetter_dual (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) mate)]
      · rw [hsof, hsw]
        exact congrArg some k1.symm
  | identity _ => trivial
  | cup _ => trivial
  | cap _ => trivial
  | occ _ => trivial
  | read _ => trivial
  | select _ => trivial
  | comp _ _ => trivial
  | tensor _ _ => trivial

end Route

end SymPlGH.Record.Direct
