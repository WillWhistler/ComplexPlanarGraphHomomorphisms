module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootRouteLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesSlotLettersKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesKit

/-!
# The turn tuple of the private oracle at the values of the decorations at the route kit (Section 14.10, Step
'decorations'; Lemma 14.37)

At a closed record at the end of the run, the converted tuple carries at the private copy of every variable of `D⁺`
a slot of its reader (`rangeAt_privVarOf_outcome`): its label there is the label of the public tuple at the variable
(`getElem?_fillTuple_privVarOf`), and the copy has the letter of the variable (`kit_varStart_privVarOf_varLetters`).
So the turn tuple read from the turn oracle of the converted tuple is at the values of the decorations
(`privTurnValues_route`), when every reference slot is labelled at a private copy of a variable of `D⁺` or at an added
variable, with a bijection following its value from a typed letter of its start variable to the sort of its letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬" => renameMembers (· + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
  (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐏𝐩" => Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐍𝐩" => Record.publicN (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐏" => Record.publicLeaf (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r yP
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐐" => leafOfList (concHτ X).act (concHτ X).mul (𝐕𝐪)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬𝐪" => renameMembers (· + (𝐏𝐪).length)
  (privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝𝐏" => coordKind (concTL X) (outPC (concTL X) (𝐐).X (𝐰𝐬)) a₀ (𝐃𝐩) psC
set_option hygiene false in
local notation "𝐭𝐅" => (concTL X).liftTabF I laws (concReaders X) (𝐐).X (𝐰𝐬) couponOutL
set_option hygiene false in
local notation "𝐭𝐅𝐫" => (concTL X).liftTabF I laws (concReaders X) (𝐗) (𝐰𝐬𝐩) couponOutL

/-- **The converted tuple is in range at the private copy of every variable of `D⁺`**, at a closed record at the end of
the run, at a public tuple in range. -/
theorem rangeAt_privVarOf_outcome {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩))
    (hyC : ∀ (v : ℕ) (a' : Fin (𝐐).R.letters), (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
      ∃ yv : Fin 𝐝, yP[v]? = some yv ∧ yv.val < (𝐐).R.readerCount a')
    {u : ℕ} {x₀ : ℕ × ℕ} (hu : (x₀, u) ∈ varLetters (𝐃𝐩) 0 0) :
    RangeAt (𝐞𝐯) (𝐲𝐩) (Record.privVarOf (𝐬𝐫𝐜𝐬) u) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, hs0, ht0⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨eP, psP, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  have hmem := kit_some_mem_siteFrom_of_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
    (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward (fun l : ℕ => l = plusTrLabel X 𝐑) hcov hsQ
    (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) hu
  have hb := (varLetters_bounds (𝐃𝐩) 0 0 x₀ u hu).2.2.2
  rw [Nat.zero_add] at hb
  have hy := getElem?_fillTuple_privVarOf dflt (𝐬𝐫𝐜𝐬) yP w hmem (by rw [hyl]; exact hb)
  obtain ⟨-, -, a'', ha''⟩ := varKinds_of_varLetters (𝐃𝐩) 0 0 hu
  rw [Nat.sub_zero] at ha''
  obtain ⟨yv, hyv, hlt⟩ := hyC u a'' ha''
  refine ⟨yv, by rw [hy, hyv], fun a ha => ?_⟩
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hst := kit_varStart_privVarOf_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
    (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore (fun l : ℕ => l = plusTrLabel X 𝐑) hwt
    hcov hsQ (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) hu a 0
  -- both starts are read at reader variables with lifts
  have hlP : ∀ (X' : CompressedExpansion (𝐐).R.signature) (ws' : WordProgram) (c : CExpr (𝐐).R.signature) (v : ℕ)
      (b : Fin (𝐐).R.letters), (CExpr.varKinds c)[v]? = some (some b) →
      ∃ l, (varLifts (concTL X) (outPC (concTL X) X' ws') 1 c)[v]? = some (some l) := by
    intro X' ws' c v b hb'
    have hkv := varKinds_eq_offsets (concTL X) X' ws' c
    have hvl : v < (CExpr.liftOffsets (concTL X) X' ws' c).length := by
      rw [← List.length_map (f := Prod.fst)]
      erw [← hkv]
      exact (List.getElem?_eq_some_iff.mp hb').1
    obtain ⟨⟨o, π⟩, hx⟩ : ∃ z, (CExpr.liftOffsets (concTL X) X' ws' c)[v]? = some z :=
      ⟨_, List.getElem?_eq_getElem hvl⟩
    have ho : o = some b := by
      have := hb'
      erw [hkv, List.getElem?_map, hx] at this
      simpa using this
    subst ho
    exact ⟨π * 1, by rw [varLifts_eq_offsets (concTL X) X' ws' c 1, List.getElem?_map, hx]; rfl⟩
  obtain ⟨l₁, hl₁⟩ := hlP (𝐐).X ((𝐂𝐚).plusProgram r.program ++ more) (𝐞𝐯) _ a ha
  obtain ⟨l₂, hl₂⟩ := hlP (𝐐).X ((𝐂𝐚).plusProgram r.program) (𝐃𝐩) u a'' ha''
  have e1 : varStart (concTL X) (outPC (concTL X) (𝐐).X ((𝐂𝐚).plusProgram r.program ++ more)) a (𝐞𝐯)
      (Record.privVarOf (𝐬𝐫𝐜𝐬) u, 0) = (l₁, a) := by
    unfold varStart
    erw [ha, hl₁]
  have e2 : varStart (concTL X) (outPC (concTL X) (𝐐).X ((𝐂𝐚).plusProgram r.program)) a (𝐃𝐩) (u, 0) = (l₂, a'') := by
    unfold varStart
    erw [ha'', hl₂]
  have haa : a = a'' := by
    have := congrArg Prod.snd ((e1.symm.trans hst).trans e2)
    exact this
  rw [haa]
  exact hlt

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge

set_option hygiene false in
local notation "𝐥𝐢𝐟𝐭𝐬𝐪" => routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X)
  (eraseDecorated (𝐏𝐪)) (𝐞𝐯)
set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) (𝐥𝐢𝐟𝐭𝐬𝐪) (𝐏𝐪) (𝐞𝐯) 0
set_option hygiene false in
local notation "𝐂𝐘" => prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
local notation "𝐕𝐕" => (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul]
  Equiv.Perm 𝐕

set_option maxHeartbeats 4000000 in
attribute [local irreducible] plusCore plusTD in
/-- **The turn tuple of the private oracle at a closed record of the run is at the values of the decorations** (Step
'decorations'), in the form of the hypotheses `ht` and `hwc` of
`privRoot_hO_route_leafValues`: at an input printing the evaluation expression with the decorated program of its walk
(`Record.privP0I`), the oracle table of the evaluation expression over the copies, the values of the decorations, twists
and marks printed from the private values `𝐕𝐪` and the tokens, at the converted tuple, the turn tuple read from the turn
oracle of the tuple (`plusTupOr`) is at the values `turnValue` of the base of leaves of the private values, at the
variables `svOf` of the labels of the turn data, every reference slot accepted, for every list of turn coordinates of
the length `nTurns`, when the filler is in range at the added variables, and at every reference slot the label is `(v,
0)` for the private copy `v` of a variable of `D⁺` or an added variable `v`, and a bijection following the value of the
slot carries a typed letter of the leaf of the reader of `v` to a typed letter of the sort of the letter of the slot. -/
theorem privTurnValues_route {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩))
    (hyC : ∀ (v : ℕ) (a' : Fin (𝐐).R.letters), (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
      ∃ yv : Fin 𝐝, yP[v]? = some yv ∧ yv.val < (𝐐).R.readerCount a')
    {Ctx : Type} (cb : BitEncoding Ctx)
    (exprDecoP : Program Ctx (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) cb
      (prodBitEncoding compressBits decoProgramBits))
    (letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB)
    (letter_run : ∀ x, letterP.run x = ((𝐗).letterOf x).val)
    (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) 𝐂𝐘 (listBitEncoding (valB 𝐕𝐕)))
    (MP : Program (Ctx × List (Fin 𝐝)) ℕ 𝐂𝐘 SymPlGH.Record.Direct.CompileProg.NB)
    (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) 𝐂𝐘 (listBitEncoding ctokenBits))
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram 𝐂𝐘 (listBitEncoding wordNodeBits))
    (pdP : Program (Ctx × List (Fin 𝐝)) DecoProgram 𝐂𝐘 decoProgramBits)
    (turnsP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ)) 𝐂𝐘
      (listBitEncoding (prodBitEncoding SymPlGH.Record.Direct.CompileProg.NB
        (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) SymPlGH.Record.Direct.CompileProg.NB))))
    (leafFP : Program ℕ Bool SymPlGH.Record.Direct.CompileProg.NB SymPlGH.Record.Direct.CompileProg.BB)
    (hleafC : ∀ l, leafFP.run l = coreLeafL (𝐤) l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x' : Ctx)
    (hrun : exprDecoP.run x' = ((𝐞𝐯), (𝐏𝐪)))
    (hturnsR : turnsP.run (x', 𝐲𝐩) = privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X)
      (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
        (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
    (hLv : LvP.run (x', 𝐲𝐩) = 𝐕𝐪) (hM : MP.run (x', 𝐲𝐩) = (𝐏𝐪).length) (htok : tokP.run (x', 𝐲𝐩) = (𝐞𝐯).tokens)
    (hws : wsP.run (x', 𝐲𝐩) = eraseDecorated (𝐏𝐪)) (hpd : pdP.run (x', 𝐲𝐩) = 𝐏𝐪)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    (NT : NodeTables (plusRD X 𝐑 𝐱).signature)
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    (hfol : ∀ (m : ℕ) (dl : ℕ × DecoLetter), m < nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) → (𝐝𝐚𝐭𝐚)[m]? = some (.inl dl) →
      (dl.2.2.1.2 = 0 ∧ ∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
        (x₀, dl.2.2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
        LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a ∧
        Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m) a a' ∧
        (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1)) ∧
      ((∃ (u : ℕ) (x₁ : ℕ × ℕ), (x₁, u) ∈ varLetters (𝐃𝐩) 0 0 ∧ dl.2.2.1.1 = Record.privVarOf (𝐬𝐫𝐜𝐬) u) ∨
        (𝐬𝐫𝐜𝐬)[dl.2.2.1.1]? = some none))
    (hw : ∀ j, (𝐬𝐫𝐜𝐬)[j]? = some none → RangeAt (𝐞𝐯) w j)
    {wc : List ℕ} (hwc : wc.length = nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯)) :
    TurnValuesAt (TurnRefOK (fun _ => true) (𝐝𝐚𝐭𝐚)) (𝐤𝐢𝐧𝐝) wc ps' (svOf (𝐝𝐚𝐭𝐚))
      (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐)) (turnLit (𝐝𝐚𝐭𝐚)) (𝐲𝐩)
      (oracleTurns (fun a => readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐱) a)
        (decoAlg (typedDecoProgram (concTL X) (plusLo X 𝐑 𝐱) (concTl X) (exprDecoP.run x').2)
          (tdReading (marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X (routeBlocks X) (routeBanks X))
              ((privTupMarksP X (routeBlocks X) (routeBanks X) cb tokP).run (x', 𝐲𝐩)) (𝐲𝐩) vals₀)
            (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
            (fun h => ((privTupVzP X (routeBlocks X) (routeBanks X) cb LvP).run (x', 𝐲𝐩)).getD h 1)
            (exprDecoP.run x').2 (plusAct X 𝐑 𝐱)
            (fun i => ((privTupKappaP X (routeBlocks X) (routeBanks X) cb letterP letter_run LvP tokP wsP pdP).run
              (x', 𝐲𝐩)).getD i 1)))
        (plusTupOr X 𝐑 𝐱 (plusIslandTableI X (routeBlocks X) (routeBanks X)) (routeRail X) cb exprDecoP turnsP
          (privTupTvP X (routeBlocks X) (routeBanks X) cb LvP MP) leafFP x' (𝐲𝐩)) (𝐞𝐯) 0) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, -, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  obtain ⟨more, hmore⟩ := rec_hws (X := X) (B := routeBlocks X) (V := routeBanks X) (cb := cb)
    (exprDecoP := exprDecoP) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hflat x' hrun
  rw [hrun] at hmore
  have hports := rec_hports (X := X) (B := routeBlocks X) (V := routeBanks X) (cb := cb) (exprDecoP := exprDecoP)
    (𝐫𝐤) (𝐬𝐭) r hcov hwt x' hrun
  rw [hrun] at hports
  have hE₀ := rec_hE₀ (X := X) (B := routeBlocks X) (V := routeBanks X) (cb := cb) (exprDecoP := exprDecoP)
    (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hflat hwt hcov x' hrun hE
  have hfit := kit_hfit_eval X cb exprDecoP Cp.tagPeriod hinv hplus hcl NT (routeBlocks X).wl
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) hflat hY (plusSlot0 X (routeBlocks X) (routeBanks X))
    (privTupVzP X (routeBlocks X) (routeBanks X) cb LvP)
    (privTupKappaP X (routeBlocks X) (routeBanks X) cb letterP letter_run LvP tokP wsP pdP)
    (privTupMarksP X (routeBlocks X) (routeBanks X) cb tokP) turnsP turnsP
    (privTupTvP X (routeBlocks X) (routeBanks X) cb LvP MP) (privTupTvP X (routeBlocks X) (routeBanks X) cb LvP MP)
    leafFP hleafC vals₀ x' (𝐲𝐩) (plusSlot0_val X (routeBlocks X) (routeBanks X)) hrun hturnsR hE₀
  unfold plusTupOr at hfit
  rw [hrun] at hfit
  have hlen := length_turnDataL_shift_of_fits (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X)
    (concReaders X) (eraseDecorated (𝐏𝐪)) (𝐏𝐪) (turnsP.run (x', 𝐲𝐩))
    (fun k => ((privTupTvP X (routeBlocks X) (routeBanks X) cb LvP MP).run (x', 𝐲𝐩)).getD k 1)
    (fun l => leafFP.run l) (𝐞𝐯) (fun a => readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐱) a) (concTl X) _ (𝐰𝐬𝐩) _
    (𝐏𝐪).length hfit
  rw [hturnsR] at hlen
  have hmT : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (𝐝𝐚𝐭𝐚)[m]? = some (.inl dl) → m < nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) :=
    fun m dl hm => lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hm).1 hlen
  have key := plusTupOr_turnValuesAt_follows X (routeBlocks X) (routeBanks X) cb exprDecoP letterP letter_run LvP MP
    tokP wsP pdP turnsP leafFP (plusSlot0 X (routeBlocks X) (routeBanks X)) vals₀ x' (𝐲𝐩) hrun hturnsR hLv hM htok hws
    hpd hmore hports hE wc
    (fun m dl hm => by
      rcases (hfol m dl (hmT m dl hm) hm).2 with ⟨u, x₁, hu, hv⟩ | hadd
      · rw [hv]
        exact rangeAt_privVarOf_outcome X H h dflt yP w hyl hyC hu
      · obtain ⟨wv, hwv, hwr⟩ := hw _ hadd
        have hwl : dl.2.2.1.1 < w.length := (List.getElem?_eq_some_iff.mp hwv).1
        exact ⟨wv, by rw [getElem?_fillTuple_added dflt (𝐬𝐫𝐜𝐬) yP w hadd hwl, hwv], hwr⟩)
    (hlen.trans hwc.symm) (fun m dl hm => (hfol m dl (hmT m dl hm) hm).1)
  exact key

end Kit

end SymPlGH.Paper.Section14Record
