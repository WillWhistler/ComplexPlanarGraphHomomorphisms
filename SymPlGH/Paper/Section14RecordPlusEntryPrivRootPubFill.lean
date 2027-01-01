module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsKit
public import SymPlGH.Paper.Section14RecordZstarGateFilled
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesConcrete

/-!
# The public tuple of a private tuple at a closed record of the run (Lemma 14.37)

At a closed record at the end of the run, the public tuple of a private tuple of the evaluation expression
(`pubFill`) has one label per variable of `D⁺`, carries the forced values of the comparison and fills the private tuple
back, and when the private tuple reads in range so does the public one at every reader variable of `D⁺`: every such
variable is kept by the sites (`kit_some_mem_siteFrom_of_varLetters`), its private copy reads the same letter
(`kit_varKinds_privVarOf`), and the public tuple carries there the label of the private tuple (`privPubFill_facts`).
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
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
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

set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge


set_option maxHeartbeats 4000000 in
/-- **The public tuple of a private tuple in range** at a closed record of the run: it has one label per variable of
`D⁺`, carries the forced values, fills the private tuple back, and reads in range at every reader variable of `D⁺`. -/
theorem privPubFill_facts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (dflt : Fin 𝐝) (t : List (Fin 𝐝))
    (ht : ReadsRange (𝐞𝐯) t) :
    ((pubFill dflt (𝐬𝐫𝐜𝐬) (𝐬𝐫𝐜𝐬𝐅) t).length = nVars (𝐃𝐩) ∧ ForcedOK (𝐬𝐫𝐜𝐬𝐅) (pubFill dflt (𝐬𝐫𝐜𝐬) (𝐬𝐫𝐜𝐬𝐅) t) ∧
      fillTuple dflt (𝐬𝐫𝐜𝐬) (pubFill dflt (𝐬𝐫𝐜𝐬) (𝐬𝐫𝐜𝐬𝐅) t) t = t ∧
      ∀ (v : ℕ) (a' : Fin (𝐐).R.letters), (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
        ∃ yv : Fin 𝐝, (pubFill dflt (𝐬𝐫𝐜𝐬) (𝐬𝐫𝐜𝐬𝐅) t)[v]? = some yv ∧ yv.val < (𝐐).R.readerCount a') ∧
      t.length = (𝐬𝐫𝐜𝐬).length := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, hs0, ht0⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨eP, psP, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  have hEPs : (CExpr.expandVars (𝐐).X (𝐰𝐬) (𝐃𝐩)).isSome := Option.isSome_iff_exists.mpr ⟨_, hEP⟩
  obtain ⟨E', ps', hE', hsl, hfl, -, -⟩ := matchAt_plusWith_evalWith_kit X (𝐫𝐤) hK r hinv.backward hwt hcov eP psP hEP
  have hsep := sitesSeparate_siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (kitForced X (routeBlocks X) (routeBanks X)) ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))
    (𝐃𝐩) (𝐞𝐯)
  have hkE := CExpr.length_varKinds _ _ _ hE'
  have hkP := CExpr.length_varKinds _ _ _ hEP
  have htl : t.length = (𝐬𝐫𝐜𝐬).length := by
    rw [ht.1]
    exact hkE.trans hsl.symm
  obtain ⟨hyl, hyF, hfill, hyS, -⟩ := pubFill_spec dflt hsep t htl
  refine ⟨⟨hyl.trans (hfl.trans hkP.symm), hyF, hfill, fun v a' hk => ?_⟩, htl⟩
  obtain ⟨x₀, hx₀⟩ := exists_varLetters_of_kind (𝐃𝐩) 0 0 v hk
  rw [Nat.zero_add] at hx₀
  have hkept := kit_some_mem_siteFrom_of_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
    hK r hinv.backward (fun l : ℕ => l = plusTrLabel X 𝐑) hcov hsQ hsP hEPs hx₀
  have hk' : (CExpr.varKinds (𝐞𝐯))[Record.privVarOf (𝐬𝐫𝐜𝐬) v]? = some (some a') := kit_varKinds_privVarOf X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
    hK r hinv.backward more hmore (fun l : ℕ => l = plusTrLabel X 𝐑) hwt hcov hsQ hsP hEP hkept hk
  have hj : (𝐬𝐫𝐜𝐬)[Record.privVarOf (𝐬𝐫𝐜𝐬) v]? = some (some v) := privVarOf_spec hkept
  have hv := hyS _ v hj
  have hjl : Record.privVarOf (𝐬𝐫𝐜𝐬) v < t.length := by
    rw [htl]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hr := ht.2 _ a' hk'
  rw [List.getElem?_eq_getElem hjl] at hr hv
  exact ⟨_, hv, by simpa using hr⟩

end Kit

end SymPlGH.Paper.Section14Record
