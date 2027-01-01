module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivSumBlindCores
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootLiveKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPortsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootOccs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKitBanks
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootLabels
public import SymPlGH.Evaluation.Odd.Record.LiftedLiveZ

/-!
# A nonzero private record lies in the gate of the carried positions (Section 14.10, Lemma 14.46;
Lemma 14.37)

At the kit, with no coupon carrying positions, a labelling of a closed expansion of the evaluation expression of a
covered record, consistent at the lift `1`, reading the text tuple `y`, with a nonzero record, puts `y` in the gate of
the carried positions (`privRecord_zstar`): some turn tuple is compatible with `y` at the strands. This is
`compatible_of_liftRecord` at the turn tuple read by the labelling, with

* the node facts of the strands at the private expression with no carrying coupon, every table counting as a strip
  (`privKitStrandInputsF`): a table vanishes off its clause whatever its blindness;
* every occurrence read at its outputs (`privOccReadS_kit`, from the island-aware condition `privOccReadOI`);
* the expression blind to the summed letters (`privSumBlindC_kit`): outside the island cores its readers, reader
  layers and caps read old letters, which are no colours, and its island cores are blind to them
  (`kitIslandCore_sumBlind`): their decoders read from the empty word, read the written words of their leaves
  (`kitIsland_tgtWords`) and pass their legs on the colour of the side, a rail, whose dual cap is genuine.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐆" => fun a : Fin (plusRD X (routeTyping X) (kitExtra X B V)).letters =>
  (∀ l, (plusML X (routeTyping X) (kitExtra X B V)).isLine ((𝐓𝐋𝐔).lo l a)) ∧
    plusSm X (routeTyping X) (kitExtra X B V) a = false
set_option hygiene false in
local notation "𝐈𝐏" => islandPortsAt ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1)
  (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 ((𝐂𝐚𝐭).emptyAddr r.program, false) ((𝐄𝐯).labCl sg.1 sg.2.1)
  ((𝐄𝐯).labCu sg.1) ((𝐄𝐯).labDp sg.1) ((𝐄𝐯).labSl sg.1) ((𝐄𝐯).labDl sg.1) ((𝐄𝐯).decs sg.1)
set_option hygiene false in
local notation "𝐜𝐏" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

/-! ## The node facts of the strands with no carrying coupon -/

section Strands

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)

/-- **The node facts of the strands at the private expression of the kit with no carrying coupon**, every table counting as a strip: the node facts of `privKitStrandInputs`, the
coupons carrying positions being none and the vanishing of a table off its clause asking nothing of its blindness. -/
theorem privKitStrandInputsF :
    (𝐓𝐋𝐔).LiftedStrandInputs (plusTD_laws X 𝐑 𝐱) (plusSm X 𝐑 𝐱) (𝐡𝐫𝐝) (plusCouponOutLS X 𝐑 𝐱)
      (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭 (𝐗) ws (by exact 𝐜𝐮) (by exact 𝐜𝐚)
      (routeRail X) code hr (fun _ => false) (fun _ => true)
      (EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws)
      (privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws)
      (privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) ws) where
  couponLetters := plusCouponOutLS_letters X 𝐑 𝐱
  couponSel := fun _ hk => absurd hk Bool.false_ne_true
  couponFlow := plusCouponFlowLS X 𝐑 𝐱
  wordKeeps := privWordKeeps_of (plusIslandI_untwistedAll X B V) ws (plusIslandI_keeps X B V)
  cupVanish := plusCupVanish X 𝐑 𝐱 code hr
  capVanish := privCapVanish code hr
  cupLabels := plusCupLabels X 𝐑 𝐱 code hr
  capLabels := privCapLabels code hr (routeRailT X) (routeRailT_typed X)
  tableVanish := fun l s t _ _ hE _ => privTableVanish (plusIslandI_untwistedAll X B V)
      (plusIslandI_forced X B V) code hr ws (coreLeafL (𝐤))
      (fun l s t _ _ hE hl ρ ℓ τ tu hc hy htu hZ hn =>
        plusIslandLeaf_vanish X B V (routeRail X) code hr ws l s t hE hl ρ ℓ τ tu hc hy htu hZ hn)
      (coreStripL (𝐤))
      (fun l s t _ _ hE hl ρ ℓ τ tu hc hy htu hn =>
        plusIslandStrip_vanish X B V (routeRail X) code hr ws l s t hE hl ρ ℓ τ tu hc hy htu hn)
      l s t hE
  tableCongr := fun l s t _ _ hE _ ρ τ tu tu' _ _ ha hC => by
    obtain ⟨e, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE
    exact ⟨hC.1, fun hl hu j hj hlt hsm i hi => (hC.2.1 hl hu j hj hlt hsm i hi).trans (ha (j + 1) hlt hsm), hC.2.2⟩
  tableFlow := privTableFlow (plusIslandI_untwistedAll X B V) (plusIslandI_forced X B V) code hr ws
  tableLabels := privTableLabels (plusIslandI_untwistedAll X B V) (plusIslandI_forced X B V) code hr ws
  top := privTop (plusIslandI_forced X B V) code hr ws

end Strands

/-! ## The island cores -/

/-- **The written words of an island core of the kit are old**: the ports of its strips, their duals
and the words of its listed readouts, on a program extending the program of the evaluation of a record with old
flattened words. -/
theorem kitIsland_tgtWords (r : Record) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program) (ws : WordProgram)
    (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree)
    (hi : r.exprs[i]? = some (.detached t w)) (hsg : evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg) :
    islandTgtWords (𝐗) ws 𝐆 (𝐈𝐏) (sg.2.2.toG ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1) ((𝐄𝐯).decZ sg.1))
      0 := by
  have hcol : (𝐂𝐚𝐭).colourLetter sg.1 false = (𝐂𝐚𝐭).colour sg.1 := by
    simp [PlusCatalogue.colourLetter]
  have hAm : (𝐂𝐚𝐭).colourLetter sg.1 false ∈ (𝐂𝐚𝐭).letters := by
    rw [hcol]; exact ((𝐂𝐚𝐭).colour_mem sg.1).1
  have hg : sg.2.2 = (𝐂𝐚𝐭).detachedP r.program t := by
    unfold evalDetached at hsg
    split at hsg
    · cases hsg; rfl
    · cases hsg
  set PL := islandPortLists ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1) sg.2.2
    with hPL
  set A := evalWords 𝐂𝐚𝐭 𝐄𝐯 K r.program ((𝐂𝐚𝐭).plusProgram r.program) (r.exprs.take i) with hA
  obtain ⟨m₀, hm₀⟩ := evalWords_prefix 𝐂𝐚𝐭 𝐄𝐯 K r.program ((𝐂𝐚𝐭).plusProgram r.program) (r.exprs.take i)
  have hAw : ∀ a, a < ((𝐂𝐚𝐭).plusProgram r.program).length →
      A.word a = ((𝐂𝐚𝐭).plusProgram r.program).word a := by
    intro a ha
    rw [hA, hm₀]
    exact WordProgram.word_append _ _ ha
  have hPlen : ((𝐂𝐚𝐭).plusProgram r.program).length ≤ evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i := by
    show _ ≤ A.length
    rw [hA, hm₀, List.length_append]; omega
  have hport : ∀ ξ ∈ PL, ∀ p ∈ ξ, p.1 < ((𝐂𝐚𝐭).plusProgram r.program).length := by
    intro ξ hξ p hp
    rcases islandPortLists_islPortOf _ ξ hξ p hp with ⟨a, rfl, ha⟩ | ⟨y, hy, hpy⟩
    · have hmem : a ∈ (𝐂𝐚𝐭).letters := by
        rcases ha with rfl | rfl | ⟨d, -, ha⟩
        · exact (𝐂𝐚𝐭).letters_dual _ hAm
        · exact hAm
        · exact plusOld_letters X B V (B.old _ a ha)
      exact leafAddr_lt_len X B V r.program hmem
    · rw [hg] at hy
      obtain ⟨p', b, rfl⟩ := detachedP_ports_nodePort 𝐂𝐚𝐭 r.program t y hy
      rw [hpy]
      exact (𝐂𝐚𝐭).nodePort_lt r.program p' b
  have hlt : i < r.exprs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hgetD : r.exprs.getD i (.cup 0) = .detached t w := by
    rw [List.getD_eq_getElem?_getD, hi]; rfl
  refine islandTgtWords_of_lists (𝐗) 𝐆 _ _ _ _ _ _ _ _ _ _ _ _ ws _ _ ?_ ?_ ?_
  · intro k ξ hk
    have hlen : k < PL.length := (List.getElem?_eq_some_iff.mp hk).1
    have hw' := word_evalProgram_island 𝐂𝐚𝐭 𝐄𝐯 K r hlt hgetD hsg
      (fun ξ' hξ' e he => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact (hport ξ' hξ' p hp).trans_le hPlen) k ξ hk
    have hlt' := (crossSeqAddress_lt id (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) PL k hlen).2
    obtain ⟨m, rfl⟩ := hws
    obtain ⟨mm, hmm⟩ := evalProgram_at_detached 𝐂𝐚𝐭 𝐄𝐯 K r hlt hgetD hsg
    have hlen2 : islandAddr ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1)
        (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 k < (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r).length := by
      have hb : evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i = A.length := rfl
      have h2 := hlt'
      rw [hb] at h2
      rw [← hA, ← hPL, hb] at hmm
      unfold islandAddr
      rw [← hPL, hb, hmm]
      simp only [List.length_append]
      omega
    rw [WordProgram.word_append _ _ hlen2, hw']
    unfold SymPlGH.Record.Direct.crossWord
    refine List.flatMap_congr (fun p hp => ?_)
    unfold SymPlGH.Record.Direct.portWord
    rw [hAw _ (hport ξ (List.mem_of_getElem? hk) p hp)]
  · intro y hy
    rw [hg] at hy
    obtain ⟨p', b, rfl⟩ := detachedP_ports_nodePort 𝐂𝐚𝐭 r.program t y hy
    have h1 := kitNodePort_old X B V r.program hold p' b
    refine ⟨wordGood_old X B V (𝐗) rfl h1, wordGood_old X B V (𝐗) rfl ?_⟩
    intro x hx
    change x ∈ portWordAt _ (((𝐂𝐚𝐭).nodePort r.program p' b).1, !((𝐂𝐚𝐭).nodePort r.program p' b).2) at hx
    rw [portWordAt_flip] at hx
    exact plusOld_dualWord X h1 x hx
  · intro d hd
    refine ⟨wordGood_old X B V (𝐗) rfl (fun x hx => B.old _ x hx), fun a ha => ?_⟩
    have hmem := plusOld_letters X B V (B.old _ a ha)
    exact portWord_leafAddr X B V r.program hmem


/-- **An island core of the kit is blind to the colours at every expansion**, with no carrying coupon
and every table counting as a strip: its decoders read from the empty word and read, at their outputs but the last
letter, the written words of their leaves, which are old; they pass their legs on the colour of the side, summed; the
cap of the dual colour is the genuine cap of a rail word, reading no slot. -/
theorem kitIslandCore_sumBlind (r : Record) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program) (ws : WordProgram)
    (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree)
    (core : CExpr (plusRD X 𝐑 𝐱).signature)
    (hi : r.exprs[i]? = some (.detached t w)) (hsg : evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg)
    (hcr : islandCore (𝐈𝐏) ((𝐄𝐯).bankP r.program sg.2.1)
        (sg.2.2.toG ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1) ((𝐄𝐯).decZ sg.1)) = some core) :
    ∀ (E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v) (ps : List ℕ), CExpr.expandVars (𝐗) ws core = some (E, ps) →
      CExpr.SumBlindC (𝐗) ws (fun _ => false) (fun _ => true) (plusSm X 𝐑 𝐱) core := by
  intro E ps hE
  have hcol : (𝐂𝐚𝐭).colourLetter sg.1 false = (𝐂𝐚𝐭).colour sg.1 := by
    simp [PlusCatalogue.colourLetter]
  have hAm : (𝐂𝐚𝐭).colourLetter sg.1 false ∈ (𝐂𝐚𝐭).letters := by
    rw [hcol]; exact ((𝐂𝐚𝐭).colour_mem sg.1).1
  have hAm' := (𝐂𝐚𝐭).letters_dual _ hAm
  have hpre := kit_portWord_pre X B V K r ws hws
  have hwA : portWordAt ws ((𝐂𝐚𝐭).leafAddr r.program ((𝐂𝐚𝐭).colourLetter sg.1 false), false) =
      [(𝐂𝐚𝐭).colourLetter sg.1 false] := by
    rw [hpre _ (leafAddr_lt_len X B V r.program hAm), portWord_leafAddr X B V r.program hAm]
  have hwV : portWordAt ws ((𝐂𝐚𝐭).leafAddr r.program (((𝐂𝐚𝐭).colourLetter sg.1 false).1,
      !((𝐂𝐚𝐭).colourLetter sg.1 false).2), false) =
      [(((𝐂𝐚𝐭).colourLetter sg.1 false).1, !((𝐂𝐚𝐭).colourLetter sg.1 false).2)] := by
    rw [hpre _ (leafAddr_lt_len X B V r.program hAm'), portWord_leafAddr X B V r.program hAm']
  have hwE : portWordAt ws ((𝐂𝐚𝐭).emptyAddr r.program, false) = [] := by
    have h1 := (𝐂𝐚𝐭).n0_lt_n1' r.program
    have h2 := (𝐂𝐚𝐭).le_length_plusProgram r.program
    rw [hpre _ (by simp only [PlusCatalogue.emptyAddr, PlusCatalogue.n0] at h1 ⊢; omega)]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂𝐚𝐭).word_emptyAddr r.program]
  have hcapS : ∀ a, readSlots ((𝐜𝐚) a) = [] := fun a =>
    readSlots_letterCapOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a
  obtain ⟨e, he, rfl⟩ := islandCore_eq _ hcr
  obtain ⟨-, -, E1, p1, -, hE1, -, -, -⟩ := expandVars_comp_words hE
  obtain ⟨-, -, E2, p2, -, hE2, -, -, -⟩ := expandVars_comp_words hE1
  refine ⟨sumBlindC_table_allStrips _ _ _, ⟨sumBlindC_table_allStrips _ _ _,
    sumBlindC_islandBody 𝐆 (fun a h => h.2) _ ?_ ?_ ?_ ?_ _ 0 e
      (kitIsland_tgtWords X B V K r hold ws hws i t w sg hi hsg) he E2 p2 hE2, fun _ _ _ h => by cases h⟩,
    fun _ _ _ h => by cases h⟩
  · -- the decoders read from the empty word
    intro l dd hd a ha
    obtain ⟨v, -, hk⟩ := kitDec_eq_some X B V hd
    have h0 : (plusRD X 𝐑 𝐱).signature.input dd = [] := (oldAt_words X (routeTyping X) 𝐱 hk).1
    rw [h0] at ha
    cases ha
  · -- the legs of the decoders are on the colour of the side
    intro a ha
    change a ∈ (portWordAt ws ((𝐂𝐚𝐭).leafAddr r.program ((𝐂𝐚𝐭).colourLetter sg.1 false), false)).map
      (plusLo X 𝐑 𝐱) at ha
    rw [hwA, List.map_singleton, List.mem_singleton] at ha
    subst ha
    rw [hcol]
    exact plusSm_strandKit X B V sg.1 false
  · -- the cap of the dual colour is genuine
    have hcapR : ∀ (u : Word), railWord (routeRail X) u = true → ∀ e', (𝐗).cap u = some e' → readSlots e' = [] := by
      intro u hu e' he'
      have hc : (𝐗).cap u = some (wordCapAt (plusLo X 𝐑 𝐱) (𝐜𝐚) (routeRail X) u) := rfl
      have he2 := Option.some.inj (hc.symm.trans he')
      rw [← he2, wordCapAt_of_railWord hu]
      exact readSlots_wordCap_of hcapS u
    intro e' he'
    refine hcapR _ ?_ e' he'
    change railWord (routeRail X) (portWordAt ws ((𝐂𝐚𝐭).leafAddr r.program (((𝐂𝐚𝐭).colourLetter sg.1 false).1,
      !((𝐂𝐚𝐭).colourLetter sg.1 false).2), false)) = true
    rw [hwV]
    simp only [railWord, PlusCatalogue.colourLetter, List.isEmpty_cons, Bool.not_false, List.all_cons,
      List.all_nil, Bool.and_true, Bool.true_and]
    exact routeRail_strandLetter X sg.1 _
  · -- the colour is as long as its dual and the empty word together
    change (portWordAt ws ((𝐂𝐚𝐭).leafAddr r.program ((𝐂𝐚𝐭).colourLetter sg.1 false), false)).length =
      (portWordAt ws ((𝐂𝐚𝐭).leafAddr r.program (((𝐂𝐚𝐭).colourLetter sg.1 false).1,
        !((𝐂𝐚𝐭).colourLetter sg.1 false).2), false)).length +
      (portWordAt ws ((𝐂𝐚𝐭).emptyAddr r.program, false)).length
    rw [hwA, hwV, hwE]
    rfl

/-! ## The occurrences -/

/-- **The occurrences of the evaluation expression of a covered record at the kit are read at their outputs by
blocks**, with no carrying coupon: `privOccReadOI`, the closures of its island cores having
closure labels of the island cores of the route. -/
theorem privOccReadOI_kit (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (sel starts : ℕ → ℕ → ℕ → Bool) :
    CExpr.OccReadOI (fun _ => false) (isIslandC (coreCloseL 𝐤)) (𝐜𝐏) :=
  privOccReadOI 𝐂𝐚𝐭 𝐄𝐯 K r hcov sel starts (coreCloseL 𝐤) fun _ _ sg hm hsg =>
    kitCloseLabel_closeL X B V sg.1 (kitDetached_bank X B V K r hcov hm hsg)

/-- **Every occurrence of the evaluation expression of a covered record at the kit is read at its outputs**, with no
carrying coupon. -/
theorem privOccReadS_kit (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (sel starts : ℕ → ℕ → ℕ → Bool) :
    CExpr.OccReadS (fun _ => false) (𝐜𝐏) :=
  CExpr.occReadS_of_occReadOI (privOccReadOI_kit X B V K r hcov sel starts)

/-! ## The evaluation expression -/

/-- **The evaluation expression of a covered record at the kit is blind to the colours at every expansion**, with no carrying coupon and every table counting as a strip, on a program extending the
program of the evaluation with old flattened words: outside the island cores its readers, reader layers and caps read
old letters, no colours, and no closure coupon lies there; its island cores are blind to the colours
(`kitIslandCore_sumBlind`); every occurrence outside the cores is read at its output by one reader layer
(`privOccReadOI`). -/
theorem privSumBlindC_kit (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws (𝐜𝐏) = some (E, ps)) :
    CExpr.SumBlindC (𝐗) ws (fun _ => false) (fun _ => true) (plusSm X 𝐑 𝐱) (𝐜𝐏) := by
  have hpre := kit_portWord_pre X B V K r ws hws
  set len := ((𝐂𝐚𝐭).plusProgram r.program).length with hlen
  set Pid : ℕ × Bool → Prop := fun p => p.1 < len ∧
    ∀ x ∈ portWordAt ((𝐂𝐚𝐭).plusProgram r.program) p, x.1 ∈ (𝕋).oldLetters with hPidDef
  set Lf : CExpr (plusRD X 𝐑 𝐱).signature → Prop := fun s =>
    CExpr.SumBlindC (𝐗) ws (fun _ => false) (fun _ => true) (plusSm X 𝐑 𝐱) s ∧
      ∀ l a b, s = .table l a b → coreCloseL (𝐤) l = false with hLf
  set Core : CExpr (plusRD X 𝐑 𝐱).signature → Prop := fun s =>
    ∀ (E' : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v) (ps' : List ℕ), CExpr.expandVars (𝐗) ws s = some (E', ps') →
      CExpr.SumBlindC (𝐗) ws (fun _ => false) (fun _ => true) (plusSm X 𝐑 𝐱) s with hCore
  have hgood : ∀ p, Pid p → WordGood (𝐗) 𝐆 (portWordAt ws p) ∧
      WordGood (𝐗) 𝐆 (WordNode.dualWord (portWordAt ws p)) := by
    intro p hp
    rw [hpre p hp.1]
    exact ⟨wordGood_old X B V (𝐗) rfl hp.2, wordGood_old X B V (𝐗) rfl (plusOld_dualWord X hp.2)⟩
  have hnt : ∀ s : CExpr (plusRD X 𝐑 𝐱).signature, (∀ l a b, s ≠ .table l a b) →
      ∀ l a b, s = .table l a b → coreCloseL (𝐤) l = false := fun s hs l a b h => absurd h (hs l a b)
  have hid : ∀ p, Pid p → Lf (.identity p) := fun p _ => ⟨trivial, hnt _ (fun _ _ _ h => by cases h)⟩
  have hcup : ∀ p, Pid p → Lf (.cup p) := fun p _ => ⟨trivial, hnt _ (fun _ _ _ h => by cases h)⟩
  have hread : ∀ (Y : Word) (M : ℕ), (𝐂𝐚𝐭).bank M →
      Lf (.read ((plusDataKit X B V).X.letterOf ((𝐂𝐚𝐭).trW Y M, false))) := fun Y M hM =>
    ⟨(plusGood_old X B V (x := ((𝐂𝐚𝐭).trW Y M, false)) (routeBankLetter_old X 𝐑 (trW_bank X Y hM))).2,
      hnt _ (fun _ _ _ h => by cases h)⟩
  have hPid : ∀ q, (𝐂𝐚𝐭).PortOK r.program q → Pid q := fun q hq => by
    have h1 := (𝐂𝐚𝐭).le_length_plusProgram r.program
    have h2 := hq.1
    exact ⟨by omega, hq.2⟩
  have hcapPid : ∀ q, Pid q → Lf (.cap q) := fun q hq =>
    ⟨fun _ _ _ a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hx with hx | hx
      exacts [((hgood q hq).2 x hx).2, ((hgood q hq).1 x hx).2], hnt _ (fun _ _ _ h => by cases h)⟩
  have hcapP : ∀ q, (𝐂𝐚𝐭).PortOK r.program q → Lf (.cap q) := fun q hq => hcapPid q (hPid q hq)
  have hPidE : Pid ((𝐂𝐚𝐭).emptyAddr r.program, false) := by
    have h1 := (𝐂𝐚𝐭).n0_lt_n1' r.program
    have h2 := (𝐂𝐚𝐭).le_length_plusProgram r.program
    refine ⟨by simp only [PlusCatalogue.emptyAddr, PlusCatalogue.n0] at h1 ⊢; omega, fun x hx => ?_⟩
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂𝐚𝐭).word_emptyAddr r.program] at hx
    cases hx
  have hPidL : ∀ x : Letter, x.1 ∈ (𝕋).oldLetters → Pid ((𝐂𝐚𝐭).leafAddr r.program x, false) := fun x hx =>
    ⟨leafAddr_lt_len X B V r.program (plusOld_letters X B V hx), fun y hy => by
      rw [portWord_leafAddr X B V r.program (plusOld_letters X B V hx), List.mem_singleton] at hy
      rw [hy]; exact hx⟩
  have htrB : ∀ (a : ℕ × Bool) (M : ℕ) (Y : Word), (𝐂𝐚𝐭).PortOK r.program a → (𝐂𝐚𝐭).bank M →
      Lf (.table (𝐂𝐚𝐭).transLabel ((𝐂𝐚𝐭).transAddr r.program a.1 a.2 (M, false) true, false)
        ((𝐂𝐚𝐭).transAddr r.program a.1 a.2 ((𝐂𝐚𝐭).trW Y M, false) false, false)) := by
    intro a M Y _ _
    refine ⟨sumBlindC_table_allStrips _ _ _, fun l a' b' h => ?_⟩
    injection h with hl
    subst hl
    unfold coreCloseL
    rw [show (𝐤) (𝐂𝐚𝐭).transLabel = none from plusTrLabel_coreOf X]
  have hPidB : ∀ M b, (𝐂𝐚𝐭).bank M → Pid ((𝐂𝐚𝐭).leafAddr r.program (M, b), false) := fun M b hM =>
    hPidL (M, b) (routeBankLetter_old X 𝐑 hM)
  have hcapW : ∀ (a : Letter) (x : Letter), x ∈ (𝐂𝐚𝐭).wl a →
      Lf (.cap ((𝐂𝐚𝐭).leafAddr r.program (x.1, false), false)) := fun a x hx =>
    hcapPid _ (hPidL (x.1, false) (flatLetter_old X B a x hx))
  have hPidW : ∀ (a x : Letter), x ∈ (𝐂𝐚𝐭).wl a → Pid ((𝐂𝐚𝐭).leafAddr r.program x, false) := fun a x hx =>
    hPidL x (flatLetter_old X B a x hx)
  have hleg : ∀ i j o a, a.1 ∈ (𝕋).oldLetters →
      LeavesOut (isIslandC (coreCloseL 𝐤)) Lf Core ((𝐂𝐚𝐭).stdLegS r.program sel starts i j o a) := by
    intro i j o a ha
    unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split_ifs
    · show Lf _
      exact ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact (plusGood_old X B V ha).2,
        hnt _ (fun _ _ _ h => by cases h)⟩
    · show Lf _
      exact ⟨(plusGood_old X B V ha).2, hnt _ (fun _ _ _ h => by cases h)⟩
    · exact hid _ (hPidL a ha)
  have hPlB : ∀ t w, ∀ a ∈ evalBankWord 𝐂𝐚𝐭 K r.program t w, a.1 ∈ (𝕋).oldLetters := by
    intro t w a ha
    unfold evalBankWord at ha
    split at ha
    · exact flatLetter_old X B _ a ha
    · cases ha
  have hflat : ∀ (u : Word), ∀ a ∈ (𝐂𝐚𝐭).flatW u, a.1 ∈ (𝕋).oldLetters := by
    intro u a ha
    simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
    obtain ⟨b, -, hb⟩ := ha
    exact flatLetter_old X B b a hb
  have hPlF : ∀ t s g k, (𝐂𝐚𝐭).fixed t (legWord r.program s) (legWord r.program g) = some k →
      ∀ a ∈ (𝐂𝐚𝐭).flatW (legWord r.program s), a.1 ∈ (𝕋).oldLetters := fun _ _ _ _ _ => hflat _
  have hmapG : ∀ (u : Word) (a : Fin (plusRD X 𝐑 𝐱).letters),
      a ∈ ((𝐂𝐚𝐭).flatW u).map (plusDataKit X B V).X.letterOf → 𝐆 a := by
    intro u a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact plusGood_old X B V (hflat u x hx)
  have hocc : ∀ t s g k, (𝐂𝐚𝐭).fixed t (legWord r.program s) (legWord r.program g) = some k → Lf (.occ k) :=
    fun _ _ _ _ _ => ⟨trivial, hnt _ (fun _ _ _ h => by cases h)⟩
  have hsel : ∀ t s g k, (𝐂𝐚𝐭).fixed t (legWord r.program s) (legWord r.program g) = some k →
      Lf (.select (((𝐂𝐚𝐭).flatW (legWord r.program g)).map (plusDataKit X B V).X.letterOf)) :=
    fun t s g k _ => ⟨fun a ha => (hmapG _ a ha).2, hnt _ (fun _ _ _ h => by cases h)⟩
  have hPitem : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, ∀ q ∈ (𝐂𝐚𝐭).itemPorts r.program it,
      (𝐂𝐚𝐭).PortOK r.program q := fun j l hj it hit q hq =>
    PlusCatalogue.portOK_itemPorts hold (kitWiresOld X B V) [it]
      (fun it' h => by rw [List.mem_singleton.mp h]; exact hin j l hj it hit) q
      (by simpa [PlusCatalogue.ports] using hq)
  have hLO := leavesOut_evalWithGAtP 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts)
    (island := isIslandC (coreCloseL 𝐤)) (Lf := Lf) (Core := Core) r hcov ((𝐂𝐚𝐭).PortOK r.program) Pid
    (fun a => a.1 ∈ (𝕋).oldLetters) hid hcup hread hcapP (fun q hq => PlusCatalogue.portOK_flip hq) hPid hPidE
    htrB hPidB hcapW hPidW hleg hPlB hPlF hocc hsel hPitem
    (fun p b hp => PlusCatalogue.portOK_flatAddr hold p hp b)
    (fun i t w sg core hi hsg hcr => ⟨(kit_islandCore_core X B V K (𝐗) rfl r hcov hold ws hws i t w sg core hi hsg
      hcr).1, kitIslandCore_sumBlind X B V K r hold ws hws i t w sg core hi hsg hcr⟩)
  exact sumBlindC_of_leavesOut (coreCloseL 𝐤) Lf Core (fun s h => h.1) (fun s l a b h e => h.2 l a b e)
    (fun s h => h) _ hLO (privOccReadOI_kit X B V K r hcov sel starts) E ps hE

/-! ## The gate of the carried positions -/

/-- **A nonzero private record lies in the gate of the carried positions** (Section 14.10,
Lemma 14.46; Lemma 14.37): at the kit, on a program extending the program of the evaluation
of a covered record with old flattened words, at a closed expansion of its evaluation expression, a labelling
consistent at the lift `1` (as every labelling with a nonzero record is), reading the text tuple `y`, with a nonzero
record, makes `y` a tuple of `Z_*`: the turn tuple it reads at the turn coordinates is compatible with `y` at the
strands, with no coupon carrying positions (`compatible_of_liftRecord`). -/
theorem privRecord_zstar (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
    {e : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) ws (𝐜𝐏) = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (fun a => (plusRD X 𝐑 𝐱).readerCount a) e) (y : List (Fin d))
    (hy : Agrees code hr e ℓ ps y) (hne : plusRecord X 𝐑 𝐱 e ℓ ≠ 0) :
    (𝐓𝐋𝐔).ZStarCL (𝐡𝐫𝐝) code (plusAct X 𝐑 𝐱) (EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws
      (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false)
      (privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws)
      (privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) ws) 1 (𝐜𝐏) y := by
  have hcupX : ∀ w, (𝐗).cup w = some (readCup (plusLo X 𝐑 𝐱) (𝐜𝐮) w) := fun _ => rfl
  have hcapX : ∀ w, (𝐗).cap w = some (wordCapAt (plusLo X 𝐑 𝐱) (𝐜𝐚) (routeRail X) w) := fun _ => rfl
  have hcupT : ∀ w, readSlots (readCup (plusLo X 𝐑 𝐱) (𝐜𝐮) w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (plusLo X 𝐑 𝐱))).map
        (· + (1 + Expr.arity (wordCup (plusLo X 𝐑 𝐱) (𝐜𝐮) w))) := fun w =>
    readSlots_readCup (laws := plusRD_laws X 𝐑 𝐱) _ _ (forced_letterCupOf (plusRD_laws X 𝐑 𝐱) _ _) w
  have hcapS : ∀ a, readSlots ((𝐜𝐚) a) = [] := fun a =>
    readSlots_letterCapOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a
  have hact1 : ∀ u, 𝐚𝐜𝐭 u 1 = 1 := fun u => copySlotConj_apply_one _ _ u
  have hwc : ∀ p ∈ wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) (𝐜𝐏), p < Expr.arity e := fun p hp => by
    refine wordCoords_lt ws (fun J hJ _ _ hE' p hp => ?_) _ h p hp
    rw [turnCoords_eq_readSlots hcupX
      (readSlots_letterCupOf (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜))) J hJ hE'] at hp
    exact readSlots_lt _ p hp
  obtain ⟨t, hw⟩ := exists_agrees_of_lt code hr e ℓ _ hwc
  refine ⟨t, (List.Forall₂.length_eq hw).symm, ?_⟩
  exact LiftedLetters.compatible_of_liftRecord (privKitStrandInputsF X B V code hr ws) (plusTwist_laws X 𝐑 𝐱)
    (plusTwistsLetters X 𝐑 𝐱) (plusTwistsReaders X 𝐑 𝐱) hact1 hcupX hcapX hcupT hcapS
    (fun g _ _ hg => inPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws g hg)
    (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws g hg)
    (privOccReadS_kit X B V K r hcov sel starts) (privSumBlindC_kit X B V K r hcov hold hin sel starts ws hws h) h 1 ℓ y t
    (privRoot_hcons X 𝐑 𝐱 e ℓ hne) hy hw hne


end SymPlGH.Paper.Section14Record
