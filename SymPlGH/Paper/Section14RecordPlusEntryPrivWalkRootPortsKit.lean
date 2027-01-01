module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootIslandPorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPNamesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkTransLine
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeNodes
public import SymPlGH.Paper.Section14RecordKitValues

/-!
# The boundary words and the island cores of the evaluation expression at the kit (Section 14.10)

At the kit, on a program extending the program of the evaluation of a covered record with old flattened words, the
evaluation expression has its boundary words outside its island cores on lines off the colours at every lift, and its
island cores of the enlarged form with decoder legs on the colours (`kit_portsCoresC`), for every expansion reading
the letters of `D⁺`:

* the leaves outside the cores read old letters: the identities, cups and caps at ports of old letters, the readers and
  transports of the transported bank currents, the legs at old letters, the fixed tensors on old letters;
* an island core reads the bank port, a port of old letters, and writes the ports of its strips, their duals and the
  words of its listed readouts, all old (`kit_islandCore_core`); its decoders read their legs at the port of the colour
  of its side.

The old letters are lines at every lift and no colours (`plusGood_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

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
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔𝐤" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐆" => fun a : Fin (plusRD X (routeTyping X) (kitExtra X B V)).letters =>
  (∀ l, (plusML X (routeTyping X) (kitExtra X B V)).isLine ((𝐓𝐋𝐔𝐤).lo l a)) ∧
    plusSm X (routeTyping X) (kitExtra X B V) a = false

/-- **An old letter is a line at every lift and no colour.** -/
theorem plusGood_old {x : Letter} (hx : x.1 ∈ (𝕋).oldLetters) :
    (∀ l, (plusML X 𝐑 𝐱).isLine ((𝐓𝐋𝐔𝐤).lo l (plusLo X 𝐑 𝐱 x))) ∧ plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 x) = false :=
  ⟨fun l => plusML_isLine_old X 𝐑 𝐱 x hx l, plusSm_old X 𝐑 𝐱 hx⟩

theorem plusOld_dualWord {w : Word} (h : ∀ x ∈ w, x.1 ∈ (𝕋).oldLetters) :
    ∀ x ∈ WordNode.dualWord w, x.1 ∈ (𝕋).oldLetters := by
  intro x hx
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

theorem plusOld_letters {x : Letter} (hx : x.1 ∈ (𝕋).oldLetters) : x ∈ (𝐂𝐚𝐭).letters :=
  mem_nameLetters.mpr (routeNames_old X 𝐑 _ hx)

theorem leafAddr_lt_len (ws : WordProgram) {x : Letter} (hx : x ∈ (𝐂𝐚𝐭).letters) :
    (𝐂𝐚𝐭).leafAddr ws x < ((𝐂𝐚𝐭).plusProgram ws).length := by
  have h1 := (𝐂𝐚𝐭).leafAddr_lt ws x hx
  have h2 := (𝐂𝐚𝐭).le_length_plusProgram ws
  omega

theorem portWord_leafAddr (ws : WordProgram) {x : Letter} (hx : x ∈ (𝐂𝐚𝐭).letters) :
    portWordAt ((𝐂𝐚𝐭).plusProgram ws) ((𝐂𝐚𝐭).leafAddr ws x, false) = [x] := by
  simp [portWordAt, (𝐂𝐚𝐭).word_leafAddr ws x hx]

variable (Xc : CompressedExpansion (plusRD X 𝐑 𝐱).signature) (hXl : Xc.letterOf = plusLo X 𝐑 𝐱)

include hXl in
theorem wordGood_old {w : Word} (h : ∀ x ∈ w, x.1 ∈ (𝕋).oldLetters) : WordGood Xc 𝐆 w := by
  intro a ha
  rw [hXl]
  exact plusGood_old X B V (h a ha)

/-- The strings of the wires are old. -/
theorem kitWiresOld : PlusCatalogue.WiresOld 𝐂𝐚𝐭 := fun a x hx => flatLetter_old X B a x hx

/-- **The program of the evaluation agrees with the program of `D⁺` at its nodes.** -/
theorem kit_word_pre (r : Record) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    ∀ a, a < ((𝐂𝐚𝐭).plusProgram r.program).length → ws.word a = ((𝐂𝐚𝐭).plusProgram r.program).word a := by
  intro a ha
  obtain ⟨m, rfl⟩ := hws
  obtain ⟨m', hm'⟩ := evalProgram_eq_append 𝐂𝐚𝐭 𝐄𝐯 K r
  rw [hm', List.append_assoc, WordProgram.word_append _ _ ha]

theorem kit_portWord_pre (r : Record) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (p : ℕ × Bool) (hp : p.1 < ((𝐂𝐚𝐭).plusProgram r.program).length) :
    portWordAt ws p = portWordAt ((𝐂𝐚𝐭).plusProgram r.program) p := by
  unfold portWordAt
  rw [kit_word_pre X B V K r ws hws p.1 hp]

/-- The port of a node of the program of the record reads old letters, the record having old flattened words. -/
theorem kitNodePort_old (ws : WordProgram) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 ws) (p : ℕ) (b : Bool) :
    ∀ x ∈ portWordAt ((𝐂𝐚𝐭).plusProgram ws) ((𝐂𝐚𝐭).nodePort ws p b), x.1 ∈ (𝕋).oldLetters := by
  intro x hx
  unfold PlusCatalogue.nodePort at hx
  split_ifs at hx with hp
  · exact (PlusCatalogue.portOK_flatAddr hold p hp b).2 x hx
  · simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂𝐚𝐭).word_emptyAddr ws] at hx
    cases hx

include hXl in
/-- **The island core of a detached node at the kit** passes the island test, is of the enlarged form with decoder
legs on the colour of its side, and reads and writes old letters. -/
theorem kit_islandCore_core (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr (plusRD X 𝐑 𝐱).signature)
    (hi : r.exprs[i]? = some (.detached t w)) (hsg : evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg)
    (hcr : islandCore (islandPortsAt ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1)
        (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 ((𝐂𝐚𝐭).emptyAddr r.program, false) ((𝐄𝐯).labCl sg.1 sg.2.1)
        ((𝐄𝐯).labCu sg.1) ((𝐄𝐯).labDp sg.1) ((𝐄𝐯).labSl sg.1) ((𝐄𝐯).labDl sg.1) ((𝐄𝐯).decs sg.1))
        ((𝐄𝐯).bankP r.program sg.2.1)
        (sg.2.2.toG ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1) ((𝐄𝐯).decZ sg.1)) = some core) :
    isIslandC (coreCloseL 𝐤) core = true ∧
      (IslandCoreCK (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) core ∧
        EnlargedLegsC (plusSm X 𝐑 𝐱) (plusLo X 𝐑 𝐱) ws core ∧ CExpr.BoundaryIn Xc ws 𝐆 core) := by
  have hb : sg.2.1 ∈ V.banks sg.1 := by
    obtain ⟨m, hm, hinc, -⟩ := hcov _ (List.mem_of_getElem? hi)
    simp only [evalDetached, hm, Option.some.injEq] at hsg
    subst hsg
    change m.1 ∈ V.banks ((𝐂𝐚𝐭).side m)
    obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
    by_contra hb
    have h0 : (if m.1 ∈ V.banks ((𝐂𝐚𝐭).side m) then keyAt X (routeTyping X) (kitExtra X B V)
        (if m.2 then closureKeyU X B V ((𝐂𝐚𝐭).side m) m.1 false else closureKey X B V ((𝐂𝐚𝐭).side m) m.1 false)
        (flatLetter B.wl m) [colourAt X (routeTyping X) ((𝐂𝐚𝐭).side m) true, kitColour X ((𝐂𝐚𝐭).side m)]
        else none) = some kincl := hk
    rw [if_neg hb] at h0
    cases h0
  have hCl : coreCloseL (𝐤) ((𝐄𝐯).labCl sg.1 sg.2.1) = true := kitCloseLabel_closeL X B V sg.1 hb
  have hCu : coreLocalL (𝐤) ((𝐄𝐯).labCu sg.1) = true := by
    show coreLocalL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.cu sg.1)) = true
    unfold coreLocalL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases sg.1 <;> simp [coreKinds])]
  have hDp : coreLocalL (𝐤) ((𝐄𝐯).labDp sg.1) = true := by
    show coreLocalL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dp sg.1)) = true
    unfold coreLocalL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases sg.1 <;> simp [coreKinds])]
  have hSl : coreStripL (𝐤) ((𝐄𝐯).labSl sg.1) = true := by
    show coreStripL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl sg.1)) = true
    unfold coreStripL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases sg.1 <;> simp [coreKinds])]
  have hDl : coreLeafL (𝐤) ((𝐄𝐯).labDl sg.1) = true := by
    show coreLeafL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dl sg.1)) = true
    unfold coreLeafL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases sg.1 <;> simp [coreKinds])]
  have hpre := kit_portWord_pre X B V K r ws hws
  have hcol : (𝐂𝐚𝐭).colourLetter sg.1 false = (𝐂𝐚𝐭).colour sg.1 := by
    simp [PlusCatalogue.colourLetter]
  have hAm : (𝐂𝐚𝐭).colourLetter sg.1 false ∈ (𝐂𝐚𝐭).letters := by
    rw [hcol]; exact ((𝐂𝐚𝐭).colour_mem sg.1).1
  refine ⟨isIslandC_islandCore _ (coreCloseL 𝐤) hCl hcr, islandCore_islandCoreCK _ _ _ _ _ hCl hCu hDp (fun _ => hSl)
    (fun _ => hDl) hcr, enlargedLegsC_islandCore _ _ ?_ hcr, boundaryIn_islandCore hcr ?_ ?_⟩
  · -- the decoder legs read the colour of the side
    intro a ha
    change a ∈ portWordAt ws ((𝐂𝐚𝐭).leafAddr r.program ((𝐂𝐚𝐭).colourLetter sg.1 false), false) at ha
    rw [hpre _ (leafAddr_lt_len X B V r.program hAm), portWord_leafAddr X B V r.program hAm,
      List.mem_singleton] at ha
    subst ha
    rw [hcol]
    exact plusSm_strandKit X B V sg.1 false
  · -- the bank port reads old letters
    have hbl : ((𝐄𝐯).bankP r.program sg.2.1).1 < ((𝐂𝐚𝐭).plusProgram r.program).length := by
      have hmem : ((B.wl sg.2.1).headD (0, false)) ∈ (𝐂𝐚𝐭).letters := by
        cases hw : B.wl sg.2.1 with
        | nil =>
          show ((0 : ℕ), false) ∈ (𝐂𝐚𝐭).letters
          exact plusOld_letters X B V (x := (0, false)) (List.mem_range.mpr (routeOldLetters_pos X))
        | cons a rest => exact plusOld_letters X B V (B.old sg.2.1 a (by rw [hw]; exact List.mem_cons_self ..))
      exact leafAddr_lt_len X B V r.program hmem
    rw [hpre _ hbl, kitEvalData_bankP_word X B V r.program hb]
    exact wordGood_old X B V Xc hXl (fun x hx => flatLetter_old X B (sg.2.1, false) x hx)
  · -- the written targets: the ports of the strips, their duals, and the words of the listed readouts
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
    refine islandTgtWords_of_lists Xc 𝐆 _ _ _ _ _ _ _ _ _ _ _ _ ws _ _ ?_ ?_ ?_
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
      refine ⟨wordGood_old X B V Xc hXl h1, wordGood_old X B V Xc hXl ?_⟩
      intro x hx
      change x ∈ portWordAt _ (((𝐂𝐚𝐭).nodePort r.program p' b).1, !((𝐂𝐚𝐭).nodePort r.program p' b).2) at hx
      rw [portWordAt_flip] at hx
      exact plusOld_dualWord X h1 x hx
    · intro d hd
      refine ⟨wordGood_old X B V Xc hXl (fun x hx => B.old _ x hx), fun a ha => ?_⟩
      have hmem := plusOld_letters X B V (B.old _ a ha)
      exact portWord_leafAddr X B V r.program hmem

include hXl in
/-- **The evaluation expression at the kit has its boundary words outside its island cores on lines off the colours,
and its island cores of the enlarged form with decoder legs on the colours**, on a program
extending the program of the evaluation of a covered record with old flattened words whose legs are items of the
program, for every expansion reading the letters of `D⁺`. -/
theorem kit_portsCoresC (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    CExpr.PortsInC (isIslandC (coreCloseL 𝐤)) Xc ws 𝐆
        (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 ∧
      CExpr.CoresC (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) (plusSm X 𝐑 𝐱) (plusLo X 𝐑 𝐱) ws
        (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 := by
  have hpre := kit_portWord_pre X B V K r ws hws
  set len := ((𝐂𝐚𝐭).plusProgram r.program).length with hlen
  set Pid : ℕ × Bool → Prop := fun p => p.1 < len ∧
    ∀ x ∈ portWordAt ((𝐂𝐚𝐭).plusProgram r.program) p, x.1 ∈ (𝕋).oldLetters with hPidDef
  set Lf : CExpr (plusRD X 𝐑 𝐱).signature → Prop := fun s => CExpr.BoundaryIn Xc ws 𝐆 s ∧
    ∀ l a b, s = .table l a b → coreCloseL (𝐤) l = false with hLf
  set Core : CExpr (plusRD X 𝐑 𝐱).signature → Prop := fun s =>
    IslandCoreCK (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) s ∧
      EnlargedLegsC (plusSm X 𝐑 𝐱) (plusLo X 𝐑 𝐱) ws s ∧ CExpr.BoundaryIn Xc ws 𝐆 s with hCore
  have hgood : ∀ p, Pid p → WordGood Xc 𝐆 (portWordAt ws p) ∧ WordGood Xc 𝐆 (WordNode.dualWord (portWordAt ws p)) := by
    intro p hp
    rw [hpre p hp.1]
    exact ⟨wordGood_old X B V Xc hXl hp.2, wordGood_old X B V Xc hXl (plusOld_dualWord X hp.2)⟩
  have hnt : ∀ s : CExpr (plusRD X 𝐑 𝐱).signature, (∀ l a b, s ≠ .table l a b) →
      ∀ l a b, s = .table l a b → coreCloseL (𝐤) l = false := fun s hs l a b h => absurd h (hs l a b)
  have hid : ∀ p, Pid p → Lf (.identity p) := fun p hp =>
    ⟨boundaryIn_identity (hgood p hp).1, hnt _ (fun _ _ _ h => by cases h)⟩
  have hcup : ∀ p, Pid p → Lf (.cup p) := fun p hp =>
    ⟨boundaryIn_cup (hgood p hp).1 (hgood p hp).2, hnt _ (fun _ _ _ h => by cases h)⟩
  have hread : ∀ (Y : Word) (M : ℕ), (𝐂𝐚𝐭).bank M →
      Lf (.read ((plusDataKit X B V).X.letterOf ((𝐂𝐚𝐭).trW Y M, false))) := fun Y M hM =>
    ⟨boundaryIn_read (plusGood_old X B V (x := ((𝐂𝐚𝐭).trW Y M, false))
      (routeBankLetter_old X 𝐑 (trW_bank X Y hM))), hnt _ (fun _ _ _ h => by cases h)⟩
  have hPid : ∀ q, (𝐂𝐚𝐭).PortOK r.program q → Pid q := fun q hq => by
    have h1 := (𝐂𝐚𝐭).le_length_plusProgram r.program
    have h2 := hq.1
    exact ⟨by omega, hq.2⟩
  have hcapPid : ∀ q, Pid q → Lf (.cap q) := fun q hq =>
    ⟨boundaryIn_cap (hgood q hq).1 (hgood q hq).2, hnt _ (fun _ _ _ h => by cases h)⟩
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
    intro a M Y ha hM
    have hMo : M ∈ (𝕋).oldLetters := routeBankLetter_old X 𝐑 hM
    have hNo : (𝐂𝐚𝐭).trW Y M ∈ (𝕋).oldLetters := routeBankLetter_old X 𝐑 (trW_bank X Y hM)
    have hMl : (M, false) ∈ (𝐂𝐚𝐭).letters := plusOld_letters X B V (x := (M, false)) hMo
    have hNl : ((𝐂𝐚𝐭).trW Y M, false) ∈ (𝐂𝐚𝐭).letters := plusOld_letters X B V (x := (_, false)) hNo
    have hsrc : portWordAt ws ((𝐂𝐚𝐭).transAddr r.program a.1 a.2 (M, false) true, false) =
        portWordAt ((𝐂𝐚𝐭).plusProgram r.program) a ++ [(M, false)] := by
      rw [hpre _ (PlusCatalogue.transAddr_lt ha.1 a.2 hMl true)]
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [PlusCatalogue.word_transAddr _ _ a.1 ha.1 a.2 _ hMl true, if_pos rfl,
        word_portNode (q := a.1) (hq := ha.1) (b := a.2)]
      rfl
    have htgt : portWordAt ws ((𝐂𝐚𝐭).transAddr r.program a.1 a.2 ((𝐂𝐚𝐭).trW Y M, false) false, false) =
        ((𝐂𝐚𝐭).trW Y M, false) :: portWordAt ((𝐂𝐚𝐭).plusProgram r.program) a := by
      rw [hpre _ (PlusCatalogue.transAddr_lt ha.1 a.2 hNl false)]
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [PlusCatalogue.word_transAddr _ _ a.1 ha.1 a.2 _ hNl false, if_neg (by simp),
        word_portNode (q := a.1) (hq := ha.1) (b := a.2)]
      rfl
    refine ⟨boundaryIn_table ?_ ?_, fun l a' b' h => ?_⟩
    · rw [hsrc]
      refine wordGood_old X B V Xc hXl (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · exact ha.2 x hx
      · rw [List.mem_singleton.mp hx]; exact hMo
    · rw [htgt]
      refine wordGood_old X B V Xc hXl (fun x hx => ?_)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hNo
      · exact ha.2 x hx
    · injection h with hl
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
    · exact (⟨boundaryIn_select (fun b hb => by rw [List.mem_singleton.mp hb]; exact plusGood_old X B V ha),
        hnt _ (fun _ _ _ h => by cases h)⟩ : Lf _)
    · exact (⟨boundaryIn_read (plusGood_old X B V ha), hnt _ (fun _ _ _ h => by cases h)⟩ : Lf _)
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
  have hocc : ∀ t s g k, (𝐂𝐚𝐭).fixed t (legWord r.program s) (legWord r.program g) = some k → Lf (.occ k) := by
    intro t s g k hk
    obtain ⟨hi', ho'⟩ := (𝐂𝐚𝐭).fixed_words t _ _ k hk
    refine ⟨boundaryIn_occ (fun a ha => ?_) (fun a ha => ?_), hnt _ (fun _ _ _ h => by cases h)⟩
    · exact hmapG _ a (by have h := hi' ▸ ha; exact h)
    · exact hmapG _ a (by have h := ho' ▸ ha; exact h)
  have hsel : ∀ t s g k, (𝐂𝐚𝐭).fixed t (legWord r.program s) (legWord r.program g) = some k →
      Lf (.select (((𝐂𝐚𝐭).flatW (legWord r.program g)).map (plusDataKit X B V).X.letterOf)) :=
    fun t s g k _ => ⟨boundaryIn_select (fun a ha => hmapG _ a ha), hnt _ (fun _ _ _ h => by cases h)⟩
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
    (fun i t w sg core hi hsg hcr => kit_islandCore_core X B V K Xc hXl r hcov hold ws hws i t w sg core hi hsg hcr)
  obtain ⟨-, h1, h2⟩ := leavesOut_portsCoresC Xc ws 𝐆 (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤)
    (plusSm X 𝐑 𝐱) (plusLo X 𝐑 𝐱) (fun l a b h => h.2 l a b rfl) (fun s h => h.1) (fun s h => h) _ hLO
  exact ⟨h1, h2⟩

end SymPlGH.Paper.Section14Record
