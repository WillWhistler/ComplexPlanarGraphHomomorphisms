module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalShapeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafShape
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitDec
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCrossLetters

/-!
# The decoder leaves of the evaluation expression at the kit (Section 14.10, Lemma 14.47; Lemma 14.37)

A listed readout of a tree at the index of its written words is the readout of one of its listed readouts, and its
written word is the word of that readout (`decIn_toG`). At the kit the island cores of the evaluation expression of a
covered record have their decoder leaves, and its leaves outside the island cores are transports
(`kit_decLeavesOut`); so the chain of every letter of every leaf table that passes it is found (`kit_islLeafChain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Lists

variable {n : ℕ} {S : CouponSignature n} (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word)
  (m : ℕ) (g₀ : GPTree) (empty : ℕ × Bool) (labCl labCu labDp labSl labDl : ℕ) (dec : ℕ → Option (Fin S.coupons))
  (W : WordProgram) (word : ℕ → Word) (lab : ℕ → ℕ)

/-- **A listed readout of the tree of a subtree is the readout of one of its listed readouts**, and its written word
is the word of that readout, when the written words are the words of the port lists and the letter ports of the
letters of the words of the listed readouts read their letters. -/
theorem decIn_toG
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ →
      W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ) :
    ∀ (t : GPTree) (k : ℕ), (∀ j ξ, (islandLists leafP A Zw t)[j]? = some ξ →
        (islandLists leafP A Zw g₀)[k + j]? = some ξ) →
      (∀ d ∈ t.decs, ∀ a ∈ Zw d, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) →
      ∀ {k' l' : ℕ} {Z : Word}, DecIn (t.toG word lab Zw) k k' l' Z →
        ∃ d ∈ t.decs, l' = lab d ∧ Z = Zw d ∧
          portWordAt W ((islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec).wp k') = Zw d
  | .unit, _, _, _, _, _, _, h => by cases h
  | .prod a b, k, hsub, hl, k', l', Z, h => by
      cases h with
      | prodL h =>
          obtain ⟨d, hd, h1, h2, h3⟩ := decIn_toG hW a k (fun j ξ h => hsub j ξ (by
              simp only [islandLists]
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
              exact h))
            (fun d hd => hl d (List.mem_append_left _ hd)) h
          exact ⟨d, List.mem_append_left _ hd, h1, h2, h3⟩
      | prodR h =>
          rw [GPTree.islandWords_toG] at h
          obtain ⟨d, hd, h1, h2, h3⟩ := decIn_toG hW b (k + a.islandWords) (fun j ξ h => by
              have h' := hsub (a.islandWords + j) ξ (by
                simp only [islandLists]
                rw [List.getElem?_append_right (by rw [length_islandLists]; omega), length_islandLists]
                simpa using h)
              rwa [← Nat.add_assoc] at h')
            (fun d hd => hl d (List.mem_append_right _ hd)) h
          exact ⟨d, List.mem_append_right _ hd, h1, h2, h3⟩
  | .strip y c, k, hsub, hl, k', l', Z, h => by
      cases h with
      | strip h =>
          exact decIn_toG hW c (k + 3) (fun j ξ h => by
              have h' := hsub (3 + j) ξ (by
                simp only [islandLists]
                rw [List.getElem?_append_right (by simp)]
                simpa using h)
              rwa [show k + (3 + j) = k + 3 + j by omega] at h') hl h
  | .dec d, k, hsub, hl, k', l', Z, h => by
      cases h
      have h0 := hsub 0 (wordPorts leafP (Zw d)) (by simp [islandLists])
      have h3 : (islandPortLists leafP A Zw g₀)[3 + k]? = some (wordPorts leafP (Zw d)) := by
        unfold islandPortLists
        rw [List.getElem?_append_right (by simp)]
        simpa using h0
      refine ⟨d, by simp [GPTree.decs], rfl, rfl, ?_⟩
      show portWordAt W (islandAddr leafP A Zw m g₀ (3 + k), false) = Zw d
      rw [portWordAt, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), hW _ _ h3,
        crossWord_wordPortsOn leafP word (Zw d) (hl d (by simp [GPTree.decs]))]

end Lists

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
local notation "𝐡𝐝₀" => (plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2


/-- **At the kit the evaluation expression has its leaves outside the island cores off the leaf labels and its island
cores have their decoder leaves**, when the decoder of every listed readout has more outputs than letters in the word
of the readout. -/
theorem kit_decLeavesOut (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hout : ∀ s d, d ∈ B.decs s → ∀ kd, kitDec X B V (B.label s d) = some kd →
      (B.wl (B.block s d)).length ≤ (((plusRD X 𝐑 𝐱).signature.output kd).dropLast).length)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    LeavesOut (isIslandC (coreCloseL 𝐤))
      (privOutLeaf 𝐂𝐚𝐭 ws' (routeRail X) (fun _ => True) (couponArity (plusRD X 𝐑 𝐱).signature))
      (DecLeaves ws' (coreLeafL 𝐤)) 𝐜𝐄 := by
  have hpre := kit_portWord_pre X B V K r ws' hws
  have hCu : ∀ s, (𝐤) ((𝐄𝐯).labCu s) = some (.cu s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.cu s)) = some (.cu s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hDp : ∀ s, (𝐤) ((𝐄𝐯).labDp s) = some (.dp s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dp s)) = some (.dp s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hSl : ∀ s, (𝐤) ((𝐄𝐯).labSl s) = some (.sl s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = some (.sl s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  refine leavesOut_privOutMem 𝐄𝐯 K r hcov ws' hpre (routeRail X) (routeRail_oldName X B V) hold (kitWiresOld X B V)
    hin (fun _ => True) (fun _ _ _ _ _ => trivial) _ (one_le_couponArity_kit X B V) (kit_fixed_le X B V r.program)
    sel starts (fun i t w sg core hi hsg hc => ⟨?_, ?_⟩)
  · unfold islandCore at hc
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact kitDetached_closeL X B V NT K r hcov t w sg (List.mem_of_getElem? hi) hsg
  · have hb := kitDetached_bank X B V K r hcov (List.mem_of_getElem? hi) hsg
    have hcol : (𝐂𝐚𝐭).colourLetter sg.1 false ∈ (𝐂𝐚𝐭).letters := by
      have : (𝐂𝐚𝐭).colourLetter sg.1 false = (𝐂𝐚𝐭).colour sg.1 := by simp [PlusCatalogue.colourLetter]
      rw [this]; exact ((𝐂𝐚𝐭).colour_mem sg.1).1
    refine islandCore_decLeaves ws' _ (coreLeafL 𝐤)
      (by show coreLeafL 𝐤 ((𝐄𝐯).labDp sg.1) = false; unfold coreLeafL; rw [hDp])
      (fun _ => by show coreLeafL 𝐤 ((𝐄𝐯).labSl sg.1) = false; unfold coreLeafL; rw [hSl])
      (by show coreLeafL 𝐤 (kitCloseLabel X B V sg.1 sg.2.1) = false; unfold coreLeafL
          rw [kitCloseLabel_coreOf X B V sg.1 hb])
      (by show coreLeafL 𝐤 ((𝐄𝐯).labCu sg.1) = false; unfold coreLeafL; rw [hCu]) ?_ ?_ ?_ hc
    · show (portWordAt ws' ((𝐂𝐚𝐭).leafAddr r.program (((𝐂𝐚𝐭).colourLetter sg.1 false).1,
        !((𝐂𝐚𝐭).colourLetter sg.1 false).2), false)).length = 1
      have hm := (𝐂𝐚𝐭).letters_dual _ hcol
      rw [hpre _ (leafAddr_lt_len X B V r.program hm), portWord_leafAddr X B V r.program hm]
      rfl
    · show (portWordAt ws' ((𝐂𝐚𝐭).emptyAddr r.program, false)).length = 0
      rw [hpre _ (emptyAddr_lt_plusProgram (Cat := 𝐂𝐚𝐭) (ws := r.program))]
      simp [portWordAt, PlusCatalogue.word_emptyAddr]
    · intro k' l' Zw kd hD hkd
      obtain ⟨d, hd, rfl, rfl, hw⟩ := decIn_toG ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false)
        ((𝐄𝐯).decZ sg.1) (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 ((𝐂𝐚𝐭).emptyAddr r.program, false) ((𝐄𝐯).labCl sg.1 sg.2.1)
        ((𝐄𝐯).labCu sg.1) ((𝐄𝐯).labDp sg.1) ((𝐄𝐯).labSl sg.1) ((𝐄𝐯).labDl sg.1) ((𝐄𝐯).decs sg.1) ws'
        ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1) (kit_word_islandAddr X B V K r ws' hws i t w sg hi hsg)
        sg.2.2 0 (fun j ξ h => by simpa using h)
        (fun d _ a ha => portWord_leafAddr X B V r.program (plusOld_letters X B V (B.old _ a ha))) hD
      rw [hw]
      exact hout sg.1 d (hdec i t w sg hi hsg d hd) kd hkd

/-- **At the kit the chain of every letter of every leaf table of the evaluation expression that passes it is
found** (Lemma 14.47): it starts at the reader of the outputs of the decoder of the leaf and runs along the
two bands of the decoder leaf and across the leaf. -/
theorem kit_islLeafChain (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hout : ∀ s d, d ∈ B.decs s → ∀ kd, kitDec X B V (B.label s d) = some kd →
      (B.wl (B.block s d)).length ≤ (((plusRD X 𝐑 𝐱).signature.output kd).dropLast).length)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ rail (plusIslandTableI X B V)) ws' 𝐜𝐄 =
      some (E, ps)) {o l : ℕ} {s t : ℕ × Bool} (he : (o, CExpr.table l s t) ∈ leavesFrom 𝐜𝐄 0)
    (hl : coreLeafL 𝐤 l = true) {k : ℕ} (hk : k < (portWordAt ws' t).length)
    (hp : privPasses X 𝐑 (coreLeafL 𝐤) ws' l s t k) :
    ∃ (v i₀ : ℕ), islLeafChain ws' 𝐜𝐄 o s k = some (v, [(some (FlowStep.band (i₀ + 1) k), true),
      (some (FlowStep.band i₀ (1 + k)), true), (some (FlowStep.cross o k), true)]) := by
  have hLO := kit_decLeavesOut X B V K NT r hcov hold hin hdec hout sel starts ws' hws
  have hcont : tableCont ws' s (portWordAt ws' s).length k = 1 + k := by
    rcases hp with hp | hp
    · exact absurd hp.1 (coreLeafL_ne_trLabel l hl)
    · rw [hp.2.2]; omega
  have hcr := privCross_kit rail ws' 𝐜𝐄 hE o l s t k he hk hp
  refine islLeafChain_found ws' (coreLeafL 𝐤) hLO (fun l' a b h => ?_) he hl hk (by omega) hcont
  rw [(h.1 l' a b rfl).1]
  exact coreLeafL_trLabel

end SymPlGH.Paper.Section14Record
