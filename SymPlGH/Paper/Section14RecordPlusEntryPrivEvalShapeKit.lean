module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootShapeAt
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPortsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKitBanks
public import SymPlGH.Paper.Section14RecordPlusEntryPrivShapeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLeafWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSIsland
public import SymPlGH.Paper.Section14RecordPlusEntryFactsStates
public import SymPlGH.Paper.Section14RecordPlusEvalLayout
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkFacts

/-!
# The shape of the evaluation expression at the kit (Section 14.10)

At the kit the evaluation expression of a covered record with old flattened words, legs in its program and listed
readouts of the sides at its detached trees, over a program extending the program of the evaluation, has the shape
of `privEvalShapeAt` at the label classes of the island cores of the route and the words of the leaves of the island
data of `D⁺` (`kit_privEvalShapeAt`): the tables outside the island cores are transports, the caps outside them are off
the rails, the tables of the cores are core tables, the layers of readers are within the arity of the coupons, and the
transport tables read line letters. The leaves of an island core written after a program lie on the words of the
leaves whenever the letter ports of the letters of its listed readouts read their letters
(`islandDecWords_of_listsOn`).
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
  (W : WordProgram) (word : ℕ → Word) (lab : ℕ → ℕ) (Zs : List Word)

/-- The concatenated word of the ports of the letters of a word is the word, when the port of every letter of the word
reads its letter. -/
theorem crossWord_wordPortsOn : ∀ w : Word, (∀ a ∈ w, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) →
    SymPlGH.Record.Direct.crossWord word (wordPorts leafP w) = w
  | [], _ => rfl
  | a :: w, h => by
      have ih := crossWord_wordPortsOn w (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [wordPorts, SymPlGH.Record.Direct.crossWord, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [h a List.mem_cons_self, ih]
      rfl

/-- The word of a written word of the recursion of a subtree, at its offset in the recursion of the tree, when the
letter ports of the letters of the words of its listed readouts read their letters. -/
theorem islandDecWords_auxOn
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ →
      W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ) :
    ∀ (t : GPTree) (k : ℕ), (∀ j ξ, (islandLists leafP A Zw t)[j]? = some ξ →
        (islandLists leafP A Zw g₀)[k + j]? = some ξ) → (∀ d ∈ t.decs, Zw d ∈ Zs) →
      (∀ d ∈ t.decs, ∀ a ∈ Zw d, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) →
      islandDecWords (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec) W Zs
        (t.toG word lab Zw) k
  | .unit, _, _, _, _ => trivial
  | .prod a b, k, hsub, hZ, hl => by
      refine ⟨islandDecWords_auxOn hW a k (fun j ξ h => ?_) (fun d hd => hZ d (List.mem_append_left _ hd))
        (fun d hd => hl d (List.mem_append_left _ hd)), ?_⟩
      · refine hsub j ξ ?_
        simp only [islandLists]
        rw [List.getElem?_append_left (by
          have := (List.getElem?_eq_some_iff.mp h).1
          exact this)]
        exact h
      · rw [GPTree.islandWords_toG]
        refine islandDecWords_auxOn hW b (k + a.islandWords) (fun j ξ h => ?_)
          (fun d hd => hZ d (List.mem_append_right _ hd)) (fun d hd => hl d (List.mem_append_right _ hd))
        have h' := hsub (a.islandWords + j) ξ (by
          simp only [islandLists]
          rw [List.getElem?_append_right (by rw [length_islandLists]; omega), length_islandLists]
          simpa using h)
        rwa [← Nat.add_assoc] at h'
  | .strip y c, k, hsub, hZ, hl => by
      refine islandDecWords_auxOn hW c (k + 3) (fun j ξ h => ?_) hZ hl
      have h' := hsub (3 + j) ξ (by
        simp only [islandLists]
        rw [List.getElem?_append_right (by simp)]
        simpa using h)
      rwa [show k + (3 + j) = k + 3 + j by omega] at h'
  | .dec d, k, hsub, hZ, hl => by
      have h0 := hsub 0 (wordPorts leafP (Zw d)) (by simp [islandLists])
      have h3 : (islandPortLists leafP A Zw g₀)[3 + k]? = some (wordPorts leafP (Zw d)) := by
        unfold islandPortLists
        rw [List.getElem?_append_right (by simp)]
        simpa using h0
      show portWordAt W (islandAddr leafP A Zw m g₀ (3 + k), false) ∈ Zs
      rw [portWordAt, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), hW _ _ h3,
        crossWord_wordPortsOn leafP word (Zw d) (hl d (by simp [GPTree.decs]))]
      exact hZ d (by simp [GPTree.decs])

/-- **The leaves of an island core written after a program are on the words of the leaves**, when the written words
are the words of the port lists, the letter ports of the letters of the words of its listed readouts read their
letters, and every `Zw d` is a word of the leaves. -/
theorem islandDecWords_of_listsOn
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ →
      W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ)
    (hZ : ∀ d ∈ g₀.decs, Zw d ∈ Zs)
    (hl : ∀ d ∈ g₀.decs, ∀ a ∈ Zw d, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) :
    islandDecWords (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec) W Zs
      (g₀.toG word lab Zw) 0 :=
  islandDecWords_auxOn leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec W word lab Zs hW g₀ 0
    (fun j ξ h => by simpa using h) hZ hl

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

/-- **The rail of the route reads no old letter.** -/
theorem routeRail_oldName (a : Letter) (ha : a.1 ∈ (𝐂𝐚𝐭).oldNames) : routeRail X a = false := by
  rw [routeRail_eq X 𝐑, decide_eq_false_iff_not]
  rintro (h | h)
  · exact (routeStrand_names X 𝐑 false).2 (show (routeTable X 𝐑).L.strandL ∈ (routeTable X 𝐑).oldLetters from h ▸ ha)
  · exact (routeStrand_names X 𝐑 true).2 (show (routeTable X 𝐑).L.strandR ∈ (routeTable X 𝐑).oldLetters from h ▸ ha)

/-- **The coupons of `D⁺` at the kit have arity at least one**: a transport has two inputs. -/
theorem one_le_couponArity_kit : 1 ≤ couponArity (plusRD X 𝐑 𝐱).signature := by
  have h := (le_couponArity (plusTp X 𝐑 𝐱 (0, false) 0)).1
  rw [plusTp_input] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- **The fixed tensors of a record at the kit read at most the arity of the coupons.** -/
theorem kit_fixed_le (ws : WordProgram) :
    ∀ t s g k, (𝐂𝐚𝐭).fixed t (legWord ws s) (legWord ws g) = some k →
      (((𝐂𝐚𝐭).flatW (legWord ws g)).map (plusDataKit X B V).X.letterOf).length ≤
        couponArity (plusDataKit X B V).R.signature := by
  intro t s g k h
  have h2 := ((𝐂𝐚𝐭).fixed_words t _ _ k h).2
  have := (le_couponArity k).2
  rw [h2] at this
  exact this

/-- **The written words of the island core of a detached node of a covered record at the kit are the words of its
port lists over the program of `D⁺`**, on a word program extending the program of the evaluation. -/
theorem kit_word_islandAddr (r : Record) (ws' : WordProgram)
    (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree)
    (hi : r.exprs[i]? = some (.detached t w)) (hsg : evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg) :
    ∀ k ξ, (islandPortLists ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1) sg.2.2)[k]? =
        some ξ →
      ws'.word (islandAddr ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1)
        (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 k) =
        SymPlGH.Record.Direct.crossWord ((𝐂𝐚𝐭).plusProgram r.program).word ξ := by
  have hg : sg.2.2 = (𝐂𝐚𝐭).detachedP r.program t := by
    unfold evalDetached at hsg
    split at hsg
    · cases hsg; rfl
    · cases hsg
  have hcol : (𝐂𝐚𝐭).colourLetter sg.1 false = (𝐂𝐚𝐭).colour sg.1 := by
    simp [PlusCatalogue.colourLetter]
  have hAm : (𝐂𝐚𝐭).colourLetter sg.1 false ∈ (𝐂𝐚𝐭).letters := by
    rw [hcol]; exact ((𝐂𝐚𝐭).colour_mem sg.1).1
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
  intro k ξ hk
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

/-- **The shape of the evaluation expression at the kit**: for a covered record with old
flattened words, legs in its program and listed readouts of the sides at its detached trees, over a program
extending the program of the evaluation, `privEvalShapeAt` at the label classes of the island cores of the route, the
words of the leaves of the island data `plusIslandC` and its transport label, the rail of the route, and the transport
tables reading line letters (`privTransLine`). -/
theorem kit_privEvalShapeAt (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    CExpr.CoreTablesIn (fun l => decide (l ≠ plusTrLabel X 𝐑)) (isIslandC (coreCloseL 𝐤)) 𝐜𝐄 ∧
      CExpr.CapsOffRailsC (isIslandC (coreCloseL 𝐤)) ws' (routeRail X) 𝐜𝐄 ∧
      (∀ J, COccurs J 𝐜𝐄 → isIslandC (coreCloseL 𝐤) J = true → ∀ g, COccurs g J →
        CoreTab (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) (plusIslandI_Zs X B) ws'
          (plusTrLabel X 𝐑) g) ∧
      𝐜𝐄.LayersLE (couponArity (plusRD X 𝐑 𝐱).signature) ∧
      (∀ g, COccurs g 𝐜𝐄 → ∀ l a b, g = .table l a b → l = plusTrLabel X 𝐑 →
        privTransLine 𝐡𝐝₀ ws' (plusTrLabel X 𝐑) (plusIslandC X B V NT) g) := by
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
  have hDl : ∀ s, (𝐤) ((𝐄𝐯).labDl s) = some (.dl s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dl s)) = some (.dl s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  refine privEvalShapeAt 𝐄𝐯 K r hcov ws' hpre (routeRail X) (routeRail_oldName X B V) hold (kitWiresOld X B V) hin
    (fun g => privTransLine 𝐡𝐝₀ ws' (plusTrLabel X 𝐑) (plusIslandC X B V NT) g)
    (fun a M N ha hM => privTransLine_transAddr X B V (plusIslandC X B V NT)
      (plusEvalTableT_htr X 𝐑 𝐱 (kitIslandTableI X B V)) r ws' hpre a M N ha hM)
    (one_le_couponArity_kit X B V) (kit_fixed_le X B V r.program) sel starts
    (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) (plusIslandI_Zs X B) (plusTrLabel X 𝐑) rfl ?_
    (fun i t w sg hi hsg => kitDetached_closeL X B V NT K r hcov t w sg (List.mem_of_getElem? hi) hsg)
    (fun s => by unfold coreLocalL; rw [hCu]) (fun s => by unfold coreLocalL; rw [hDp])
    (fun s => by unfold coreStripL; rw [hSl]) (fun s => by unfold coreLeafL; rw [hDl])
    (fun i t w sg hi hsg => ne_plusTrLabel_of_coreOf X
      (kitCloseLabel_coreOf X B V sg.1 (kitDetached_bank X B V K r hcov (List.mem_of_getElem? hi) hsg)))
    (fun s => ne_plusTrLabel_of_coreOf X (hCu s)) (fun s => ne_plusTrLabel_of_coreOf X (hDp s))
    (fun s => ne_plusTrLabel_of_coreOf X (hSl s)) (fun s => ne_plusTrLabel_of_coreOf X (hDl s)) ?_
  · unfold coreCloseL
    rw [plusTrLabel_coreOf X]
  · intro i t w sg hi hsg
    refine islandDecWords_of_listsOn _ _ _ _ _ _ _ _ _ _ _ _ ws' _ _ _
      (kit_word_islandAddr X B V K r ws' hws i t w sg hi hsg) ?_ ?_
    · intro d hd
      exact kitDecZ_mem X B sg.1 (hdec i t w sg hi hsg d hd)
    · intro d _ a ha
      exact portWord_leafAddr X B V r.program (plusOld_letters X B V (B.old _ a ha))

end SymPlGH.Paper.Section14Record
