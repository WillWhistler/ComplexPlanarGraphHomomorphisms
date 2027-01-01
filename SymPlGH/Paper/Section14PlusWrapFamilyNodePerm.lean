module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsStrings
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1Plus
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatDSlots

/-!
# Lemma 14.36 at the table of `D⁺`: the permutation of a node of the diagram of a record is that of its word

The permutation `π_Y` of a node `Y` of the diagram of a closed record of the run, read at the line letters of the
leaves (`plusLineLetterOf`), is the permutation of the word of the node in the program of `D⁺`, read at the untyped
letters, when the letters of the word have old names. A decoration of the program (a concatenation `Y₁ Y` whose second
part is the node itself) is read as its first part, as its word is.

* `plusWordPerm_dualWordN`: the reversed word of the duals has the inverse permutation;
* `plusLineLetterOf_oldN`: at a leaf whose letter has an old name, the line letter of the leaf is its letter;
* `plusNodePerm_wordN`: **the permutation of a node is the permutation of its word**, at a program whose
  concatenations refer to earlier nodes or, in the second part, to the node itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The Morita lines of the expansion. -/
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The untyped letters. -/
local notation "𝐥𝐗" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The program of `D⁺` of a record. -/
local notation "𝐰" r:max => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r

/-- **The reversed word of the duals has the inverse permutation.** -/
theorem plusWordPerm_dualWordN (w : Word) :
    wordPerm (𝐓𝐋𝐔).σ ((WordNode.dualWord w).map 𝐥𝐗) = (wordPerm (𝐓𝐋𝐔).σ (w.map 𝐥𝐗))⁻¹ := by
  induction w with
  | nil => simp [WordNode.dualWord]
  | cons a w ih =>
      have e : (WordNode.dualWord (a :: w)).map 𝐥𝐗 =
          (WordNode.dualWord w).map 𝐥𝐗 ++ [plusLo X (routeTyping X) (concExtra X) (dualLetter a)] := by
        simp only [WordNode.dualWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        rfl
      rw [e, wordPerm_append, ih]
      simp only [wordPerm, List.map_cons, one_mul, mul_inv_rev]
      rw [show (𝐓𝐋𝐔).σ (plusLo X (routeTyping X) (concExtra X) (dualLetter a)) =
        ((𝐓𝐋𝐔).σ (𝐥𝐗 a))⁻¹ from plusWord_hmate X (routeTyping X) (concExtra X) a]

/-- **At a leaf whose letter has an old name the line letter of the leaf is its letter**, at a closed record of the
run. -/
theorem plusLineLetterOf_oldN {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {Y : ℕ} {a : ℕ} {b : Bool}
    (hletter : (𝐰 r).getD Y .empty = .letter a b) (hold : a ∈ (𝐂).oldNames) :
    𝐥𝐭 input Y = 𝐥𝐗 (a, b) := by
  have hxl : ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (plusLo X (routeTyping X) (concExtra X) (a, b))) := by
    intro l
    apply plusLifted_isLine_old X (routeTyping X) (concExtra X) l
    exact plus_front_numbered X (routeTyping X) (concExtra X) (𝐂) (fun _ hm => hm) (F := [(a, b)])
      (fun e he => List.mem_singleton.mp he ▸ hold) _ (by simp)
  have he : plusLetterOf X (Cp := Cp) r Y = plusLo X (routeTyping X) (concExtra X) (a, b) := by
    unfold plusLetterOf
    rw [hletter]
    rfl
  exact (plusLineLetterOf_outcome X S (plusOldLetter X) h Y (he.symm ▸ hxl)).trans he

/-! ## The concatenations of the flattened program -/

section FlatCats

variable (wl : ℕ → Word)

/-- **Every concatenation of the flattened program has its first part earlier and its second part earlier or the
node itself** (a decoration `cat A k` at the address `k`). -/
theorem flatD_cat_refs (ws : WordProgram) (hb : Backward ws) :
    ∀ Y < (flatD wl ws).length, ∀ a b, (flatD wl ws).getD Y .empty = .cat a b → a < Y ∧ b ≤ Y := by
  intro Y hY a b he
  rcases Nat.eq_zero_or_pos Y with rfl | h0
  · rw [flatD_getD_zero] at he; cases he
  obtain ⟨i, hi, k, hk, rfl⟩ := block_decomp wl ws h0 hY
  have haddr := flatAddrD_eq wl ws hi
  cases hnd : ws.getD i .empty with
  | empty =>
      rw [hnd] at hk
      simp only [blockLen] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [flatD_getD_block wl ws hi (by rw [hnd]; simp [blockLen]), hnd] at he
      simp [blockD, DecoNode.eraseAt] at he
  | letter c o =>
      rw [flatD_getD_block wl ws hi (by rw [hnd] at hk ⊢; exact hk), hnd] at he
      rw [hnd] at hk
      simp only [blockLen] at hk
      simp only [blockD] at he
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · rw [spellD_getD_zero] at he; simp [DecoNode.eraseAt] at he
      · obtain ⟨m, hm⟩ : ∃ m, k = 3 * m + 1 ∨ k = 3 * m + 2 ∨ k = 3 * m + 3 :=
          ⟨(k - 1) / 3, by omega⟩
        have hml : m < (flatLetter wl (c, o)).length := by omega
        obtain ⟨e1, e2, p, e3⟩ := spellD_getD (fun j => (0, 0)) (flatBlockStart wl ws i) _ m hml
        rcases hm with rfl | rfl | rfl
        · rw [e3] at he; simp [DecoNode.eraseAt] at he
        · rw [e1] at he
          simp only [DecoNode.eraseAt, WordNode.cat.injEq] at he
          omega
        · rw [e2] at he
          simp only [DecoNode.eraseAt, WordNode.cat.injEq] at he
          omega
  | cat l r =>
      obtain ⟨s, hs, -, e2, e0, e1, hl, hr, -⟩ := flatD_cat wl ws hb hi hnd
      rw [hnd] at hk haddr
      simp only [blockLen] at hk haddr
      have hss : s = flatBlockStart wl ws i := by omega
      subst hss
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · rw [Nat.add_zero, e0] at he
        simp only [WordNode.cat.injEq] at he
        omega
      · rw [e1] at he
        simp only [WordNode.cat.injEq] at he
        omega
      · rw [e2] at he
        simp only [WordNode.cat.injEq] at he
        omega
  | dual j =>
      obtain ⟨s, hs, -, e1, e0, hj, -⟩ := flatD_dual wl ws hb hi hnd
      rw [hnd] at hk haddr
      simp only [blockLen] at hk haddr
      have hss : s = flatBlockStart wl ws i := by omega
      subst hss
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero, e0] at he
        simp only [WordNode.cat.injEq] at he
        omega
      · rw [e1] at he; cases he

end FlatCats

/-- **The concatenations of the program of `D⁺` of a closed record of the run, below `n0`, refer to earlier nodes or,
in the second part, to the node itself.** -/
theorem plusTws_cat_refs {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) :
    ∀ Y' < (𝐂).n0 r.program, ∀ a b, (𝐰 r).getD Y' .empty = .cat a b → a < Y' ∧ b ≤ Y' := by
  obtain ⟨-, -, -, -, hi, -⟩ := S.pieces.outcome_spec h
  have hf : ∀ ws, (𝐂).flat ws = flatD (routeBlocks X).wl ws := fun _ => rfl
  intro Y' hY' a b he
  rw [tws_getD_flatD hf hY'] at he
  have hn0 : (𝐂).n0 r.program = (flatD (routeBlocks X).wl r.program).length := by
    unfold PlusCatalogue.n0; rw [hf]
  exact flatD_cat_refs (routeBlocks X).wl r.program hi.backward Y' (by omega) a b he

set_option maxHeartbeats 4000000 in
/-- **The permutation of a node of the diagram of a closed record of the run is the permutation of its word**: at a
node `Y` of the diagram, when every concatenation of the program below `n0` has its first part earlier and its second
part earlier or the node itself (a decoration), and the letters of the word of `Y` in the program of `D⁺` have old
names, the permutation `π_Y` read at the line letters of the leaves is the permutation of the word read at the untyped
letters. -/
theorem plusNodePerm_wordN {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root))
    (hcat : ∀ Y' < (𝐂).n0 r.program, ∀ a b, (𝐰 r).getD Y' .empty = .cat a b → a < Y' ∧ b ≤ Y') :
    ∀ Y < (𝐂).n0 r.program, (∀ l ∈ (𝐰 r).word Y, l.1 ∈ (𝐂).oldNames) →
      nodePerm (T := 𝐓𝐋) (Record.ribbonDiagram (𝐂) (recordKit X Cp.tagPeriod) r) (𝐥𝐭 input) Y =
        wordPerm (𝐓𝐋𝐔).σ (((𝐰 r).word Y).map 𝐥𝐗) := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro hY hold
  rw [nodePerm_eq, progNode_rd hY]
  have hw := word_eq_readBefore (𝐰 r) Y
  rw [hw] at hold ⊢
  cases hnd : (𝐰 r).getD Y .empty with
  | empty =>
      simp [convNode, WordNode.read]
  | letter a b =>
      rw [hnd] at hold
      simp only [convNode, WordNode.read, List.map_cons, List.map_nil, wordPerm, one_mul]
      rw [plusLineLetterOf_oldN X S h hnd (hold (a, b) (by simp [WordNode.read]))]
  | cat a b =>
      rw [hnd] at hold
      obtain ⟨ha, hb⟩ := hcat Y hY a b hnd
      rcases Nat.lt_or_ge b Y with hb' | hb'
      · simp only [WordNode.read, ha, hb', ↓reduceIte, List.mem_append] at hold
        simp only [convNode, ha, hb', and_self, ↓reduceDIte, WordNode.read, ↓reduceIte, List.map_append,
          wordPerm_append]
        rw [ih a ha (by omega) (fun l hl => hold l (Or.inl hl)), ih b hb' (by omega) (fun l hl => hold l (Or.inr hl))]
      · have hbY : b = Y := le_antisymm hb hb'
        subst hbY
        simp only [WordNode.read, ha, lt_irrefl, ↓reduceIte, List.append_nil] at hold
        simp only [convNode, ha, lt_irrefl, and_false, and_self, ↓reduceDIte, WordNode.read, ↓reduceIte,
          List.append_nil]
        exact ih a ha (by omega) hold
  | dual a =>
      rw [hnd] at hold
      by_cases ha : a < Y
      · simp only [WordNode.read, ha, ↓reduceIte] at hold
        simp only [convNode, ha, ↓reduceDIte, WordNode.read, ↓reduceIte]
        rw [plusWordPerm_dualWordN X, ih a ha (by omega) (fun l hl => by
          have : (l.1, !l.2) ∈ WordNode.dualWord ((𝐰 r).word a) := by
            simp only [WordNode.dualWord, List.mem_map, List.mem_reverse]
            exact ⟨l, hl, rfl⟩
          exact hold (l.1, !l.2) this)]
      · simp [convNode, ha, WordNode.read, WordNode.dualWord]

/-- **The permutation of a node of the diagram of a closed record of the run is the permutation of its word**, when the
letters of the word have old names. -/
theorem plusNodePerm_word_run {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {Y : ℕ} (hY : Y < (𝐂).n0 r.program)
    (hold : ∀ l ∈ (𝐰 r).word Y, l.1 ∈ (𝐂).oldNames) :
    nodePerm (T := 𝐓𝐋) (Record.ribbonDiagram (𝐂) (recordKit X Cp.tagPeriod) r) (𝐥𝐭 input) Y =
      wordPerm (𝐓𝐋𝐔).σ (((𝐰 r).word Y).map 𝐥𝐗) :=
  plusNodePerm_wordN X S h (plusTws_cat_refs X S h) Y hY hold

/-- **The permutation of the node of a key is that of the string of the wrap, or its inverse**: at a closed record of
the run, when the string `Y` of a wrap is the port word of the node `Y_n` of its key at the side `b` and the letters
of the word of `Y_n` have old names, `π_{Y_n}` is the permutation of `Y` at the side `false` and its inverse at the
side `true` (the premises `hnode`, `hnode′` of `plusWrapOffP_inner`, `plusWrapOffRP_inner`). -/
theorem plusWrap_hnode {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) (b : Bool)
    {Y : List Letter} (hword : Y = portWordAt (𝐰 r) (Yn, b))
    (hold : ∀ l ∈ (𝐰 r).word Yn, l.1 ∈ (𝐂).oldNames) :
    nodePerm (T := 𝐓𝐋) (Record.ribbonDiagram (𝐂) (recordKit X Cp.tagPeriod) r) (𝐥𝐭 input) Yn =
      (if b then (wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗))⁻¹ else wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗)) := by
  rw [plusNodePerm_word_run X S h hYn hold, hword]
  cases b
  · rfl
  · simp only [portWordAt, ↓reduceIte, plusWordPerm_dualWordN X, inv_inv]

end SymPlGH.Paper.Section14Record
