module

public import SymPlGH.Paper.Section14PlusWrapFamilyNodePerm
public import SymPlGH.Paper.Section14PlusStringLetters
public import SymPlGH.Paper.Section14PlusKeyDiscWrap

/-!
# The untyped word of a key of a wrap

We need the actual word at the key, since the permutation of the word does
not determine the reader sorts. The proof follows the concatenation and
decoration clauses of the closed diagram.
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

open SymPlGH.Paper.StepsDiscs
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The untyped letters. -/
local notation "𝐥𝐗" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The program of `D⁺` of a record. -/
local notation "𝐰" r:max => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r

local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐃𝐠" r:max => Record.ribbonDiagram (𝐂) (recordKit X Cp.tagPeriod) r

/-- Reading a reversed word of duals on the lifted alphabet. -/
theorem plusNodeWord_dual_map (w : Word) :
    (WordNode.dualWord w).map 𝐥𝐗 = (w.map 𝐥𝐗).reverse.map dualAt := by
  rw [WordNode.dualWord, List.map_map, ← List.map_reverse]
  erw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact (plusCore X (routeTyping X) (concExtra X)).lo_dual a

set_option maxHeartbeats 4000000 in
/-- The node word equals the record word below the flat boundary. -/
theorem plusNodeWord_wordN {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root))
    (hcat : ∀ Y' < (𝐂).n0 r.program, ∀ a b, (𝐰 r).getD Y' .empty = .cat a b → a < Y' ∧ b ≤ Y') :
    ∀ Y < (𝐂).n0 r.program, (∀ l ∈ (𝐰 r).word Y, l.1 ∈ (𝐂).oldNames) →
      plusNodeWord (𝐃𝐠 r) (𝐥𝐭 input) dualAt Y = ((𝐰 r).word Y).map 𝐥𝐗 := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro hY hold
  rw [plusNodeWord_eq, progNode_rd hY]
  have hw := word_eq_readBefore (𝐰 r) Y
  rw [hw] at hold ⊢
  cases hnd : (𝐰 r).getD Y .empty with
  | empty =>
      simp [convNode, WordNode.read]
      rfl
  | letter a b =>
      rw [hnd] at hold
      simp only [convNode, WordNode.read, List.map_cons, List.map_nil]
      rw [plusLineLetterOf_oldN X S h hnd (hold (a, b) (by simp [WordNode.read]))]
      rfl
  | cat a b =>
      rw [hnd] at hold
      obtain ⟨ha, hb⟩ := hcat Y hY a b hnd
      rcases Nat.lt_or_ge b Y with hb' | hb'
      · simp only [WordNode.read, ha, hb', ↓reduceIte, List.mem_append] at hold
        simp only [convNode, ha, hb', and_self, ↓reduceDIte, WordNode.read, ↓reduceIte, List.map_append]
        rw [ih a ha (by omega) (fun l hl => hold l (Or.inl hl)), ih b hb' (by omega) (fun l hl => hold l (Or.inr hl))]
        rfl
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
        rw [plusNodeWord_dual_map X, ih a ha (by omega) (fun l hl => by
          have : (l.1, !l.2) ∈ WordNode.dualWord ((𝐰 r).word a) := by
            simp only [WordNode.dualWord, List.mem_map, List.mem_reverse]
            exact ⟨l, hl, rfl⟩
          exact hold (l.1, !l.2) this)]
        rfl
      · simp [convNode, ha, WordNode.read, WordNode.dualWord]
        rfl

/-- Record-level interface with the concatenation bounds of the closed run. -/
theorem plusNodeWord_word_run {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root))
    {Y : ℕ} (hY : Y < (𝐂).n0 r.program) (hold : ∀ l ∈ (𝐰 r).word Y, l.1 ∈ (𝐂).oldNames) :
    plusNodeWord (𝐃𝐠 r) (𝐥𝐭 input) dualAt Y = ((𝐰 r).word Y).map 𝐥𝐗 :=
  plusNodeWord_wordN X S h (plusTws_cat_refs X S h) Y hY hold

local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a

/-- The right front of an ordinary key has the duals of the key's letters,
in the same outside-in order. -/
theorem plusWrap_bandWord_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root))
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {Y : List Letter}
    (hword : Y = portWordAt (𝐰 r) (Yn, false))
    (hold : ∀ l ∈ (𝐰 r).word Yn, l.1 ∈ (𝐂).oldNames) (f : ℕ → ∀ a, Fin ((𝐫𝐝) a)) :
    (frontOfNums (Y.map fun x => 𝐥𝐨 (dualLetter x)) f).letters =
      (plusNodeWord (𝐃𝐠 r) (𝐥𝐭 input) dualAt Yn).map dualAt := by
  rw [frontOfNums_letters, plusNodeWord_word_run X S h hYn hold, hword]
  erw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact (plusCore X (routeTyping X) (concExtra X)).lo_dual a

/-- The right front of a dual key, read from the inside out, is the key word. -/
theorem plusWrap_bandWord_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root))
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {Y : List Letter}
    (hword : Y = portWordAt (𝐰 r) (Yn, true))
    (hold : ∀ l ∈ (𝐰 r).word Yn, l.1 ∈ (𝐂).oldNames) (f : ℕ → ∀ a, Fin ((𝐫𝐝) a)) :
    TSel.letters (frontOfNums (Y.map fun x => 𝐥𝐨 (dualLetter x)) f).reverse =
      plusNodeWord (𝐃𝐠 r) (𝐥𝐭 input) dualAt Yn := by
  rw [TSel.letters, List.map_reverse, plusNodeWord_word_run X S h hYn hold]
  change (frontOfNums (Y.map fun x => 𝐥𝐨 (dualLetter x)) f).letters.reverse = _
  rw [frontOfNums_letters, hword]
  simp only [portWordAt, ↓reduceIte, WordNode.dualWord, List.map_map, List.map_reverse,
    List.reverse_reverse]
  apply List.map_congr_left
  intro a _
  cases a with
  | mk a b => cases b <;> rfl


end SymPlGH.Paper.Section14Record
