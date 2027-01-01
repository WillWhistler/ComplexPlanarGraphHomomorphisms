module

public import SymPlGH.Paper.Section14PlusWrapKeyNodes
public import SymPlGH.Paper.Section14PlusDiscSeamChildVisit
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14MovingNamesRun

/-!
# The strings, fronts and key nodes of the wraps are old names (Lemma 14.36)

In the family of discs of the root with seams, the string that wraps a disc consists of line letters: every letter of
the string of a wrap, of the front of the disc of the wrap, and of the node of the key of its occurrence in the program
of the expansion is an old name. The fronts are those of the listed discs (`childRunFrontOld'`), of which the string is
the first part. The node of a key is a node of the flattened program, the leaf of a letter spelling a wire, the empty
node or the node `0` (`Record.wrapEs'_keyNodes`), and the words of these nodes consist of old letters: the letters of
the flattened program spell the wire types, which are words of old letters.

* `plusTws_word_old_of_key`: the word of the node of the key of an entry;
* `plusWrapEntry_front_old`, `plusWrapEntry_string_old`, `plusWrapEntry_letter_old`: the front and the string of a
  wrap, in the forms of the premises of the matching of the wraps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

/-! ## The front of a disc does not depend on the program of the kinds -/

section Front

variable {P : PlusData} (Cat : PlusCatalogue P) (ws ws' : WordProgram)

mutual
theorem Disc.front_plusKinds : ∀ d : Disc Letter (Section14Composite.Piece P),
    d.front (plusKinds Cat ws) = d.front (plusKinds Cat ws')
  | .local _ _ b => by simp only [Disc.front]; exact Body.front_plusKinds b
  | .wrap _ X _ d => by
      simp only [Disc.front, dualStr_eq]
      rw [Disc.front_plusKinds d]
  | .bend X => by simp only [Disc.front, dualStr_eq]
  | .pairing _ L _ R _ => by simp only [Disc.front]
  | .bendFront _ d X => by
      simp only [Disc.front, dualStr_eq]
      rw [Disc.front_plusKinds d]

theorem Body.front_plusKinds : ∀ b : Body Letter (Section14Composite.Piece P),
    b.front (plusKinds Cat ws) = b.front (plusKinds Cat ws')
  | .nil => by simp only [Body.front]
  | .disc d rest => by
      simp only [Body.front]
      rw [Disc.front_plusKinds d, Body.front_plusKinds rest]
  | .leg w rest => by
      simp only [Body.front]
      rw [Body.front_plusKinds rest]
end

end Front

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false
local notation "𝐂" => concreteCat X

/-! ## The words of the nodes of keys are words of old letters -/

section Words

variable (ws : WordProgram)

/-- **The words of the flattened program consist of old letters.** -/
theorem concrete_flat_word_old : ∀ i, ∀ a ∈ ((𝐂).flat ws).word i, a.1 ∈ (𝐂).oldNames := by
  refine words_mem_of_letters (S := fun a : Letter => a.1 ∈ (𝐂).oldNames) (fun a h => h) _ ?_
  intro c o h
  rw [plusCatalogue_flat_eq] at h
  obtain ⟨c', o', -, hx⟩ := flatD_letters (routeBlocks X).wl ws c o h
  exact flatLetter_old X (routeBlocks X) _ _ hx

/-- The program of the expansion begins with the flattened program and the empty node. -/
theorem concrete_plusProgram_eq : ∃ rest, (𝐂).plusProgram ws = (𝐂).flat ws ++ (WordNode.empty :: rest) := by
  refine ⟨(𝐂).letters.map (fun a => WordNode.letter a.1 a.2) ++ (List.range ((𝐂).n1 ws)).map WordNode.dual ++
    (List.range ((𝐂).n1 ws)).flatMap ((𝐂).catNodes ws) ++ (List.range ((𝐂).n1 ws)).flatMap ((𝐂).transNodes ws), ?_⟩
  unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem concrete_plusProgram_word_lt {n : ℕ} (hn : n < (𝐂).n0 ws) :
    ((𝐂).plusProgram ws).word n = ((𝐂).flat ws).word n := by
  obtain ⟨rest, he⟩ := concrete_plusProgram_eq X ws
  rw [he]
  exact word_prefix _ _ n hn

theorem concrete_plusProgram_word_empty : ((𝐂).plusProgram ws).word ((𝐂).emptyAddr ws) = [] := by
  obtain ⟨rest, he⟩ := concrete_plusProgram_eq X ws
  rw [word_eq_readBefore, he]
  have : ((𝐂).flat ws ++ WordNode.empty :: rest).getD ((𝐂).emptyAddr ws) WordNode.empty = WordNode.empty := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [PlusCatalogue.emptyAddr, PlusCatalogue.n0])]
    simp [PlusCatalogue.emptyAddr, PlusCatalogue.n0]
  rw [this]
  rfl

theorem concrete_plusProgram_word_leaf {l : Letter} (hl : l ∈ (𝐂).letters) :
    ((𝐂).plusProgram ws).word ((𝐂).leafAddr ws l) = [l] := by
  rw [word_eq_readBefore]
  have hidx : (𝐂).letters.idxOf l < (𝐂).letters.length := List.idxOf_lt_length_iff.mpr hl
  have : ((𝐂).plusProgram ws).getD ((𝐂).leafAddr ws l) WordNode.empty = WordNode.letter l.1 l.2 := by
    unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right
      (by simp only [PlusCatalogue.leafAddr, PlusCatalogue.n0]; omega)]
    have e : (𝐂).leafAddr ws l - ((𝐂).flat ws).length = (𝐂).letters.idxOf l + 1 := by
      simp only [PlusCatalogue.leafAddr, PlusCatalogue.n0]; omega
    rw [e, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using hidx), List.getElem?_map,
      List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
    rfl
  rw [this]
  rfl

/-- **The node property of the keys**: the word of the node in the program of the expansion consists of old
letters. -/
def ConcreteNodeOld (n : ℕ) : Prop := ∀ a ∈ ((𝐂).plusProgram ws).word n, a.1 ∈ (𝐂).oldNames

theorem concreteNodeOld_lt {n : ℕ} (hn : n < (𝐂).n0 ws) : ConcreteNodeOld X ws n := by
  intro a ha
  rw [concrete_plusProgram_word_lt X ws hn] at ha
  exact concrete_flat_word_old X ws n a ha

theorem concreteNodeOld_empty : ConcreteNodeOld X ws ((𝐂).emptyAddr ws) := by
  intro a ha
  rw [concrete_plusProgram_word_empty] at ha
  exact absurd ha List.not_mem_nil

theorem concreteNodeOld_zero : ConcreteNodeOld X ws 0 := by
  by_cases h : 0 < (𝐂).n0 ws
  · exact concreteNodeOld_lt X ws h
  · have e : (𝐂).emptyAddr ws = 0 := by
      show (𝐂).n0 ws = 0
      omega
    rw [← e]
    exact concreteNodeOld_empty X ws

theorem concreteNodeOld_flat (p : ℕ) : ConcreteNodeOld X ws ((𝐂).flatAddr ws p) := by
  by_cases hp : p < ws.length
  · exact concreteNodeOld_lt X ws ((𝐂).flatAddr_lt ws p hp)
  · have e : (𝐂).flatAddr ws p = 0 := by
      show flatAddrD (routeBlocks X).wl ws p = 0
      unfold flatAddrD
      exact getD_of_le _ _ (by rw [length_addrsFrom]; omega)
    rw [e]
    exact concreteNodeOld_zero X ws

theorem concreteNodeOld_item (it : Item) : ∀ q ∈ (𝐂).itemPorts ws it, ConcreteNodeOld X ws q.1 := by
  intro q hq
  cases it with
  | node i b =>
      simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hq
      subst hq
      exact concreteNodeOld_flat X ws i
  | wire a =>
      simp only [PlusCatalogue.itemPorts, List.mem_map] at hq
      obtain ⟨l, hl, rfl⟩ := hq
      intro b hb
      rw [concrete_plusProgram_word_leaf X ws ((𝐂).wl_listed a l hl), List.mem_singleton] at hb
      subst hb
      rw [plusCatalogue_wl_eq] at hl
      exact flatLetter_old X (routeBlocks X) _ _ hl

/-- **The words of the nodes of the four kinds of keys consist of old letters.** -/
theorem concreteNodeOld_closed (r : Record) : KeyNodeClosed (𝐂) r (ConcreteNodeOld X r.program) where
  flat := concreteNodeOld_flat X r.program
  item := concreteNodeOld_item X r.program
  empty := concreteNodeOld_empty X r.program
  zero := concreteNodeOld_zero X r.program

end Words

/-! ## The entries of the run -/

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐏" => plusDataAt X (routeTyping X) (concExtra X)
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

section Keys

variable (S : Section14Concrete X Cp) (cands : Bool → List Letter)

set_option maxHeartbeats 1000000 in
/-- **The node of the key of an entry has a word of old letters**: at every outcome of the run, if the row of a disc
and a position at the root with seams carries the key `(Y_n, o)`, every letter of the word of `Y_n` in the program of
the expansion is an old name. -/
theorem plusTws_word_old_of_key {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (k : 𝐃𝐱 × List Step × (𝐎)) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S cands x k).1.2.2.2.2 = some (Yn, o)) :
    ∀ a ∈ (Record.tws (𝐂) (𝐊) r).word Yn, a.1 ∈ (𝐂).oldNames := by
  have hk : discKeyAt (plusRunWrapKeys' X S cands x) k.2.1 = some (Yn, o) := hkey
  simp only [plusRunWrapKeys', h, discKeyAt, Option.map_eq_some_iff] at hk
  obtain ⟨y, hy, he⟩ := hk
  have hm := List.mem_of_find?_eq_some hy
  have hN := Record.wrapKeys'_keyNodes (𝐊) (Record.discLeg (𝐂) (𝐊) r) cands (concreteNodeOld_closed X r) root 0 y hm
  rw [he] at hN
  exact hN

/-- The same, for the word program of the expansion of the record read with its starts. -/
theorem plusRunWs_word_old_of_key {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (k : 𝐃𝐱 × List Step × (𝐎)) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S cands x k).1.2.2.2.2 = some (Yn, o)) :
    ∀ a ∈ (runWs X Cp r).word Yn, a.1 ∈ (𝐂).oldNames :=
  plusTws_word_old_of_key X S cands h k hkey

end Keys

section Fronts

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

local notation "𝐋" x => plusRunList' X H.concrete (plusSeamCands X) x

set_option maxHeartbeats 1000000 in
/-- **The front of every entry of the list at the root with seams consists of old names**, read at the kinds of any
record (the premise `hfold` of the matching of the wraps). -/
theorem plusWrapEntry_front_old {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋 x).length) (r₀ : Record) :
    ∀ a ∈ ((𝐋 x)[t]).1.front (plusKinds (𝐂) r₀.program), a.1 ∈ (𝐂).oldNames := by
  rw [Disc.front_plusKinds (𝐂) r₀.program r.program]
  exact childRunFrontOld' X H h ht

set_option maxHeartbeats 1000000 in
/-- **The string of a wrap of the list at the root with seams consists of old names** (the premise `hold` of the
matching of the wraps by a band). -/
theorem plusWrapEntry_string_old {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋 x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece 𝐏)} {d : 𝐃𝐱}
    (hk : ((𝐋 x)[t]).1 = .wrap p Y chi d) : ∀ a ∈ Y, a.1 ∈ (𝐂).oldNames := by
  intro a ha
  have hf := plusWrapEntry_front_old X H h ht r
  rw [hk] at hf
  exact hf a (by simp only [Disc.front]; exact List.mem_append_left _ ha)

/-- **The letter of a wrap by one letter of the list at the root with seams is an old name** (the premise `hold` of
the matching of the wraps by one letter). -/
theorem plusWrapEntry_letter_old {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋 x).length)
    {da : 𝐃𝐱} {y : Letter} (hk : ((𝐋 x)[t]).1 = .wrap [] [y] (.ident [y]) da) : y.1 ∈ (𝐂).oldNames :=
  plusWrapEntry_string_old X H h ht hk y (List.mem_singleton_self y)

/-- **The node of the key of a wrap of the list at the root with seams has a word of old names.** -/
theorem plusWrapEntry_node_old {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋 x).length)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t])).1.2.2.2.2 = some (Yn, o)) :
    ∀ a ∈ (Record.tws (𝐂) (𝐊) r).word Yn, a.1 ∈ (𝐂).oldNames :=
  plusTws_word_old_of_key X H.concrete (plusSeamCands X) h _ hkey

end Fronts

end SymPlGH.Paper.Section14Record
