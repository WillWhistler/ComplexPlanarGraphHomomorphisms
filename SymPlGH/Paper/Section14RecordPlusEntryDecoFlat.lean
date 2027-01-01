module

public import SymPlGH.Paper.Section14RecordPlusDatumFlat
public import SymPlGH.Even.Direct.RecordWordBridge

/-!
# The decorated program of the strings of a closed record (Section 14.10, Lemma 14.47)

The names of the letters of a string are given along the program (Lemma 14.47): every node `Y` carries a
function `ν_Y` from its letters to the numbers, a leaf the labels at the starts of the runs of its letters moved by
bijections, a concatenation `Y₁ Y₂` the functions of its children moved by bijections `b₁`, `b₂`, a dual that of its
child moved by one bijection.

`decoFlat wl lab ws` is the program of the strings of `ws` with its wire types spelled out (as `flat`), in which every
letter node of `ws` has a spelling of its own: the letter `k` of the spelling of the node `i` carries the label
`lab i k`, under a decoration of its own; every concatenation and every dual reads its children under a decoration of
its own. The decoration of the node at the address `a` is the decoration `a`. The node `i` of `ws` stands at the
address `flatAddrD wl ws i` (`addrsFrom`), and its word there, without labels and decorations, is the word of `ws`
with its wire types spelled out (`word_decoFlat`). Without labels and decorations the program does not depend on the
labels (`eraseDecorated_decoFlat`): it is the program `flatD wl ws` of the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable (wl : ℕ → Word)

/-! ## The nodes -/

/-- **The labelled spelling of a word** from the address `b`: the empty word, then for every further letter (from the
last one) the letter with its label, its decoration and its concatenation with the word spelled so far; the letter
followed by `j` letters carries the label `L j`. The last node, at `b + 3 |w|`, reads `w`. -/
def spellD (L : ℕ → ℕ × ℕ) (b : ℕ) : Word → DecoProgram
  | [] => [.empty]
  | x :: w => spellD L b w ++ [.letter (x, L w.length), .deco (b + 3 * w.length + 2) (b + 3 * w.length + 1),
      .cat (b + 3 * w.length + 2) (b + 3 * w.length)]

theorem length_spellD (L : ℕ → ℕ × ℕ) (b : ℕ) (w : Word) : (spellD L b w).length = 3 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [spellD, ih]; omega

/-- The number of nodes of the block of a node. -/
def blockLen : WordNode ℕ ℕ → ℕ
  | .empty => 1
  | .letter c o => 3 * (flatLetter wl (c, o)).length + 1
  | .cat _ _ => 3
  | .dual _ => 2

theorem blockLen_pos (n : WordNode ℕ ℕ) : 0 < blockLen wl n := by
  cases n <;> simp [blockLen]

/-- **The block of a node** of `ws` at the address `b`, the node `i`, the addresses `A` of the nodes: a letter its
labelled spelling, the letter `k` from the left labelled `lab i k`; a concatenation its two children under their
decorations and their concatenation; a dual its child under its decoration and its dual. Its last node reads the
node. -/
def blockD (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (b i : ℕ) : WordNode ℕ ℕ → DecoProgram
  | .empty => [.empty]
  | .letter c o => spellD (fun j => lab i ((flatLetter wl (c, o)).length - 1 - j)) b (flatLetter wl (c, o))
  | .cat l r => [.deco b (A.getD l 0), .deco (b + 1) (A.getD r 0), .cat b (b + 1)]
  | .dual j => [.deco b (A.getD j 0), .dual b]

theorem length_blockD (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (b i : ℕ) (n : WordNode ℕ ℕ) :
    (blockD wl lab A b i n).length = blockLen wl n := by
  cases n <;> simp [blockD, blockLen, length_spellD]

/-- **The addresses of the nodes** of a program whose blocks start at the address `b`: the last node of each block. -/
def addrsFrom : ℕ → WordProgram → List ℕ
  | _, [] => []
  | b, n :: rest => (b + blockLen wl n - 1) :: addrsFrom (b + blockLen wl n) rest

/-- The blocks of the nodes from the address `b`, the node `i`, at the addresses `A`. -/
def blocksFrom (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) : ℕ → ℕ → WordProgram → DecoProgram
  | _, _, [] => []
  | b, i, n :: rest => blockD wl lab A b i n ++ blocksFrom lab A (b + blockLen wl n) (i + 1) rest

/-- **The decorated program of the strings** of `ws`, with the labels `lab` at the letters of its spellings: the empty
word, then the block of every node. -/
def decoFlat (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) : DecoProgram :=
  .empty :: blocksFrom wl lab (addrsFrom wl 1 ws) 1 0 ws

/-- **The address of the node `i` of `ws`** in its decorated program. -/
def flatAddrD (ws : WordProgram) (i : ℕ) : ℕ := (addrsFrom wl 1 ws).getD i 0

/-! ## The words -/

/-- The words without their labels and decorations. -/
def plainWords (acc : List DecoWord) : List Word := acc.map fun w => w.map Prod.fst

theorem plainWords_getD (acc : List DecoWord) (j : ℕ) :
    (plainWords acc).getD j [] = (acc.getD j []).map Prod.fst := by
  unfold plainWords
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[j]? <;> rfl

theorem getD_app_left {α : Type} (A B : List α) (d : α) {i : ℕ} (h : i < A.length) :
    (A ++ B).getD i d = A.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (A B : List α) (d : α) (i : ℕ) :
    (A ++ B).getD (A.length + i) d = B.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

theorem getD_of_le {α : Type} (A : List α) (d : α) {i : ℕ} (h : A.length ≤ i) : A.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem wordsFrom_prefix' (acc : List DecoWord) (ps : DecoProgram) :
    ∃ M, DecoProgram.wordsFrom acc ps = acc ++ M ∧ M.length = ps.length :=
  let ⟨t, ht, hl⟩ := DecoProgram.wordsFrom_prefix acc ps
  ⟨t, ht, hl⟩

theorem fst_decorate (h : ℕ) (w : DecoWord) : (w.map (DecoLetter.decorate h)).map Prod.fst = w.map Prod.fst := by
  simp [List.map_map, Function.comp_def, DecoLetter.decorate]

/-- **The labelled spelling of a word reads the word at its last node.** -/
theorem wordsFrom_spellD (L : ℕ → ℕ × ℕ) (acc : List DecoWord) (w : Word) :
    ∃ M : List DecoWord, DecoProgram.wordsFrom acc (spellD L acc.length w) = acc ++ M ∧
      M.length = 3 * w.length + 1 ∧ (plainWords (acc ++ M)).getD (acc.length + 3 * w.length) [] = w := by
  induction w with
  | nil =>
      refine ⟨[[]], rfl, rfl, ?_⟩
      rw [plainWords_getD, show acc.length + 3 * ([] : Word).length = acc.length + 0 by simp, getD_app_right]
      rfl
  | cons x w ih =>
      obtain ⟨M, hM, hl, hw⟩ := ih
      set b := acc.length
      set A0 := acc ++ M
      have hA0 : A0.length = b + 3 * w.length + 1 := by simp [A0, hl, b]; omega
      have g0 : ∀ i, i < A0.length → (A0 ++ [[((x, L w.length).1, (x, L w.length).2, [])]]).getD i [] = A0.getD i [] :=
        fun i hi => getD_app_left _ _ _ hi
      refine ⟨M ++ [[(x, L w.length, [])], [(x, L w.length, [])].map (DecoLetter.decorate (b + 3 * w.length + 2)),
        [(x, L w.length, [])].map (DecoLetter.decorate (b + 3 * w.length + 2)) ++ A0.getD (b + 3 * w.length) []],
        ?_, ?_, ?_⟩
      · rw [spellD, DecoProgram.wordsFrom_append, hM]
        simp only [DecoProgram.wordsFrom, DecoNode.read]
        have e1 : (A0 ++ [[(x, L w.length, [])]]).getD (b + 3 * w.length + 1) [] = [(x, L w.length, [])] := by
          rw [show b + 3 * w.length + 1 = A0.length + 0 by omega, getD_app_right]
          rfl
        have e2 : (A0 ++ [[(x, L w.length, [])]] ++
            [[(x, L w.length, [])].map (DecoLetter.decorate (b + 3 * w.length + 2))]).getD
              (b + 3 * w.length + 2) [] =
            [(x, L w.length, [])].map (DecoLetter.decorate (b + 3 * w.length + 2)) := by
          rw [show b + 3 * w.length + 2 = (A0 ++ [[(x, L w.length, [])]]).length + 0 by simp; omega, getD_app_right]
          rfl
        have e3 : (A0 ++ [[(x, L w.length, [])]] ++
            [[(x, L w.length, [])].map (DecoLetter.decorate (b + 3 * w.length + 2))]).getD (b + 3 * w.length) [] =
            A0.getD (b + 3 * w.length) [] := by
          rw [List.append_assoc, getD_app_left _ _ _ (by omega)]
        rw [e1, e2, e3]
        simp [A0, List.append_assoc]
      · simp [hl]; omega
      · rw [plainWords_getD, show b + 3 * (x :: w).length = A0.length + 2 by simp; omega, ← List.append_assoc,
          getD_app_right A0]
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_append]
        rw [← plainWords_getD, hw]
        simp [DecoLetter.decorate]

/-- The words of the nodes before the node `i` that the node `i` reads, spelled. -/
def Good (A : List ℕ) (acc : List DecoWord) (W : List Word) : Prop :=
  ∀ j, (plainWords acc).getD (A.getD j 0) [] = flatWord wl (W.getD j [])

theorem wordsFrom_snoc (acc : List DecoWord) (ps : DecoProgram) (n : DecoNode) :
    DecoProgram.wordsFrom acc (ps ++ [n]) =
      DecoProgram.wordsFrom acc ps ++ [n.read fun i => (DecoProgram.wordsFrom acc ps).getD i []] := by
  rw [DecoProgram.wordsFrom_append]
  rfl

theorem getD_app_of {α : Type} (A B : List α) (d : α) (k a : ℕ) (hB : B.length ≤ k)
    (ha : a < A.length ∨ A.length + k ≤ a) (hd : A.length ≤ a → A.getD a d = d) :
    (A ++ B).getD a d = A.getD a d := by
  rcases ha with h | h
  · exact getD_app_left _ _ _ h
  · rw [getD_of_le _ _ (by simp; omega), hd (by omega)]

theorem plain_dual (w : DecoWord) :
    (w.reverse.map DecoLetter.dual).map Prod.fst = WordNode.dualWord (w.map Prod.fst) := by
  simp [WordNode.dualWord, List.map_map, Function.comp_def, DecoLetter.dual, List.map_reverse]

/-- **The block of a node reads the node with its wire types spelled out** at its last node, when the addresses of
the nodes are before the block or after its last node but one. -/
theorem wordsFrom_blockD (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (i : ℕ) (acc : List DecoWord) (W : List Word)
    (hG : Good wl A acc W) (n : WordNode ℕ ℕ)
    (hA : ∀ j, A.getD j 0 < acc.length ∨ acc.length + (blockLen wl n - 1) ≤ A.getD j 0) :
    ∃ M : List DecoWord, DecoProgram.wordsFrom acc (blockD wl lab A acc.length i n) = acc ++ M ∧
      M.length = blockLen wl n ∧
      (plainWords (acc ++ M)).getD (acc.length + blockLen wl n - 1) [] =
        flatWord wl (n.read fun j => W.getD j []) := by
  have hd : ∀ a, acc.length ≤ a → acc.getD a [] = [] := fun a h => getD_of_le _ _ h
  cases n with
  | empty =>
      refine ⟨[[]], rfl, rfl, ?_⟩
      rw [show acc.length + blockLen wl .empty - 1 = acc.length + 0 by simp [blockLen], plainWords_getD,
        getD_app_right]
      rfl
  | letter c o =>
      obtain ⟨M, hM, hl, hw⟩ := wordsFrom_spellD (fun j => lab i ((flatLetter wl (c, o)).length - 1 - j)) acc
        (flatLetter wl (c, o))
      refine ⟨M, hM, hl, ?_⟩
      rw [show acc.length + blockLen wl (.letter c o) - 1 = acc.length + 3 * (flatLetter wl (c, o)).length by
        simp [blockLen], hw]
      simp [WordNode.read, flatWord]
  | cat l r =>
      set b := acc.length
      have e : blockD wl lab A b i (.cat l r) =
          ([.deco b (A.getD l 0)] ++ [.deco (b + 1) (A.getD r 0)]) ++ [.cat b (b + 1)] := rfl
      set x1 := (acc.getD (A.getD l 0) []).map (DecoLetter.decorate b)
      have h1 : DecoProgram.wordsFrom acc [.deco b (A.getD l 0)] = acc ++ [x1] := rfl
      have hr : (acc ++ [x1]).getD (A.getD r 0) [] = acc.getD (A.getD r 0) [] :=
        getD_app_of _ _ _ 2 _ (by simp) (by
          rcases hA r with h | h
          · exact Or.inl h
          · right; simp only [blockLen] at h; omega) (hd _)
      set x2 := (acc.getD (A.getD r 0) []).map (DecoLetter.decorate (b + 1))
      have h2 : DecoProgram.wordsFrom acc ([.deco b (A.getD l 0)] ++ [.deco (b + 1) (A.getD r 0)]) =
          acc ++ [x1] ++ [x2] := by
        rw [wordsFrom_snoc, h1]
        simp only [DecoNode.read, hr, x2]
      have g1 : (acc ++ [x1] ++ [x2]).getD b [] = x1 := by
        rw [List.append_assoc, show b = acc.length + 0 from rfl, getD_app_right]; rfl
      have g2 : (acc ++ [x1] ++ [x2]).getD (b + 1) [] = x2 := by
        rw [show b + 1 = (acc ++ [x1]).length + 0 by simp [b], getD_app_right]; rfl
      refine ⟨[x1, x2, x1 ++ x2], ?_, rfl, ?_⟩
      · rw [e, wordsFrom_snoc, h2]
        simp only [DecoNode.read]
        rw [g1, g2]
        simp
      · rw [show b + blockLen wl (.cat l r) - 1 = b + 2 by simp [blockLen], plainWords_getD,
          show b + 2 = acc.length + 2 from rfl, getD_app_right]
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_append, x1, x2, fst_decorate, WordNode.read,
          flatWord_append]
        rw [← plainWords_getD, ← plainWords_getD, hG l, hG r]
  | dual j =>
      set b := acc.length
      have e : blockD wl lab A b i (.dual j) = [.deco b (A.getD j 0)] ++ [.dual b] := rfl
      set x1 := (acc.getD (A.getD j 0) []).map (DecoLetter.decorate b)
      have h1 : DecoProgram.wordsFrom acc [.deco b (A.getD j 0)] = acc ++ [x1] := rfl
      have g1 : (acc ++ [x1]).getD b [] = x1 := by
        rw [show b = acc.length + 0 from rfl, getD_app_right]; rfl
      refine ⟨[x1, x1.reverse.map DecoLetter.dual], ?_, rfl, ?_⟩
      · rw [e, wordsFrom_snoc, h1]
        simp only [DecoNode.read]
        rw [g1]
        simp
      · rw [show b + blockLen wl (.dual j) - 1 = b + 1 by simp [blockLen], plainWords_getD,
          show b + 1 = acc.length + 1 from rfl, getD_app_right]
        simp only [List.getD_cons_succ, List.getD_cons_zero, plain_dual, x1, fst_decorate, WordNode.read,
          flatWord_dualWord]
        rw [← plainWords_getD, hG j]

/-! ## The program -/

/-- The number of nodes of the blocks of a list of nodes. -/
def blocksLen : WordProgram → ℕ
  | [] => 0
  | n :: rest => blockLen wl n + blocksLen rest

theorem length_blocksFrom (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (rest : WordProgram) (b i : ℕ), (blocksFrom wl lab A b i rest).length = blocksLen wl rest
  | [], _, _ => rfl
  | n :: rest, b, i => by
      simp only [blocksFrom, List.length_append, length_blockD, blocksLen, length_blocksFrom lab A rest]

theorem addrsFrom_bounds : ∀ (rest : WordProgram) (b : ℕ), ∀ a ∈ addrsFrom wl b rest,
    b ≤ a ∧ a < b + blocksLen wl rest
  | [], _, a, h => absurd h List.not_mem_nil
  | n :: rest, b, a, h => by
      have hp := blockLen_pos wl n
      rcases List.mem_cons.mp h with h | h
      · subst h; simp only [blocksLen]; omega
      · obtain ⟨h1, h2⟩ := addrsFrom_bounds rest (b + blockLen wl n) a h
        simp only [blocksLen]; omega

theorem length_addrsFrom : ∀ (rest : WordProgram) (b : ℕ), (addrsFrom wl b rest).length = rest.length
  | [], _ => rfl
  | _ :: rest, b => by simp [addrsFrom, length_addrsFrom rest]

/-- **The blocks of the nodes read the nodes with their wire types spelled out**, at the addresses of the nodes. -/
theorem wordsFrom_blocksFrom (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (rest : WordProgram) (acc : List DecoWord) (W : List Word) (Apre : List ℕ),
      A = Apre ++ addrsFrom wl acc.length rest → W.length = Apre.length → (∀ a ∈ Apre, a < acc.length) →
      0 < acc.length → acc.getD 0 [] = [] → Good wl A acc W →
      ∃ M, DecoProgram.wordsFrom acc (blocksFrom wl lab A acc.length Apre.length rest) = acc ++ M ∧
        Good wl A (acc ++ M) (WordProgram.readsFrom W rest)
  | [], acc, W, Apre, _, _, _, _, _, hG =>
      ⟨[], by simp [blocksFrom, DecoProgram.wordsFrom], by rw [List.append_nil]; exact hG⟩
  | n :: rest, acc, W, Apre, hA, hW, hpre, hpos, h0, hG => by
      set b := acc.length
      have hp := blockLen_pos wl n
      have hAi : A.getD Apre.length 0 = b + blockLen wl n - 1 := by
        rw [hA, show Apre.length = Apre.length + 0 from rfl, getD_app_right]; rfl
      have hAlt : ∀ j, j < Apre.length → A.getD j 0 < b := fun j hj => by
        rw [hA, getD_app_left _ _ _ hj]
        exact hpre _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      have hAgt : ∀ j, Apre.length < j → A.getD j 0 = 0 ∨ b + blockLen wl n ≤ A.getD j 0 := by
        intro j hj
        obtain ⟨t, rfl⟩ : ∃ t, j = Apre.length + 1 + t := ⟨j - Apre.length - 1, by omega⟩
        rw [hA, show Apre.length + 1 + t = Apre.length + (t + 1) by omega, getD_app_right]
        simp only [addrsFrom, List.getD_cons_succ]
        by_cases ht : t < (addrsFrom wl (b + blockLen wl n) rest).length
        · right
          rw [List.getD_eq_getElem _ _ ht]
          exact (addrsFrom_bounds wl rest _ _ (List.getElem_mem ht)).1
        · left; exact getD_of_le _ _ (by omega)
      have hblk : ∀ j, A.getD j 0 < b ∨ b + (blockLen wl n - 1) ≤ A.getD j 0 := by
        intro j
        rcases Nat.lt_trichotomy j Apre.length with h | h | h
        · exact Or.inl (hAlt j h)
        · subst h; right; rw [hAi]; omega
        · rcases hAgt j h with h' | h'
          · left; rw [h']; exact hpos
          · right; omega
      obtain ⟨M, hM, hl, hw⟩ := wordsFrom_blockD wl lab A Apre.length acc W hG n hblk
      have hacc : (acc ++ M).length = b + blockLen wl n := by simp [hl, b]
      obtain ⟨M', hM', hG'⟩ := wordsFrom_blocksFrom lab A rest (acc ++ M) (W ++ [n.read fun j => W.getD j []])
        (Apre ++ [b + blockLen wl n - 1])
        (by rw [hacc, hA]; simp [addrsFrom])
        (by simp [hW])
        (by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · have := hpre a ha; omega
          · rw [List.mem_singleton.mp ha]; omega)
        (by omega)
        (by rw [getD_app_left _ _ _ hpos]; exact h0)
        (by
          intro j
          have hd0 : (plainWords (acc ++ M)).getD 0 [] = [] := by
            rw [plainWords_getD, getD_app_left _ _ _ hpos, h0]; rfl
          rcases Nat.lt_trichotomy j Apre.length with h | h | h
          · rw [plainWords_getD, getD_app_left _ _ _ (hAlt j h), ← plainWords_getD, hG j,
              getD_app_left _ _ _ (by omega)]
          · subst h
            rw [hAi, hw, show Apre.length = W.length + 0 by omega, getD_app_right]
            rfl
          · rw [getD_of_le (W ++ _) _ (by simp; omega)]
            rcases hAgt j h with h' | h'
            · rw [h', hd0]; rfl
            · rw [getD_of_le _ _ (by simp only [plainWords, List.length_map]; omega)]; rfl)
      refine ⟨M ++ M', ?_, ?_⟩
      · simp only [blocksFrom, DecoProgram.wordsFrom_append]
        rw [hM, show b + blockLen wl n = (acc ++ M).length from hacc.symm,
          show Apre.length + 1 = (Apre ++ [b + blockLen wl n - 1]).length by simp, hM', List.append_assoc]
      · rw [← List.append_assoc]
        exact hG'

/-- **The decorated program of the strings reads at the address of every node of `ws` the word of the node with its
wire types spelled out**, without its labels and decorations. -/
theorem word_decoFlat (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) (i : ℕ) :
    ((decoFlat wl lab ws).word (flatAddrD wl ws i)).map Prod.fst = flatWord wl (ws.word i) := by
  have hG : Good wl (addrsFrom wl 1 ws) [[]] [] := by
    intro j
    rw [plainWords_getD]
    rcases Nat.eq_zero_or_pos ((addrsFrom wl 1 ws).getD j 0) with h | h
    · rw [h]; rfl
    · rw [getD_of_le [[]] [] (show ([[]] : List DecoWord).length ≤ _ from h)]; rfl
  obtain ⟨M, hM, hG'⟩ := wordsFrom_blocksFrom wl lab (addrsFrom wl 1 ws) ws [[]] [] [] rfl rfl
    (fun _ h => absurd h List.not_mem_nil) (by simp) rfl hG
  have hw : DecoProgram.wordsFrom [] (decoFlat wl lab ws) = [[]] ++ M := hM
  unfold DecoProgram.word flatAddrD
  rw [hw, ← plainWords_getD, hG' i]
  rfl

theorem length_decoFlat (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) :
    (decoFlat wl lab ws).length = 1 + blocksLen wl ws := by
  simp [decoFlat, length_blocksFrom]; omega

theorem flatAddrD_lt (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    flatAddrD wl ws i < (decoFlat wl lab ws).length := by
  have hl : i < (addrsFrom wl 1 ws).length := by rw [length_addrsFrom]; exact hi
  unfold flatAddrD
  rw [List.getD_eq_getElem _ _ hl, length_decoFlat]
  have := (addrsFrom_bounds wl ws 1 _ (List.getElem_mem hl)).2
  omega

/-! ## Without the labels -/

/-- A node with the label of its letter forgotten. -/
def unlabel : DecoNode → DecoNode
  | .letter p => .letter (p.1, (0, 0))
  | n => n

theorem eraseAt_unlabel (k : ℕ) (n : DecoNode) : (unlabel n).eraseAt k = n.eraseAt k := by
  cases n <;> rfl

theorem unlabel_spellD (L L' : ℕ → ℕ × ℕ) (b : ℕ) : ∀ w : Word,
    (spellD L b w).map unlabel = (spellD L' b w).map unlabel
  | [] => rfl
  | x :: w => by simp only [spellD, List.map_append, unlabel_spellD L L' b w]; rfl

theorem unlabel_blocksFrom (lab lab' : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) : ∀ (rest : WordProgram) (b i : ℕ),
    (blocksFrom wl lab A b i rest).map unlabel = (blocksFrom wl lab' A b i rest).map unlabel
  | [], _, _ => rfl
  | n :: rest, b, i => by
      simp only [blocksFrom, List.map_append, unlabel_blocksFrom lab lab' A rest]
      congr 1
      cases n with
      | letter c o => exact unlabel_spellD _ _ _ _
      | _ => rfl

theorem eraseDecorated_unlabel (ps : DecoProgram) : eraseDecorated (ps.map unlabel) = eraseDecorated ps := by
  unfold eraseDecorated
  rw [List.mapIdx_eq_iff]
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases ps[i]? <;> simp [eraseAt_unlabel]

/-- **The program of the words of the strings**: the decorated program without its labels and decorations. -/
def flatD (ws : WordProgram) : WordProgram := eraseDecorated (decoFlat wl (fun _ _ => (0, 0)) ws)

/-- **Without labels and decorations the decorated program is the program of the words**, whatever the labels. -/
theorem eraseDecorated_decoFlat (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) :
    eraseDecorated (decoFlat wl lab ws) = flatD wl ws := by
  unfold flatD
  rw [← eraseDecorated_unlabel (decoFlat wl lab ws), ← eraseDecorated_unlabel (decoFlat wl _ ws)]
  congr 1
  simp only [decoFlat, List.map_cons, unlabel_blocksFrom wl lab (fun _ _ => (0, 0))]

/-- **The words of the program of the words of the strings**: at the address of the node `i` of `ws`, its word with
its wire types spelled out. -/
theorem word_flatD (ws : WordProgram) (i : ℕ) :
    (flatD wl ws).word (flatAddrD wl ws i) = (ws.word i).flatMap (flatLetter wl) := by
  unfold flatD
  rw [← word_eraseDecorated, word_decoFlat]
  rfl

theorem flatAddrD_lt_flatD (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    flatAddrD wl ws i < (flatD wl ws).length := by
  unfold flatD eraseDecorated
  rw [List.length_mapIdx]
  exact flatAddrD_lt wl _ ws hi

end SymPlGH.Paper.Section14Record
