module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed
public import SymPlGH.Even.Direct.DecoProgramDepth
public import SymPlGH.Even.Direct.RecordWordBridge

/-!
# Selected words over a decorated word program

Lemma 14.37 (a letter's position is the slot image of its start variable under the product of the
decorations along its path from the root of the piece; a cut runs down one path of the current program and
writes both pieces at every node of the path, each decoration being split between the two pieces by one new
decoration node on each, so that no piece rises above the node it cuts; a decoration node sends the
accumulated member `a` of `G` to `a h(z)`).

At an assignment the decorated word program `P` is read through a `DecoReading`: the datum letter of every
letter, the slot of the start variable of every entrance label and the value of every decoration. A node `i`
under an accumulated member `g`, read forward or as its genuine dual, stands for the selected word whose
letters are those of the node, each at the slot image of its start under `g` times the product of the
decorations on its path (`DecoSel.ref`). Selected words are kept as terms over such references, explicit
words and concatenations (`DecoSel`); they are never expanded. A prefix or a suffix of a reference descends
one path of `P` (`refTake`, `refDrop`): a concatenation is cut in one child, a dual is read in the other
orientation, a decoration is composed into the accumulated member; a whole node is returned as its
reference. The terms produced have size at most `2 · depth + 1` (`size_refTake`, `size_refDrop`).

* `DecoReading`, `DecoReading.selOf`: the reading at an assignment and the selected letter of a decorated
  letter;
* `DecoSel`, `DecoSel.map`: the terms, generic in the type of accumulated members (addresses of group words
  before the reading, slot permutations after it);
* `DecoSel.den`, `DecoSel.len`, `DecoSel.move`, `DecoSel.take`, `DecoSel.drop` and `decoAlg`: the
  representation of selected words (`SelAlg`) over `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The reading of a decorated word program at an assignment** (for Lemma 12.4): the datum letter of every
letter, the slot of the start variable of every entrance label on a datum letter, and the value of every
decoration (a group word evaluated once). -/
structure DecoReading (R : RecordDatum L) where
  lo : Letter → Fin R.letters
  start : ℕ × ℕ → (a : Fin R.letters) → Fin (R.readerCount a)
  decoVal : ℕ → R.Perms

namespace DecoReading

variable (D : DecoReading R)

/-- **The selected letter of a decorated letter** under an accumulated member `g`: its datum letter at the slot
image of its start under `g` times the product of its decorations, outermost first. -/
def selOf (g : R.Perms) (t : DecoLetter) : Σ a : Fin R.letters, Fin (R.readerCount a) :=
  ⟨D.lo t.1, R.readerAct (g * (t.2.2.map D.decoVal).prod) (D.lo t.1) (D.start t.2.1 (D.lo t.1))⟩

/-- Selecting a decorated letter at `g` is selecting the letter at `g` shifted by the decoration. -/
theorem selOf_decorate (g : R.Perms) (h : ℕ) (t : DecoLetter) :
    D.selOf g (DecoLetter.decorate h t) = D.selOf (g * D.decoVal h) t := by
  unfold selOf DecoLetter.decorate
  dsimp only
  rw [List.map_cons, List.prod_cons, mul_assoc]

/-- Selecting the dual of a letter decorated by `h` at `g` is selecting the dual of the letter at
    `g` times the decoration value of `h`. -/
theorem selOf_dual_decorate (g : R.Perms) (h : ℕ) (t : DecoLetter) :
    D.selOf g (DecoLetter.dual (DecoLetter.decorate h t)) = D.selOf (g * D.decoVal h) (DecoLetter.dual t) := by
  unfold selOf DecoLetter.decorate DecoLetter.dual
  dsimp only
  rw [List.map_cons, List.prod_cons, mul_assoc]

/-- Moving the selected letters by `h` multiplies the accumulated member by `h` on the left. -/
theorem move_map_selOf (h g : R.Perms) : ∀ w : DecoWord,
    SelWord.move h (w.map (D.selOf g)) = w.map (D.selOf (h * g))
  | [] => rfl
  | t :: w => by
      change _ :: SelWord.move h (w.map (D.selOf g)) = _ :: w.map (D.selOf (h * g))
      rw [move_map_selOf h g w]
      congr 1
      simp only [selOf, mul_assoc, RecordDatum.readerAct_mul]
      try rfl

end DecoReading

/-- **A selected word over a decorated word program**: an explicit word, the node `i` under the accumulated
member `g` (forward, or as its genuine dual), a concatenation, or the slots of the duplications of COPY along the
node `i` (`dupRef s i g fwd`: the selected letter `s`, then a letter of the node, for every letter of the node read from
the right; Theorem 14.1). -/
inductive DecoSel (R : RecordDatum L) (G : Type) where
  | lit (s : SelWord R)
  | ref (i : ℕ) (g : G) (fwd : Bool)
  | cat (x y : DecoSel R G)
  | dupRef (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (i : ℕ) (g : G) (fwd : Bool)

namespace DecoSel

variable {G G' : Type}

/-- Read the accumulated members through a map (the evaluation of the group words at an assignment). -/
def map (f : G → G') : DecoSel R G → DecoSel R G'
  | lit s => lit s
  | ref i g b => ref i (f g) b
  | cat x y => cat (map f x) (map f y)
  | dupRef s i g b => dupRef s i (f g) b

/-- The size of a term. -/
def size : DecoSel R G → ℕ
  | lit _ => 1
  | ref _ _ _ => 1
  | cat x y => size x + size y + 1
  | dupRef _ _ _ _ => 1

/-- Relabelling a selection keeps its size. -/
@[simp] theorem size_map (f : G → G') : ∀ σ : DecoSel R G, (map f σ).size = σ.size
  | lit _ => rfl
  | ref _ _ _ => rfl
  | cat x y => by simp [map, size, size_map f x, size_map f y]
  | dupRef _ _ _ _ => rfl

end DecoSel

variable (P : DecoProgram) (D : DecoReading R)

/-- The decorated word of a node read forward, or as its genuine dual (reversed, with dual letters). -/
def decoWordAt (i : ℕ) (b : Bool) : DecoWord :=
  if b then P.word i else (P.word i).reverse.map DecoLetter.dual

/-- The decorated word of node `i` has length `P.len i`. -/
@[simp] theorem length_decoWordAt (i : ℕ) (b : Bool) : (decoWordAt P i b).length = P.len i := by
  cases b <;> simp [decoWordAt, DecoProgram.len]

namespace DecoSel

/-- **The slots of the duplications of COPY along a word**: the selected letter `s`, then a letter of the word, for
every letter of the word read from the right. -/
def dupPairs (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (w : SelWord R) : SelWord R :=
  w.reverse.flatMap fun t => [s, t]

/-- Duplicating a concatenation `x ++ y` gives the duplication of `y` followed by the duplication
    of `x`. -/
theorem dupPairs_append (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (x y : SelWord R) :
    dupPairs s (x ++ y) = dupPairs s y ++ dupPairs s x := by
  simp [dupPairs, List.reverse_append, List.flatMap_append]

/-- Duplicating `[t]` by `s` gives `[s, t]`. -/
theorem dupPairs_singleton (s t : Σ a : Fin R.letters, Fin (R.readerCount a)) : dupPairs s [t] = [s, t] := rfl

/-- Duplication doubles the length. -/
theorem length_dupPairs (s : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    ∀ w : SelWord R, (dupPairs s w).length = 2 * w.length
  | [] => rfl
  | t :: w => by
      rw [show t :: w = [t] ++ w from rfl, dupPairs_append, List.length_append, length_dupPairs s w,
        dupPairs_singleton]
      simp
      ring

/-- A selected letter moved by a slot permutation. -/
def moveSlot (h : R.Perms) (s : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    Σ a : Fin R.letters, Fin (R.readerCount a) :=
  ⟨s.1, R.readerAct h s.1 s.2⟩

/-- Moving commutes with duplication. -/
theorem move_dupPairs (h : R.Perms) (s : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    ∀ w : SelWord R, SelWord.move h (dupPairs s w) = dupPairs (moveSlot h s) (SelWord.move h w)
  | [] => rfl
  | t :: w => by
      rw [show t :: w = [t] ++ w from rfl, dupPairs_append, SelWord.move_append, move_dupPairs h s w,
        SelWord.move_append, dupPairs_append]
      rfl

/-- **The selected word of a term.** -/
def den : DecoSel R R.Perms → SelWord R
  | lit s => s
  | ref i g b => (decoWordAt P i b).map (D.selOf g)
  | cat x y => den x ++ den y
  | dupRef s i g b => dupPairs s ((decoWordAt P i b).map (D.selOf g))

/-- **The length of a term**, from the lengths of the nodes. -/
def len : DecoSel R R.Perms → ℕ
  | lit s => s.length
  | ref i _ _ => P.len i
  | cat x y => len x + len y
  | dupRef _ i _ _ => 2 * P.len i

/-- The length of a selection is the length of its selected word. -/
theorem len_eq : ∀ σ : DecoSel R R.Perms, len P σ = (den P D σ).length
  | lit _ => rfl
  | ref i g b => by simp [len, den]
  | cat x y => by simp [len, den, len_eq x, len_eq y]
  | dupRef s i g b => by simp [len, den, length_dupPairs]

/-- **A term moved by a slot permutation**: the accumulated members multiplied by it on the left. -/
def move (h : R.Perms) : DecoSel R R.Perms → DecoSel R R.Perms
  | lit s => lit (SelWord.move h s)
  | ref i g b => ref i (h * g) b
  | cat x y => cat (move h x) (move h y)
  | dupRef s i g b => dupRef (moveSlot h s) i (h * g) b

/-- The selected word of a moved selection is the moved selected word. -/
theorem den_move (h : R.Perms) : ∀ σ : DecoSel R R.Perms, den P D (move h σ) = SelWord.move h (den P D σ)
  | lit _ => rfl
  | ref i g b => (D.move_map_selOf h g _).symm
  | cat x y => by
      simp only [move, den, den_move h x, den_move h y]
      exact (SelWord.move_append h _ _).symm
  | dupRef s i g b => by
      simp only [move, den]
      rw [move_dupPairs, D.move_map_selOf]

end DecoSel

/-! ## The decorated words of the nodes -/

section Nodes

variable {P}

/-- Dualizing a decorated letter twice gives it back. -/
theorem decoLetter_dual_dual (t : DecoLetter) : DecoLetter.dual (DecoLetter.dual t) = t := by
  obtain ⟨⟨l, o⟩, rest⟩ := t
  simp [DecoLetter.dual]

/-- The decorated word of a node read from its node. -/
theorem decoWordAt_of_read {i : ℕ} {n : DecoNode} (hn : P.node i = n) (b : Bool) :
    decoWordAt P i b = if b then n.read (fun j => if j < i then P.word j else [])
      else (n.read (fun j => if j < i then P.word j else [])).reverse.map DecoLetter.dual := by
  unfold decoWordAt
  rw [DecoProgram.word_read P i n hn]

/-- The decorated word of a concatenation node with both children earlier is the concatenation of
    the children's words, in reversed order on the dual side. -/
theorem decoWordAt_cat {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : r < i) (b : Bool) :
    decoWordAt P i b = if b then decoWordAt P l true ++ decoWordAt P r true else decoWordAt P r false ++ decoWordAt P l false := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hl, hr, decoWordAt, List.reverse_append]

/-- The decorated word of a concatenation node with only the left child earlier is the word of the
    left child. -/
theorem decoWordAt_cat_left {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : ¬ r < i) (b : Bool) :
    decoWordAt P i b = decoWordAt P l b := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hl, hr, decoWordAt]

/-- The decorated word of a concatenation node with only the right child earlier is the word of the
    right child. -/
theorem decoWordAt_cat_right {i l r : ℕ} (hn : P.node i = .cat l r) (hl : ¬ l < i) (hr : r < i) (b : Bool) :
    decoWordAt P i b = decoWordAt P r b := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hl, hr, decoWordAt]

/-- The decorated word of a concatenation node with no earlier child is empty. -/
theorem decoWordAt_cat_none {i l r : ℕ} (hn : P.node i = .cat l r) (hl : ¬ l < i) (hr : ¬ r < i) (b : Bool) :
    decoWordAt P i b = [] := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hl, hr]

/-- The decorated word of a dual node is that of its child with reversed orientation. -/
theorem decoWordAt_dual {i j : ℕ} (hn : P.node i = .dual j) (hj : j < i) (b : Bool) :
    decoWordAt P i b = decoWordAt P j (!b) := by
  rw [decoWordAt_of_read hn]
  cases b
  · simp [DecoNode.read, hj, decoWordAt, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
      decoLetter_dual_dual]
  · simp [DecoNode.read, hj, decoWordAt]

/-- The decorated word of a dual node with no earlier child is empty. -/
theorem decoWordAt_dual_none {i j : ℕ} (hn : P.node i = .dual j) (hj : ¬ j < i) (b : Bool) : decoWordAt P i b = [] := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hj]

/-- The selected letters of a decoration node are those of its child with the decoration applied. -/
theorem map_decoWordAt_deco {i h j : ℕ} (hn : P.node i = .deco h j) (hj : j < i) (b : Bool) (g : R.Perms) :
    (decoWordAt P i b).map (D.selOf g) = (decoWordAt P j b).map (D.selOf (g * D.decoVal h)) := by
  rw [decoWordAt_of_read hn]
  cases b
  · simp [DecoNode.read, hj, decoWordAt, List.map_reverse, List.map_map, Function.comp_def,
      DecoReading.selOf_dual_decorate]
  · simp [DecoNode.read, hj, decoWordAt, List.map_map, Function.comp_def, DecoReading.selOf_decorate]

/-- The decorated word of a decoration node with no earlier child is empty. -/
theorem decoWordAt_deco_none {i h j : ℕ} (hn : P.node i = .deco h j) (hj : ¬ j < i) (b : Bool) : decoWordAt P i b = [] := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hj]

/-- The decorated word of the empty node is empty. -/
theorem decoWordAt_empty {i : ℕ} (hn : P.node i = .empty) (b : Bool) : decoWordAt P i b = [] := by
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read]

/-- A letter node has length `1`. -/
theorem len_letter {i : ℕ} {p : Letter × (ℕ × ℕ)} (hn : P.node i = .letter p) : P.len i = 1 := by
  rw [← length_decoWordAt P i true, decoWordAt_of_read hn]
  simp [DecoNode.read]

end Nodes

/-! ## Prefixes and suffixes along one path -/

namespace DecoSel

/-- **The first `n` letters of a node** under an accumulated member, along one path of the program. -/
def refTake (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ) : DecoSel R R.Perms :=
  if P.len i ≤ n then ref i g b else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if n ≤ P.len l then refTake l g true n else cat (ref l g true) (refTake r g true (n - P.len l))
          else
            if n ≤ P.len r then refTake r g false n else cat (ref r g false) (refTake l g false (n - P.len r))
        else refTake l g b n
      else if _hr : r < i then refTake r g b n else lit []
  | .dual j => if _hj : j < i then refTake j g (!b) n else lit []
  | .deco h j => if _hj : j < i then refTake j (g * D.decoVal h) b n else lit []
  | _ => lit []
termination_by i
decreasing_by all_goals assumption

/-- **All but the first `n` letters of a node** under an accumulated member, along one path of the program. -/
def refDrop (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ) : DecoSel R R.Perms :=
  if n = 0 then ref i g b else
  if P.len i ≤ n then lit [] else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if P.len l ≤ n then refDrop r g true (n - P.len l) else cat (refDrop l g true n) (ref r g true)
          else
            if P.len r ≤ n then refDrop l g false (n - P.len r) else cat (refDrop r g false n) (ref l g false)
        else refDrop l g b n
      else if _hr : r < i then refDrop r g b n else lit []
  | .dual j => if _hj : j < i then refDrop j g (!b) n else lit []
  | .deco h j => if _hj : j < i then refDrop j (g * D.decoVal h) b n else lit []
  | _ => lit []
termination_by i
decreasing_by all_goals assumption

/-- The selected word of a concatenation is the concatenation of the selected words. -/
@[simp] theorem den_cat (x y : DecoSel R R.Perms) : den P D (cat x y) = den P D x ++ den P D y := rfl

/-- The selected word of a reference is the decorated word of the node, selected at `g`. -/
theorem den_ref (i : ℕ) (g : R.Perms) (b : Bool) : den P D (ref i g b) = (decoWordAt P i b).map (D.selOf g) := rfl

/-- **A prefix along one path is the prefix of the selected word.** -/
theorem den_refTake : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
    den P D (refTake P D i g b n) = (den P D (ref i g b)).take n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  rw [refTake]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rw [List.take_of_length_le (by simp [den, hle])]
  simp only [hle, ↓reduceIte]
  generalize hn : P.node i = nd
  cases nd with
  | empty => simp [den, decoWordAt_empty hn]
  | letter p =>
      have h1 := len_letter hn
      have : n = 0 := by omega
      subst this
      simp [den]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have W := decoWordAt_cat hn hl hr b
          cases b with
          | true =>
              simp only [↓reduceIte] at W ⊢
              by_cases hnl : n ≤ P.len l
              · simp only [hnl, ↓reduceIte]
                rw [ih l hl, den_ref, den_ref, W, List.map_append,
                  List.take_append_of_le_length (by simpa using hnl)]
              · simp only [hnl, ↓reduceIte]
                rw [den_cat, ih r hr, den_ref, den_ref, den_ref, W, List.map_append, List.take_append,
                  List.take_of_length_le (l := List.map _ (decoWordAt P l true)) (by simp; omega)]
                simp
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at W ⊢
              by_cases hnr : n ≤ P.len r
              · simp only [hnr, ↓reduceIte]
                rw [ih r hr, den_ref, den_ref, W, List.map_append,
                  List.take_append_of_le_length (by simpa using hnr)]
              · simp only [hnr, ↓reduceIte]
                rw [den_cat, ih l hl, den_ref, den_ref, den_ref, W, List.map_append, List.take_append,
                  List.take_of_length_le (l := List.map _ (decoWordAt P r false)) (by simp; omega)]
                simp
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih l hl, den_ref, den_ref, decoWordAt_cat_left hn hl hr]
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih r hr, den_ref, den_ref, decoWordAt_cat_right hn hl hr]
        · simp only [hl, hr, ↓reduceDIte]
          simp [den, decoWordAt_cat_none hn hl hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_ref, den_ref, decoWordAt_dual hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, decoWordAt_dual_none hn hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_ref, den_ref, map_decoWordAt_deco D hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, decoWordAt_deco_none hn hj]

/-- **A suffix along one path is the suffix of the selected word.** -/
theorem den_refDrop : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
    den P D (refDrop P D i g b n) = (den P D (ref i g b)).drop n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  rw [refDrop]
  by_cases h0 : n = 0
  · subst h0; simp
  simp only [h0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rw [List.drop_of_length_le (by simp [den, hle])]
    rfl
  simp only [hle, ↓reduceIte]
  generalize hn : P.node i = nd
  cases nd with
  | empty => simp [den, decoWordAt_empty hn]
  | letter p =>
      have h1 := len_letter hn
      omega
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have W := decoWordAt_cat hn hl hr b
          cases b with
          | true =>
              simp only [↓reduceIte] at W ⊢
              by_cases hnl : P.len l ≤ n
              · simp only [hnl, ↓reduceIte]
                rw [ih r hr, den_ref, den_ref, W, List.map_append, List.drop_append,
                  List.drop_of_length_le (l := List.map _ (decoWordAt P l true)) (by simpa using hnl)]
                simp
              · simp only [hnl, ↓reduceIte]
                rw [den_cat, ih l hl, den_ref, den_ref, den_ref, W, List.map_append, List.drop_append,
                  Nat.sub_eq_zero_of_le (by simp; omega), List.drop_zero]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at W ⊢
              by_cases hnr : P.len r ≤ n
              · simp only [hnr, ↓reduceIte]
                rw [ih l hl, den_ref, den_ref, W, List.map_append, List.drop_append,
                  List.drop_of_length_le (l := List.map _ (decoWordAt P r false)) (by simpa using hnr)]
                simp
              · simp only [hnr, ↓reduceIte]
                rw [den_cat, ih r hr, den_ref, den_ref, den_ref, W, List.map_append, List.drop_append,
                  Nat.sub_eq_zero_of_le (by simp; omega), List.drop_zero]
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih l hl, den_ref, den_ref, decoWordAt_cat_left hn hl hr]
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih r hr, den_ref, den_ref, decoWordAt_cat_right hn hl hr]
        · simp only [hl, hr, ↓reduceDIte]
          simp [den, decoWordAt_cat_none hn hl hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_ref, den_ref, decoWordAt_dual hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, decoWordAt_dual_none hn hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_ref, den_ref, map_decoWordAt_deco D hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, decoWordAt_deco_none hn hj]

/-! ## Prefixes and suffixes of the duplications of COPY along one path -/

/-- **The first `n` slots of the duplications along a node**, along one path of the program. -/
def dupTake (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ) :
    DecoSel R R.Perms :=
  if 2 * P.len i ≤ n then dupRef s i g b else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if n ≤ 2 * P.len r then dupTake s r g true n
            else cat (dupRef s r g true) (dupTake s l g true (n - 2 * P.len r))
          else
            if n ≤ 2 * P.len l then dupTake s l g false n
            else cat (dupRef s l g false) (dupTake s r g false (n - 2 * P.len l))
        else dupTake s l g b n
      else if _hr : r < i then dupTake s r g b n else lit []
  | .dual j => if _hj : j < i then dupTake s j g (!b) n else lit []
  | .deco h j => if _hj : j < i then dupTake s j (g * D.decoVal h) b n else lit []
  | .letter _ => if n = 0 then lit [] else lit [s]
  | _ => lit []
termination_by i
decreasing_by all_goals assumption

/-- **All but the first `n` slots of the duplications along a node**, along one path of the program. -/
def dupDrop (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ) :
    DecoSel R R.Perms :=
  if n = 0 then dupRef s i g b else
  if 2 * P.len i ≤ n then lit [] else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if 2 * P.len r ≤ n then dupDrop s l g true (n - 2 * P.len r)
            else cat (dupDrop s r g true n) (dupRef s l g true)
          else
            if 2 * P.len l ≤ n then dupDrop s r g false (n - 2 * P.len l)
            else cat (dupDrop s l g false n) (dupRef s r g false)
        else dupDrop s l g b n
      else if _hr : r < i then dupDrop s r g b n else lit []
  | .dual j => if _hj : j < i then dupDrop s j g (!b) n else lit []
  | .deco h j => if _hj : j < i then dupDrop s j (g * D.decoVal h) b n else lit []
  | .letter _ => ref i g b
  | _ => lit []
termination_by i
decreasing_by all_goals assumption

/-- The selected word of a duplicated reference is the duplicated pairs of the selected decorated
    word of the node. -/
theorem den_dupRef (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (i : ℕ) (g : R.Perms) (b : Bool) :
    den P D (dupRef s i g b) = dupPairs s ((decoWordAt P i b).map (D.selOf g)) := rfl

/-- The selected word of a duplicated reference to a letter node. -/
theorem den_dupRef_letter {s : Σ a : Fin R.letters, Fin (R.readerCount a)} {i : ℕ} {p : Letter × (ℕ × ℕ)}
    (hn : P.node i = .letter p) (g : R.Perms) (b : Bool) :
    ∃ t, den P D (dupRef s i g b) = [s, t] ∧ den P D (ref i g b) = [t] := by
  have hl : (decoWordAt P i b).length = 1 := by rw [length_decoWordAt, len_letter hn]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
  exact ⟨D.selOf g x, by rw [den_dupRef, hx]; rfl, by rw [den_ref, hx]; rfl⟩

/-- **A prefix of the duplications along one path is the prefix of their selected word.** -/
theorem den_dupTake (s : Σ a : Fin R.letters, Fin (R.readerCount a)) : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
    den P D (dupTake P D s i g b n) = (den P D (dupRef s i g b)).take n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  have hlen : ∀ j g' b', (den P D (dupRef s j g' b')).length = 2 * P.len j := fun j g' b' => by
    rw [den_dupRef, length_dupPairs, List.length_map, length_decoWordAt]
  rw [dupTake]
  by_cases hle : 2 * P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rw [List.take_of_length_le (by rw [hlen]; exact hle)]
  simp only [hle, ↓reduceIte]
  generalize hn : P.node i = nd
  cases nd with
  | empty => simp [den, dupPairs, decoWordAt_empty hn]
  | letter p =>
      have h1 := len_letter hn
      obtain ⟨t, ht, _⟩ := den_dupRef_letter P D (s := s) hn g b
      rw [ht]
      rcases Nat.lt_or_ge n 1 with h0 | h0
      · have : n = 0 := by omega
        subst this
        simp [den]
      · have : n = 1 := by omega
        subst this
        simp [den]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have W := decoWordAt_cat hn hl hr b
          cases b with
          | true =>
              simp only [↓reduceIte] at W ⊢
              have E : den P D (dupRef s i g true) = den P D (dupRef s r g true) ++ den P D (dupRef s l g true) := by
                rw [den_dupRef, den_dupRef, den_dupRef, W, List.map_append, dupPairs_append]
              by_cases hnr : n ≤ 2 * P.len r
              · simp only [hnr, ↓reduceIte]
                rw [ih r hr, E, List.take_append_of_le_length (by rw [hlen]; exact hnr)]
              · simp only [hnr, ↓reduceIte]
                rw [den_cat, ih l hl, E, List.take_append, List.take_of_length_le (l := den P D (dupRef s r g true))
                  (by rw [hlen]; omega), hlen]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at W ⊢
              have E : den P D (dupRef s i g false) =
                  den P D (dupRef s l g false) ++ den P D (dupRef s r g false) := by
                rw [den_dupRef, den_dupRef, den_dupRef, W, List.map_append, dupPairs_append]
              by_cases hnl : n ≤ 2 * P.len l
              · simp only [hnl, ↓reduceIte]
                rw [ih l hl, E, List.take_append_of_le_length (by rw [hlen]; exact hnl)]
              · simp only [hnl, ↓reduceIte]
                rw [den_cat, ih r hr, E, List.take_append, List.take_of_length_le (l := den P D (dupRef s l g false))
                  (by rw [hlen]; omega), hlen]
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih l hl, den_dupRef, den_dupRef, decoWordAt_cat_left hn hl hr]
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih r hr, den_dupRef, den_dupRef, decoWordAt_cat_right hn hl hr]
        · simp only [hl, hr, ↓reduceDIte]
          simp [den, dupPairs, decoWordAt_cat_none hn hl hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_dupRef, den_dupRef, decoWordAt_dual hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, dupPairs, decoWordAt_dual_none hn hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_dupRef, den_dupRef, map_decoWordAt_deco D hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, dupPairs, decoWordAt_deco_none hn hj]

/-- **A suffix of the duplications along one path is the suffix of their selected word.** -/
theorem den_dupDrop (s : Σ a : Fin R.letters, Fin (R.readerCount a)) : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
    den P D (dupDrop P D s i g b n) = (den P D (dupRef s i g b)).drop n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  have hlen : ∀ j g' b', (den P D (dupRef s j g' b')).length = 2 * P.len j := fun j g' b' => by
    rw [den_dupRef, length_dupPairs, List.length_map, length_decoWordAt]
  rw [dupDrop]
  by_cases h0 : n = 0
  · subst h0
    simp
  simp only [h0, ↓reduceIte]
  by_cases hle : 2 * P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rw [List.drop_of_length_le (by rw [hlen]; exact hle)]
    rfl
  simp only [hle, ↓reduceIte]
  generalize hn : P.node i = nd
  cases nd with
  | empty => simp [den, dupPairs, decoWordAt_empty hn]
  | letter p =>
      have h1 := len_letter hn
      obtain ⟨t, ht, hr⟩ := den_dupRef_letter P D (s := s) hn g b
      rw [ht, hr]
      have : n = 1 := by omega
      subst this
      rfl
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have W := decoWordAt_cat hn hl hr b
          cases b with
          | true =>
              simp only [↓reduceIte] at W ⊢
              have E : den P D (dupRef s i g true) = den P D (dupRef s r g true) ++ den P D (dupRef s l g true) := by
                rw [den_dupRef, den_dupRef, den_dupRef, W, List.map_append, dupPairs_append]
              by_cases hnr : 2 * P.len r ≤ n
              · simp only [hnr, ↓reduceIte]
                rw [ih l hl, E, List.drop_append, List.drop_of_length_le (l := den P D (dupRef s r g true))
                  (by rw [hlen]; exact hnr), hlen]
                simp
              · simp only [hnr, ↓reduceIte]
                rw [den_cat, ih r hr, E, List.drop_append, Nat.sub_eq_zero_of_le (by rw [hlen]; omega),
                  List.drop_zero]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at W ⊢
              have E : den P D (dupRef s i g false) =
                  den P D (dupRef s l g false) ++ den P D (dupRef s r g false) := by
                rw [den_dupRef, den_dupRef, den_dupRef, W, List.map_append, dupPairs_append]
              by_cases hnl : 2 * P.len l ≤ n
              · simp only [hnl, ↓reduceIte]
                rw [ih r hr, E, List.drop_append, List.drop_of_length_le (l := den P D (dupRef s l g false))
                  (by rw [hlen]; exact hnl), hlen]
                simp
              · simp only [hnl, ↓reduceIte]
                rw [den_cat, ih l hl, E, List.drop_append, Nat.sub_eq_zero_of_le (by rw [hlen]; omega),
                  List.drop_zero]
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih l hl, den_dupRef, den_dupRef, decoWordAt_cat_left hn hl hr]
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih r hr, den_dupRef, den_dupRef, decoWordAt_cat_right hn hl hr]
        · simp only [hl, hr, ↓reduceDIte]
          simp [den, dupPairs, decoWordAt_cat_none hn hl hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_dupRef, den_dupRef, decoWordAt_dual hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, dupPairs, decoWordAt_dual_none hn hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, den_dupRef, den_dupRef, map_decoWordAt_deco D hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [den, dupPairs, decoWordAt_deco_none hn hj]

/-- **The first `n` letters of a term.** -/
def take (n : ℕ) : DecoSel R R.Perms → DecoSel R R.Perms
  | lit s => lit (s.take n)
  | ref i g b => refTake P D i g b n
  | cat x y => if n ≤ len P x then take n x else cat x (take (n - len P x) y)
  | dupRef s i g b => dupTake P D s i g b n

/-- **All but the first `n` letters of a term.** -/
def drop (n : ℕ) : DecoSel R R.Perms → DecoSel R R.Perms
  | lit s => lit (s.drop n)
  | ref i g b => refDrop P D i g b n
  | cat x y => if len P x ≤ n then drop (n - len P x) y else cat (drop n x) y
  | dupRef s i g b => dupDrop P D s i g b n

/-- Taking from a selection takes from its selected word. -/
theorem den_take (n : ℕ) : ∀ σ : DecoSel R R.Perms, den P D (take P D n σ) = (den P D σ).take n
  | lit _ => rfl
  | ref i g b => den_refTake P D i g b n
  | dupRef s i g b => den_dupTake P D s i g b n
  | cat x y => by
      simp only [take]
      split_ifs with h
      · rw [den_take n x, den_cat, List.take_append_of_le_length (by rw [← len_eq P D]; exact h)]
      · rw [den_cat, den_cat, den_take _ y, List.take_append,
          List.take_of_length_le (l := den P D x) (by rw [← len_eq P D]; omega), ← len_eq P D x]

/-- Dropping from a selection drops from its selected word. -/
theorem den_drop (n : ℕ) : ∀ σ : DecoSel R R.Perms, den P D (drop P D n σ) = (den P D σ).drop n
  | lit _ => rfl
  | ref i g b => den_refDrop P D i g b n
  | dupRef s i g b => den_dupDrop P D s i g b n
  | cat x y => by
      simp only [drop]
      split_ifs with h
      · rw [den_drop _ y, den_cat, List.drop_append,
          List.drop_of_length_le (l := den P D x) (by rw [← len_eq P D]; exact h), ← len_eq P D x]
        simp
      · rw [den_cat, den_cat, den_drop n x, List.drop_append, Nat.sub_eq_zero_of_le (by rw [← len_eq P D]; omega),
          List.drop_zero]

end DecoSel

/-- **The representation of selected words over a decorated word program** (Lemma 14.37): terms over the nodes
of `P` under accumulated members, explicit words and concatenations; prefixes and suffixes descend one path. -/
def decoAlg : SelAlg R where
  Sel := DecoSel R R.Perms
  den := DecoSel.den P D
  lit := DecoSel.lit
  den_lit _ := rfl
  take := DecoSel.take P D
  den_take := DecoSel.den_take P D
  drop := DecoSel.drop P D
  den_drop := DecoSel.den_drop P D
  cat := DecoSel.cat
  den_cat _ _ := rfl
  move := DecoSel.move
  den_move := DecoSel.den_move P D

/-! ## The oracle values at read cups and read caps -/

/-- **The selected word of the slots of a read cup** at the port `q` under an accumulated member: the
decorated word of the port, followed by its genuine dual (the diagonal law). -/
def cupSel {G : Type} (q : ℕ × Bool) (g : G) : DecoSel R G := .cat (.ref q.1 g (!q.2)) (.ref q.1 g q.2)

/-- **The selected word of the slots of a read cap** at the port `q`: the genuine dual of the port word, then the
port word. -/
def capSel {G : Type} (q : ℕ × Bool) (g : G) : DecoSel R G := .cat (.ref q.1 g q.2) (.ref q.1 g (!q.2))

/-- The letters of a reference are those of the port word of the erased program. -/
theorem den_ref_letters (i : ℕ) (g : R.Perms) (b : Bool) :
    SelWord.letters (DecoSel.den P D (.ref i g b)) =
      (SymPlGH.Record.Direct.portWordAt (SymPlGH.Record.Direct.eraseDecorated P) (i, !b)).map
        (fun x => D.lo x) := by
  have e := SymPlGH.Record.Direct.word_eraseDecorated P i
  cases b
  · simp only [DecoSel.den, decoWordAt, Bool.false_eq_true, ↓reduceIte, SymPlGH.Record.Direct.portWordAt,
      Bool.not_false, SymPlGH.NativeOwner.WordNode.dualWord, ← e, SelWord.letters, List.map_map]
    simp [Function.comp_def, DecoReading.selOf, DecoLetter.dual, List.map_reverse]
  · simp only [DecoSel.den, decoWordAt, ↓reduceIte, SymPlGH.Record.Direct.portWordAt, Bool.not_true,
      Bool.false_eq_true, ← e, SelWord.letters, List.map_map]
    simp [Function.comp_def, DecoReading.selOf]

end SymPlGH.Evaluation.Odd.Record
