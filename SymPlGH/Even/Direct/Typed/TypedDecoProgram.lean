module

public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.RecordWordBridge
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# The typed decorated word program

Lemmas 14.34 and 14.37 (the decorated word program and its evaluation), Lemma 14.23;
Lemma 13.25 (every letter of a word typed at its own left lift) and Lemmas 13.25 and 14.37 (the
lists at the lifts as permutations of the global slots).

The typed copy of a decorated word program, as `typedProgram` is the typed copy of a word program: one empty node, then
the typed copy of every node at every left lift (`typedDecoNode`, at the address `typedAddr`). A letter is typed at the
lift with its label kept, a concatenation reads its second part at the lift after the first, a dual reads its word at
the lift before it, a decoration keeps the lift and is named by the typed address of its own copy, and a reference to
an address not before the node reads the empty node.

* `typedDecoWordAt`: the typed decorated word of a decorated word read from a left lift, every letter at its own left
  lift with its label and decorations; its letters are the typed word of its letters (`map_fst_typedDecoWordAt`), it
  commutes with decorations (`typedDecoWordAt_decorate`) and with genuine duals (`dual_typedDecoWordAt`);
* `typedDecoWord`: the typed decorated word of a node at a left lift, by recursion on the node, every decoration named
  by the typed address of its copy; with the decorations erased it is the typed decorated word of the word of the node
  (`map_erase_typedDecoWord`), so its letters are the typed word of the letters of the node (`map_fst_typedDecoWord`)
  and its labels are those of the node (`labels_typedDecoWord`);
* `word_typedDecoProgram`: the typed decorated program carries the typed decorated word of every node at every lift,
  and `decoWordAt_typedDecoProgram` the typed decorated word of every port in both orientations (`typedDecoPortWord`,
  `dual_typedDecoWord`);
* `typedDecoReading`: the reading of the typed program built from a reading of the untyped one, its letters given by a
  letter map of the typed letters, its starting slots carried along equal reader counts, and the decoration of the copy
  of a node `i` at a lift `l` the slot permutation of the decoration of `i` through a map of the slot permutations,
  read at the twist `l⁻¹ κ i` accumulated above it (`typedDecoReading_decoVal_deco`). At the lifts a list is a
  permutation of the global slots, the product of a slot permutation and a change of sort (Lemma 13.25); the
  position of a letter is the slot image of its start under the product of the member and the decorations on its path
  (Section 12), and in the coordinates of a typed letter a decoration is read at the change of sort of the part of
  that product above it (Lemma 14.37). `letters_den_ref_typed`: the selected word of a reference to a typed node
  has the datum letters of the typed word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Typed decorated words -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- **The typed decorated word of a decorated word read from a left lift** (Lemma 13.25): every letter typed at
its own left lift, its label and decorations kept. -/
def typedDecoWordAt : DecoWord → H → DecoWord
  | [], _ => []
  | t :: w, l => (tl t.1 l, t.2) :: typedDecoWordAt w (T.σ (lo t.1) * l)

/-- The typed decorated word of the empty word is empty. -/
@[simp] theorem typedDecoWordAt_nil (l : H) : typedDecoWordAt T lo tl [] l = [] := rfl

/-- The typed decorated word of a cons, with the lift moved by the head letter. -/
theorem typedDecoWordAt_cons (t : DecoLetter) (w : DecoWord) (l : H) :
    typedDecoWordAt T lo tl (t :: w) l = (tl t.1 l, t.2) :: typedDecoWordAt T lo tl w (T.σ (lo t.1) * l) := rfl

/-- The typed decorated word has the length of the word. -/
theorem length_typedDecoWordAt : ∀ (w : DecoWord) (l : H), (typedDecoWordAt T lo tl w l).length = w.length
  | [], _ => rfl
  | _ :: w, _ => by simp [typedDecoWordAt, length_typedDecoWordAt w]

/-- **The letters of a typed decorated word are the typed word of its letters.** -/
theorem map_fst_typedDecoWordAt : ∀ (w : DecoWord) (l : H),
    (typedDecoWordAt T lo tl w l).map Prod.fst = typedWordAt T lo tl (w.map Prod.fst) l
  | [], _ => rfl
  | t :: w, l => by
      rw [typedDecoWordAt_cons, List.map_cons, map_fst_typedDecoWordAt w, List.map_cons, typedWordAt_cons]
/-- **The labels of a typed decorated word are those of the word.** -/
theorem labels_typedDecoWordAt : ∀ (w : DecoWord) (l : H),
    (typedDecoWordAt T lo tl w l).map (fun t => t.2.1) = w.map (fun t => t.2.1)
  | [], _ => rfl
  | t :: w, l => by
      rw [typedDecoWordAt_cons, List.map_cons, labels_typedDecoWordAt w, List.map_cons]


/-- The typed decorated word of a concatenation is the two typed decorated words side by side, the second from the
lift after the first. -/
theorem typedDecoWordAt_append : ∀ (u v : DecoWord) (l : H),
    typedDecoWordAt T lo tl (u ++ v) l =
      typedDecoWordAt T lo tl u l ++ typedDecoWordAt T lo tl v (wordPerm T.σ ((u.map Prod.fst).map lo) * l)
  | [], v, l => by simp
  | t :: u, v, l => by
      rw [List.cons_append, typedDecoWordAt_cons, typedDecoWordAt_cons, typedDecoWordAt_append u v, List.cons_append,
        List.map_cons, List.map_cons, wordPerm_cons, mul_assoc]

/-- The typed decorated word of a decorated word under one more decoration is the decorated typed decorated word. -/
theorem typedDecoWordAt_decorate (h : ℕ) : ∀ (w : DecoWord) (l : H),
    typedDecoWordAt T lo tl (w.map (DecoLetter.decorate h)) l =
      (typedDecoWordAt T lo tl w l).map (DecoLetter.decorate h)
  | [], _ => rfl
  | t :: w, l => by
      rw [List.map_cons, typedDecoWordAt_cons, typedDecoWordAt_cons, List.map_cons, typedDecoWordAt_decorate h w]
      rfl

variable {T lo tl}

/-- **The typed decorated word of a genuine dual is the dual of the typed decorated word**, read from the lift after
the word, when the typed letter of a dual letter at the lift after the letter is the dual of the typed letter. -/
theorem dual_typedDecoWordAt (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) :
    ∀ (w : DecoWord) (l : H), (typedDecoWordAt T lo tl w l).reverse.map DecoLetter.dual =
      typedDecoWordAt T lo tl (w.reverse.map DecoLetter.dual) (wordPerm T.σ ((w.map Prod.fst).map lo) * l)
  | [], l => rfl
  | t :: w, l => by
      have hw : ((w.reverse.map DecoLetter.dual).map Prod.fst).map lo =
          (WordNode.dualWord (w.map Prod.fst)).map lo := by
        congr 1
        simp [WordNode.dualWord, DecoLetter.dual, List.map_reverse, Function.comp_def]
      have ih := dual_typedDecoWordAt hmate hdual w (T.σ (lo t.1) * l)
      have hperm : wordPerm T.σ (((t :: w).map Prod.fst).map lo) * l =
          wordPerm T.σ ((w.map Prod.fst).map lo) * (T.σ (lo t.1) * l) := by
        simp only [List.map_cons, wordPerm_cons, mul_assoc]
      have hlast : [DecoLetter.dual (tl t.1 l, t.2)] =
          typedDecoWordAt T lo tl [DecoLetter.dual t]
            (wordPerm T.σ (((w.reverse.map DecoLetter.dual).map Prod.fst).map lo) *
              (wordPerm T.σ ((w.map Prod.fst).map lo) * (T.σ (lo t.1) * l))) := by
        rw [hw, wordPerm_dualWord hmate, inv_mul_cancel_left, typedDecoWordAt_cons, typedDecoWordAt_nil]
        have hd := hdual t.1 l
        simp only [DecoLetter.dual, dualLetter] at hd ⊢
        rw [hd]
      rw [hperm, typedDecoWordAt_cons, List.reverse_cons, List.map_append, ih, List.reverse_cons, List.map_append,
        typedDecoWordAt_append, List.map_singleton, List.map_singleton, hlast]

end Words

/-! ## The typed decorated program -/

section Program

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- The letters of the word of an address as the node `i` reads it: none at an address not before `i`. -/
def decoWordBefore (P : DecoProgram) (i j : ℕ) : Word := if j < i then (P.word j).map Prod.fst else []

/-- **The typed copy of a decorated node** at a left lift: a letter typed at the lift with its label, a concatenation
reading its second part at the lift after the first, a dual reading its word at the lift before it, a decoration
keeping the lift and named by the typed address of its own copy; a reference to an address not before the node reads
the empty node `0`. -/
def typedDecoNode (P : DecoProgram) (i : ℕ) (l : H) : DecoNode :=
  match P.node i with
  | .empty => .empty
  | .letter p => .letter (tl p.1 l, p.2)
  | .cat j k => .cat (if j < i then typedAddr j l else 0)
      (if k < i then typedAddr k (wordPerm T.σ ((decoWordBefore P i j).map lo) * l) else 0)
  | .dual j => .dual (if j < i then typedAddr j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * l) else 0)
  | .deco _ j => .deco (typedAddr i l) (if j < i then typedAddr j l else 0)

/-- **The typed decorated word program** (for Lemma 12.4): the empty node, then the typed copy of every node
at every lift. -/
def typedDecoProgram (P : DecoProgram) : DecoProgram :=
  List.ofFn fun a : Fin (1 + P.length * Fintype.card H) =>
    if a.val = 0 then .empty
    else typedDecoNode T lo tl P ((a.val - 1) / Fintype.card H) (liftOfIdx ((a.val - 1) % Fintype.card H))

/-- The typed decorated program has `1 + P.length * |H|` nodes. -/
theorem length_typedDecoProgram (P : DecoProgram) :
    (typedDecoProgram T lo tl P).length = 1 + P.length * Fintype.card H := by
  simp [typedDecoProgram]

/-- A typed address of a node of the program lies in the typed decorated program. -/
theorem typedAddr_lt_length_deco {P : DecoProgram} {i : ℕ} (hi : i < P.length) (l : H) :
    typedAddr i l < (typedDecoProgram T lo tl P).length := by
  rw [length_typedDecoProgram]
  unfold typedAddr
  have h1 := (Fintype.equivFin H l).isLt
  have h2 : (i + 1) * Fintype.card H ≤ P.length * Fintype.card H := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at h2
  omega

/-- The node of a typed address. -/
theorem typedAddr_div (i : ℕ) (l : H) : (typedAddr i l - 1) / Fintype.card H = i := by
  have hN : 0 < Fintype.card H := Fintype.card_pos
  have he := (Fintype.equivFin H l).isLt
  have hsub : typedAddr i l - 1 = (Fintype.equivFin H l : ℕ) + i * Fintype.card H := by
    unfold typedAddr
    omega
  rw [hsub, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt he, zero_add]

/-- The lift of a typed address. -/
theorem liftOfIdx_typedAddr (i : ℕ) (l : H) : liftOfIdx ((typedAddr i l - 1) % Fintype.card H) = l := by
  have he := (Fintype.equivFin H l).isLt
  have hsub : typedAddr i l - 1 = (Fintype.equivFin H l : ℕ) + i * Fintype.card H := by
    unfold typedAddr
    omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he, liftOfIdx_equivFin]

/-- The node at zero of the typed decorated program is empty. -/
theorem node_typedDecoProgram_zero (P : DecoProgram) : (typedDecoProgram T lo tl P).node 0 = .empty := by
  unfold DecoProgram.node
  rw [List.getD_eq_getElem _ _ (by rw [length_typedDecoProgram]; omega)]
  simp [typedDecoProgram]

/-- The node of the typed decorated program at a typed address is the typed decorated node. -/
theorem node_typedDecoProgram_addr {P : DecoProgram} {i : ℕ} (hi : i < P.length) (l : H) :
    (typedDecoProgram T lo tl P).node (typedAddr i l) = typedDecoNode T lo tl P i l := by
  unfold DecoProgram.node
  rw [List.getD_eq_getElem _ _ (typedAddr_lt_length_deco T lo tl hi l)]
  simp only [typedDecoProgram, List.getElem_ofFn]
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp (typedAddr_pos i l)), typedAddr_div, liftOfIdx_typedAddr]

/-- The word at zero of the typed decorated program is empty. -/
theorem word_typedDecoProgram_zero (P : DecoProgram) : (typedDecoProgram T lo tl P).word 0 = [] := by
  rw [DecoProgram.word_eq_node, node_typedDecoProgram_zero]
  rfl

/-- **The typed decorated word of a node at a left lift** (for Lemma 12.4), by recursion on the node: a letter
typed at the lift with its label, a concatenation reading its second part at the lift after the first, a dual reading
its word at the lift before it, a decoration decorating its word by the typed address of its own copy; a reference to
an address not before the node reads the empty word. -/
def typedDecoWord (P : DecoProgram) (i : ℕ) (l : H) : DecoWord :=
  match P.node i with
  | .empty => []
  | .letter p => [(tl p.1 l, p.2, [])]
  | .cat j k =>
      (if _ : j < i then typedDecoWord P j l else []) ++
        (if _ : k < i then typedDecoWord P k (wordPerm T.σ ((decoWordBefore P i j).map lo) * l) else [])
  | .dual j =>
      (if _ : j < i then typedDecoWord P j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * l)
        else []).reverse.map DecoLetter.dual
  | .deco _ j => (if _ : j < i then typedDecoWord P j l else []).map (DecoLetter.decorate (typedAddr i l))
termination_by i

variable {T lo tl} in
/-- **The typed decorated program carries the typed decorated word of every node at every lift** (Lemma 13.25). -/
theorem word_typedDecoProgram (P : DecoProgram) :
    ∀ (i : ℕ) (l : H), (typedDecoProgram T lo tl P).word (typedAddr i l) = typedDecoWord T lo tl P i l := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    by_cases hi : i < P.length
    · have hbefore : ∀ (j : ℕ) (l' : H),
          (if (if j < i then typedAddr j l' else 0) < typedAddr i l then
            (typedDecoProgram T lo tl P).word (if j < i then typedAddr j l' else 0) else []) =
            if j < i then typedDecoWord T lo tl P j l' else [] := by
        intro j l'
        by_cases hj : j < i
        · rw [ite_eq_left hj, ite_eq_left (typedAddr_lt hj l l'), ih j hj l', ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_left (typedAddr_pos i l), word_typedDecoProgram_zero, ite_eq_right hj]
      rw [DecoProgram.word_eq_node, node_typedDecoProgram_addr T lo tl hi, typedDecoWord]
      unfold typedDecoNode
      rcases P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
      · rfl
      · rfl
      · simp only [DecoNode.read, dite_eq_ite]
        rw [hbefore, hbefore]
      · simp only [DecoNode.read, dite_eq_ite]
        rw [hbefore]
      · simp only [DecoNode.read, dite_eq_ite]
        rw [hbefore]
    · have hn : P.node i = .empty := by
        unfold DecoProgram.node
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        rfl
      rw [typedDecoWord, hn]
      dsimp only
      apply DecoProgram.word_of_length_le
      rw [length_typedDecoProgram]
      unfold typedAddr
      have h2 : P.length * Fintype.card H ≤ i * Fintype.card H :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt hi)
      omega

variable {T lo tl}

/-- **With the decorations erased the typed decorated word of a node is the typed decorated word of its word**, when
the typed letter of a dual letter at the lift after the letter is the dual of the typed letter. -/
theorem map_erase_typedDecoWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) :
    ∀ (i : ℕ) (l : H), (typedDecoWord T lo tl P i l).map DecoLetter.erase =
      (typedDecoWordAt T lo tl (P.word i) l).map DecoLetter.erase := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    have hc : ∀ (j : ℕ) (l' : H), ((if j < i then typedDecoWord T lo tl P j l' else []).map DecoLetter.erase) =
        (typedDecoWordAt T lo tl (if j < i then P.word j else []) l').map DecoLetter.erase := by
      intro j l'
      by_cases hj : j < i
      · rw [ite_eq_left hj, ite_eq_left hj, ih j hj l']
      · rw [ite_eq_right hj, ite_eq_right hj]
        rfl
    have er : ∀ w : DecoWord, (w.reverse.map DecoLetter.dual).map DecoLetter.erase =
        (w.map DecoLetter.erase).reverse.map dualLabelled := fun w => by
      simp only [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase_dual]
    have ed : ∀ (h : ℕ) (w : DecoWord), (w.map (DecoLetter.decorate h)).map DecoLetter.erase =
        w.map DecoLetter.erase := fun h w => by
      rw [List.map_map]
      exact List.map_congr_left fun t _ => rfl
    rw [typedDecoWord, DecoProgram.word_eq_node P i]
    rcases P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · rfl
    · rfl
    · have hlift : wordPerm T.σ ((decoWordBefore P i j).map lo) =
          wordPerm T.σ (((if j < i then P.word j else []).map Prod.fst).map lo) := by
        unfold decoWordBefore
        split_ifs <;> rfl
      simp only [DecoNode.read, dite_eq_ite]
      rw [hlift, typedDecoWordAt_append, List.map_append, List.map_append, hc, hc]
    · simp only [DecoNode.read, dite_eq_ite]
      rw [er, hc]
      by_cases hj : j < i
      · simp only [hj, ↓reduceIte]
        rw [← er, dual_typedDecoWordAt hmate hdual, mul_inv_cancel_left]
      · simp only [hj, ↓reduceIte]
        rfl
    · simp only [DecoNode.read, dite_eq_ite]
      rw [typedDecoWordAt_decorate, ed, ed, hc]

/-- **The letters of the typed decorated word of a node are the typed word of its letters.** -/
theorem map_fst_typedDecoWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (i : ℕ) (l : H) :
    (typedDecoWord T lo tl P i l).map Prod.fst = typedWordAt T lo tl ((P.word i).map Prod.fst) l := by
  have h := congrArg (List.map Prod.fst) (map_erase_typedDecoWord hmate hdual P i l)
  simp only [List.map_map] at h
  rw [← map_fst_typedDecoWordAt]
  exact h

/-- The typed decorated word of a node has the length of the word of the node. -/
theorem length_typedDecoWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (i : ℕ) (l : H) :
    (typedDecoWord T lo tl P i l).length = (P.word i).length := by
  have h := congrArg List.length (map_erase_typedDecoWord hmate hdual P i l)
  simp only [List.length_map, length_typedDecoWordAt] at h
  exact h

variable (T lo) in
/-- **The typed decorated port** of a port at a left lift (`true` forward, `false` the genuine dual, as `decoWordAt`):
the typed copy of its node, at the lift before the node for the dual. -/
def typedDecoPort (P : DecoProgram) (p : ℕ × Bool) (l : H) : ℕ × Bool :=
  (typedAddr p.1 (if p.2 then l else (wordPerm T.σ (((P.word p.1).map Prod.fst).map lo))⁻¹ * l), p.2)

variable (T lo tl) in
/-- **The typed decorated word of a port at a left lift**: the typed decorated word of its node forward, its genuine
dual read from the lift before the node otherwise. -/
def typedDecoPortWord (P : DecoProgram) (i : ℕ) (b : Bool) (l : H) : DecoWord :=
  if b then typedDecoWord T lo tl P i l
  else (typedDecoWord T lo tl P i ((wordPerm T.σ (((P.word i).map Prod.fst).map lo))⁻¹ * l)).reverse.map
    DecoLetter.dual

/-- **The typed decorated program carries the typed decorated word of every port**: the decorated word of the typed
port read in its orientation is the typed decorated word of the port. -/
theorem decoWordAt_typedDecoProgram (P : DecoProgram) (i : ℕ) (b : Bool) (l : H) :
    decoWordAt (typedDecoProgram T lo tl P) (typedDecoPort T lo P (i, b) l).1 (typedDecoPort T lo P (i, b) l).2 =
      typedDecoPortWord T lo tl P i b l := by
  cases b
  · simp only [decoWordAt, typedDecoPort, typedDecoPortWord, Bool.false_eq_true, ↓reduceIte]
    rw [word_typedDecoProgram]
  · simp only [decoWordAt, typedDecoPort, typedDecoPortWord, ↓reduceIte]
    exact word_typedDecoProgram P i l

/-- **The genuine dual of the typed decorated word of a node, with the decorations erased, is the typed decorated word
of the dual word** from the lift after the word. -/
theorem dual_typedDecoWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (i : ℕ) (l : H) :
    ((typedDecoWord T lo tl P i l).reverse.map DecoLetter.dual).map DecoLetter.erase =
      (typedDecoWordAt T lo tl ((P.word i).reverse.map DecoLetter.dual)
        (wordPerm T.σ (((P.word i).map Prod.fst).map lo) * l)).map DecoLetter.erase := by
  rw [← dual_typedDecoWordAt hmate hdual]
  have e : ∀ w : DecoWord, (w.reverse.map DecoLetter.dual).map DecoLetter.erase =
      (w.map DecoLetter.erase).reverse.map dualLabelled := fun w => by
    simp only [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase_dual]
  rw [e, e, map_erase_typedDecoWord hmate hdual]

/-- **With the decorations erased the typed decorated word of a port is the typed decorated word of the decorated word
of the port.** -/
theorem map_erase_typedDecoPortWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (i : ℕ) (b : Bool)
    (l : H) :
    (typedDecoPortWord T lo tl P i b l).map DecoLetter.erase =
      (typedDecoWordAt T lo tl (decoWordAt P i b) l).map DecoLetter.erase := by
  cases b
  · simp only [typedDecoPortWord, decoWordAt, Bool.false_eq_true, ↓reduceIte]
    rw [dual_typedDecoWord hmate hdual, mul_inv_cancel_left]
  · simp only [typedDecoPortWord, decoWordAt, ↓reduceIte]
    exact map_erase_typedDecoWord hmate hdual P i l

/-- **The letters of the typed decorated word of a port are the typed word of the letters of the port.** -/
theorem map_fst_typedDecoPortWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (i : ℕ) (b : Bool)
    (l : H) :
    (typedDecoPortWord T lo tl P i b l).map Prod.fst = typedWordAt T lo tl ((decoWordAt P i b).map Prod.fst) l := by
  have h := congrArg (List.map Prod.fst) (map_erase_typedDecoPortWord hmate hdual P i b l)
  simp only [List.map_map] at h
  rw [← map_fst_typedDecoWordAt]
  exact h

end Program

/-! ## The reading of the typed decorated program -/

section Reading

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} {H : Type} [Group H] [Fintype H]

/-- **The value of a decoration of the typed program** (for Lemma 12.4): at the typed address
`typedAddr i l` of the copy of a decoration node `i` at a lift `l`, the value of the decoration of `i` read at the twist
`l⁻¹ κ i` accumulated above it; `1` at the other addresses. The address names the node `(k - 1) / |H|` and the lift
`liftOfIdx ((k - 1) % |H|)`. -/
def typedDecoVal (vals : ℕ → RT.Perms) (P : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) (k : ℕ) :
    RT.Perms :=
  match P.node ((k - 1) / Fintype.card H) with
  | .deco h _ => act ((liftOfIdx ((k - 1) % Fintype.card H))⁻¹ * κ ((k - 1) / Fintype.card H)) (vals h)
  | _ => 1

/-- **The value of the decoration of the copy of a decoration node at a lift** is the value of its decoration read at
the twist `l⁻¹ κ i`. -/
theorem typedDecoVal_deco (vals : ℕ → RT.Perms) {P : DecoProgram} (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)
    {i h j : ℕ} (hn : P.node i = .deco h j) (l : H) :
    typedDecoVal vals P act κ (typedAddr i l) = act (l⁻¹ * κ i) (vals h) := by
  simp only [typedDecoVal, typedAddr_div, liftOfIdx_typedAddr, hn]

/-- **The values of the decorations of the typed program** at its addresses, as a list. -/
def typedDecoVals (vals : ℕ → RT.Perms) (P : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) :
    List RT.Perms :=
  (List.range (1 + P.length * Fintype.card H)).map (typedDecoVal vals P act κ)

/-- The list of the values of the decorations reads the value at every address. -/
theorem typedDecoVals_getD (vals : ℕ → RT.Perms) (P : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)
    (k : ℕ) : (typedDecoVals vals P act κ).getD k 1 = typedDecoVal vals P act κ k := by
  unfold typedDecoVals
  by_cases hk : k < 1 + P.length * Fintype.card H
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    have hn : P.node ((k - 1) / Fintype.card H) = .empty := by
      have hN : 0 < Fintype.card H := Fintype.card_pos
      have hle : P.length ≤ (k - 1) / Fintype.card H := by
        rw [Nat.le_div_iff_mul_le hN]
        omega
      unfold DecoProgram.node
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
      rfl
    simp only [typedDecoVal, hn]

/-- **The reading of the typed decorated program** from a reading of the untyped one: the datum letters of the typed
letters by a letter map, the starting slot of a label at a typed letter that of its untyped letter (equal reader
counts), and the decoration of the copy of a node `i` at a lift `l` the slot permutation of the decoration of `i`
through a map of the slot permutations, read at the twist `l⁻¹ κ i` accumulated above it (`typedDecoVal`). -/
def typedDecoReading (D : DecoReading R) (loT : Letter → Fin RT.letters) (untyped : Fin RT.letters → Fin R.letters)
    (hcount : ∀ a, R.readerCount (untyped a) = RT.readerCount a) (permMap : R.Perms → RT.Perms) (P : DecoProgram)
    (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) : DecoReading RT where
  lo := loT
  start lab a := Fin.cast (hcount a) (D.start lab (untyped a))
  decoVal := typedDecoVal (fun h => permMap (D.decoVal h)) P act κ

/-- **The selected word of a reference to a node has the datum letters of the decorated word of the node.** -/
theorem letters_den_ref (P : DecoProgram) (D : DecoReading RT) (j : ℕ) (g : RT.Perms) (b : Bool) :
    SelWord.letters (DecoSel.den P D (.ref j g b)) = ((decoWordAt P j b).map Prod.fst).map D.lo := by
  simp only [DecoSel.den_ref, SelWord.letters, List.map_map]
  rfl

end Reading

/-! ## The selected words of the typed ports -/

section Den

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

/-- **The selected word of a reference to a typed port has the datum letters of the typed word of the port**, when
the datum letter of a typed letter is the lifted letter of its letter. -/
theorem letters_den_ref_typed (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram)
    (D : DecoReading RT) (hlo : ∀ x l, D.lo (tl x l) = T.lo l (lo x)) (i : ℕ) (b : Bool) (l : H) (g : RT.Perms) :
    SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) D
        (.ref (typedDecoPort T lo P (i, b) l).1 g (typedDecoPort T lo P (i, b) l).2)) =
      T.word (((decoWordAt P i b).map Prod.fst).map lo) l := by
  rw [letters_den_ref, decoWordAt_typedDecoProgram, map_fst_typedDecoPortWord hmate hdual]
  exact map_typedWordAt T lo tl D.lo hlo _ l

end Den

end SymPlGH.Record.Direct
