module

public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.Cut.CutShared

/-!
# The typing of the runs of the positions with sharing

Lemma 14.23, read on sorts at the typed datum of
Lemma 14.37.

* A port of a decorated program is typed at a lift `l` times a member `m` exactly when the member and the decorations
  of every letter of the port put the letter at its lift: the start reader of its label, moved by the inverse of `m`
  times the product of its decorations, has the sort of the letter at its lift, the permutation of the letters before
  it times `l` (`PutsAtLift`, `typesPort_iff_putsAtLift`).
* The value word as decorated nodes is read on decorated letters: the decorated word of a node of the value word is its
  word over decorated letters, a function in normal form putting its group word outside the decorations of every
  letter (the letter toggled when flagged), or setting the constant letter with its start under its group word
  (`TransSym`, `translate_sym`).
* The node of a run reads the slice of the run of the decorated word of the node of the values, reversed when the run
  is reversed, its letters dualized when flagged (`runDecoWord`, `decoWordAt_runNode`). So the node of a run of the
  positions with sharing is typed at the lift of its first letter times its term exactly when the term and the
  decorations of the value of every letter of the run put the letter at its lift (`typesPort_runNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## A port typed letter by letter -/

section Lift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **A member puts a letter at a lift** (Lemma 14.23 read on sorts, Lemma 14.37): the start reader of the label
`s`, moved by the inverse of the member `m`, has the sort of the letter `a` at the lift `l`. -/
def PutsAtLift (a : Letter) (s : ℕ × ℕ) (m l : H) : Prop :=
  RT.letterSort (T.lo ((st s).1 * m⁻¹) (st s).2) = RT.letterSort (T.lo l (lo a))

end Lift

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **The twists of the decorations of a typed node are those of the node** (Lemma 13.25): the typed decorated word of
a node at a lift carries, letter for letter, the labelled letters of the typed decorated word of the word of the node
and the product of the twists of its decorations, outermost first. -/
theorem map_decoTw_typedDecoWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (tw : ℕ → H) (P : DecoProgram) :
    ∀ (i : ℕ) (l : H), (typedDecoWord T lo tl P i l).map (fun t => (DecoLetter.erase t, decoTw H tw P t)) =
      (typedDecoWordAt T lo tl (P.word i) l).map (fun u => (DecoLetter.erase u, (u.2.2.map tw).prod)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    have hc : ∀ (j : ℕ) (l' : H),
        ((if j < i then typedDecoWord T lo tl P j l' else []).map
          (fun t => (DecoLetter.erase t, decoTw H tw P t))) =
        (typedDecoWordAt T lo tl (if j < i then P.word j else []) l').map
          (fun u => (DecoLetter.erase u, (u.2.2.map tw).prod)) := by
      intro j l'
      by_cases hj : j < i
      · rw [ite_eq_left hj, ite_eq_left hj, ih j hj l']
      · rw [ite_eq_right hj, ite_eq_right hj]
        rfl
    have er : ∀ w : DecoWord, (w.reverse.map DecoLetter.dual).map
        (fun t => (DecoLetter.erase t, decoTw H tw P t)) =
        (w.map (fun t => (DecoLetter.erase t, decoTw H tw P t))).reverse.map
          (fun p => (dualLabelled p.1, p.2)) := fun w => by
      simp only [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase_dual]
      rfl
    have eru : ∀ w : DecoWord, (w.reverse.map DecoLetter.dual).map
        (fun u => (DecoLetter.erase u, (u.2.2.map tw).prod)) =
        (w.map (fun u => (DecoLetter.erase u, (u.2.2.map tw).prod))).reverse.map
          (fun p => (dualLabelled p.1, p.2)) := fun w => by
      simp only [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase_dual]
      rfl
    rw [typedDecoWord, DecoProgram.word_eq_node P i]
    cases hn : P.node i with
    | empty => rfl
    | letter p => rfl
    | cat j k =>
        have hlift : wordPerm T.σ ((decoWordBefore P i j).map lo) =
            wordPerm T.σ (((if j < i then P.word j else []).map Prod.fst).map lo) := by
          unfold decoWordBefore
          split_ifs <;> rfl
        simp only [DecoNode.read, dite_eq_ite]
        rw [hlift, typedDecoWordAt_append, List.map_append, List.map_append, hc, hc]
    | dual j =>
        simp only [DecoNode.read, dite_eq_ite]
        rw [er, hc]
        by_cases hj : j < i
        · simp only [hj, ↓reduceIte]
          rw [← eru, dual_typedDecoWordAt hmate hdual, mul_inv_cancel_left]
        · simp only [hj, ↓reduceIte]
          rfl
    | deco g j =>
        simp only [DecoNode.read, dite_eq_ite]
        rw [typedDecoWordAt_decorate, List.map_map, List.map_map]
        have e₁ : ((fun t => (DecoLetter.erase t, decoTw H tw P t)) ∘ DecoLetter.decorate (typedAddr i l)) =
            (fun p => (p.1, tw g * p.2)) ∘ (fun t => (DecoLetter.erase t, decoTw H tw P t)) := by
          funext t
          simp only [Function.comp_apply, DecoLetter.erase_decorate, decoTw_decorate tw hn l t]
        have e₂ : ((fun u : DecoLetter => (DecoLetter.erase u, (u.2.2.map tw).prod)) ∘ DecoLetter.decorate g) =
            (fun p => (p.1, tw g * p.2)) ∘ (fun u : DecoLetter => (DecoLetter.erase u, (u.2.2.map tw).prod)) := by
          funext u
          simp [DecoLetter.decorate, DecoLetter.erase]
        rw [e₁, e₂, ← List.map_map, ← List.map_map, hc]

omit [Fintype H] in
/-- **The letter `k` of a typed decorated word**: the letter typed at the permutation of the letters before it times the
lift, with its label and decorations. -/
theorem getElem_typedDecoWordAt : ∀ (w : DecoWord) (l : H) (k : ℕ) (hk : k < w.length),
    (typedDecoWordAt T lo tl w l)[k]'(by rw [length_typedDecoWordAt]; exact hk) =
      (tl w[k].1 (wordPerm T.σ (((w.take k).map Prod.fst).map lo) * l), w[k].2)
  | [], _, _, hk => absurd hk (by simp)
  | t :: w, l, 0, _ => by simp [typedDecoWordAt_cons]
  | t :: w, l, k + 1, hk => by
      have hk' : k < w.length := by simpa using hk
      simp only [typedDecoWordAt_cons, List.getElem_cons_succ]
      rw [getElem_typedDecoWordAt w _ k hk']
      simp only [List.take_succ_cons, List.map_cons, wordPerm_cons, mul_assoc]

variable (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)

/-- The condition of a typed letter: the member `m` and the decorations of the letter carry the sort of the start
reader of its label to the sort of the letter. -/
abbrev TypedAtStart (m : H) (p : (Letter × (ℕ × ℕ)) × H) : Prop :=
  RT.letterSort (T.lo ((st p.1.2).1 * (m * p.2)⁻¹) (st p.1.2).2) = RT.letterSort (loT p.1.1)

/-- **A node is typed at a lift times a member exactly when every letter of its typed decorated word is typed**, the
decorations read through the untyped word of the node. -/
theorem typesNode_iff_typedLetters
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (P : DecoProgram) (i : ℕ) (l m : H) :
    TypesNode T lo st tw P i (l * m) ↔ ∀ u ∈ typedDecoWordAt T lo tl (P.word i) l,
      TypedAtStart (T := T) (loT := loT) st m (DecoLetter.erase u, (u.2.2.map tw).prod) := by
  have hmap := map_decoTw_typedDecoWord (T := T) (lo := lo) (tl := tl) hmate hdual tw P i l
  have key : (∀ t ∈ typedDecoWord T lo tl P i l,
      TypedAtStart (T := T) (loT := loT) st m (DecoLetter.erase t, decoTw H tw P t)) ↔
      ∀ u ∈ typedDecoWordAt T lo tl (P.word i) l,
        TypedAtStart (T := T) (loT := loT) st m (DecoLetter.erase u, (u.2.2.map tw).prod) := by
    have e1 := List.forall_mem_map (l := typedDecoWord T lo tl P i l)
      (f := fun t => (DecoLetter.erase t, decoTw H tw P t)) (P := TypedAtStart (T := T) (loT := loT) st m)
    have e2 := List.forall_mem_map (l := typedDecoWordAt T lo tl (P.word i) l)
      (f := fun u => (DecoLetter.erase u, (u.2.2.map tw).prod)) (P := TypedAtStart (T := T) (loT := loT) st m)
    rw [← e1, ← e2, hmap]
  rw [← key]
  constructor
  · intro h t ht
    exact typesNode_letters st tw hsortR hlo hsd P i l m h t ht
  · intro h
    exact typesNode_of_letters st tw hsortR hlo hsd P i l m h

/-- **A port is typed at a lift times a member exactly when every letter of the typed decorated word of the port at the
lift is typed.** -/
theorem typesPort_iff_typedLetters
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (P : DecoProgram) (j : ℕ) (b : Bool) (l m : H) :
    TypesPort T lo st tw P (j, b) (l * m) ↔ ∀ u ∈ typedDecoWordAt T lo tl (decoWordAt P j b) l,
      TypedAtStart (T := T) (loT := loT) st m (DecoLetter.erase u, (u.2.2.map tw).prod) := by
  cases b
  · set W := wordPerm T.σ (((P.word j).map Prod.fst).map lo) with hW
    have hport : TypesPort T lo st tw P (j, false) (l * m) ↔ TypesNode T lo st tw P j ((W⁻¹ * l) * m) := by
      simp only [TypesPort, Bool.false_eq_true, ↓reduceIte, hW, mul_assoc]
    have hword : typedDecoWordAt T lo tl (decoWordAt P j false) l =
        (typedDecoWordAt T lo tl (P.word j) (W⁻¹ * l)).reverse.map DecoLetter.dual := by
      rw [dual_typedDecoWordAt hmate hdual, ← hW, mul_inv_cancel_left]
      rfl
    rw [hport, typesNode_iff_typedLetters st tw hsortR hlo hdual hsd hmate P j (W⁻¹ * l) m, hword]
    simp only [List.mem_map, List.mem_reverse, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun u _ => ?_
    have e3 : (DecoLetter.dual u).2.2 = u.2.2 := rfl
    have e4 : (DecoLetter.dual u).2.1 = u.2.1 := rfl
    have e5 : (DecoLetter.dual u).1 = dualLetter u.1 := rfl
    simp only [TypedAtStart, DecoLetter.erase, e3, e4, e5, hsd]
  · simp only [TypesPort, ↓reduceIte]
    exact typesNode_iff_typedLetters st tw hsortR hlo hdual hsd hmate P j l m

/-- **A port is typed at a lift times a member exactly when the member and the decorations of every letter of the port
put the letter at its lift** (Lemma 14.23 read on sorts, Lemma 14.37): the lift of the letter `k` is the
permutation of the letters before it times the lift of the port. -/
theorem typesPort_iff_putsAtLift
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (P : DecoProgram) (j : ℕ) (b : Bool) (l m : H) :
    TypesPort T lo st tw P (j, b) (l * m) ↔
      ∀ k (hk : k < (decoWordAt P j b).length),
        PutsAtLift T lo st ((decoWordAt P j b)[k]).1 ((decoWordAt P j b)[k]).2.1
          (m * (((decoWordAt P j b)[k]).2.2.map tw).prod)
          (wordPerm T.σ (((decoWordAt P j b).take k).map (lo ∘ Prod.fst)) * l) := by
  rw [typesPort_iff_typedLetters (tl := tl) (loT := loT) st tw hsortR hlo hdual hsd hmate P j b l m]
  set w := decoWordAt P j b
  rw [List.forall_mem_iff_getElem]
  simp only [length_typedDecoWordAt]
  refine forall₂_congr fun k hk => ?_
  rw [getElem_typedDecoWordAt w l k hk]
  simp only [TypedAtStart, DecoLetter.erase, PutsAtLift, hlo, List.map_map]

end Letters

/-! ## The value word as decorated nodes, on decorated letters -/

section Sym

/-- The decorated letter of a unit node of the value word. -/
def unitSym : ℕ → DecoLetter := fun _ => ((0, false), (0, 0), [])

/-- **A function of the cut graph in normal form on decorated letters**: its group word put outside the decorations of
the letter, the letter toggled when flagged, or the constant letter with its start under its group word. -/
def CutNF.sym : CutNF → DecoLetter → DecoLetter
  | .act t g, d => DecoLetter.decorate g (if t then DecoLetter.dual d else d)
  | .cst a s g, _ => DecoLetter.decorate g (a, s, [])

/-- The function on decorated letters of the normal form at an address of a list (the group word `0` off the list). -/
def nfSym (nfs : List CutNF) (f : ℕ) : DecoLetter → DecoLetter := CutNF.sym (nfs.getD f (.act false 0))

/-- **The invariant of the translation of a prefix of the value word on decorated letters**: the empty node first, one
entry per node with addresses in the program, the decorated words of its two nodes the word of the node over decorated
letters and its dual, and its length. -/
structure TransSym (nfs : List CutNF) (wp : WProg) (st : DecoProgram × List (ℕ × ℕ × ℕ)) : Prop where
  empty : st.1[0]? = some .empty
  len : st.2.length = wp.length
  below : ∀ x ∈ st.2, x.1 < st.1.length ∧ x.2.1 < st.1.length
  word : ∀ i (hi : i < st.2.length), st.1.word st.2[i].1 = WProg.word unitSym (nfSym nfs) wp i ∧
    st.1.word st.2[i].2.1 = (WProg.word unitSym (nfSym nfs) wp i).map DecoLetter.dual ∧
    st.2[i].2.2 = (WProg.word unitSym (nfSym nfs) wp i).length

variable {nfs : List CutNF}

/-- The entry of an address of the value word: that of its node, or the empty node at an address past the
program. -/
theorem TransSym.getD {wp : WProg} {st : DecoProgram × List (ℕ × ℕ × ℕ)} (h : TransSym nfs wp st) (a : ℕ) :
    st.1.word (st.2.getD a (0, 0, 0)).1 = WProg.word unitSym (nfSym nfs) wp a ∧
      st.1.word (st.2.getD a (0, 0, 0)).2.1 = (WProg.word unitSym (nfSym nfs) wp a).map DecoLetter.dual ∧
      (st.2.getD a (0, 0, 0)).2.2 = (WProg.word unitSym (nfSym nfs) wp a).length ∧
      (st.2.getD a (0, 0, 0)).1 < st.1.length ∧ (st.2.getD a (0, 0, 0)).2.1 < st.1.length := by
  have h0len : 0 < st.1.length := (List.getElem?_eq_some_iff.mp h.empty).1
  by_cases ha : a < st.2.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    obtain ⟨w1, w2, w3⟩ := h.word a ha
    exact ⟨w1, w2, w3, (h.below _ (List.getElem_mem ha)).1, (h.below _ (List.getElem_mem ha)).2⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hw : WProg.word unitSym (nfSym nfs) wp a = [] :=
      WProg.word_of_length_le _ _ wp (by rw [← h.len]; omega)
    exact ⟨by rw [word_zero_of_empty h.empty, hw], by rw [word_zero_of_empty h.empty, hw]; rfl,
      by rw [hw]; rfl, h0len, h0len⟩

/-- **One step of the translation keeps its invariant on decorated letters.** -/
theorem transSym_step {wp : WProg} {st : DecoProgram × List (ℕ × ℕ × ℕ)} (h : TransSym nfs wp st) (n : WNode) :
    TransSym nfs (wp ++ [n]) (transStep nfs st n) := by
  have h0len : 0 < st.1.length := (List.getElem?_eq_some_iff.mp h.empty).1
  have hw0 := word_zero_of_empty h.empty
  have hext : ∀ (E : DecoProgram) (x : ℕ × ℕ × ℕ), (∃ more, E = st.1 ++ more) → x.1 < E.length →
      x.2.1 < E.length →
      (E.word x.1 = n.read unitSym (nfSym nfs) (WProg.word unitSym (nfSym nfs) wp) ∧
        E.word x.2.1 = (n.read unitSym (nfSym nfs) (WProg.word unitSym (nfSym nfs) wp)).map DecoLetter.dual ∧
        x.2.2 = (n.read unitSym (nfSym nfs) (WProg.word unitSym (nfSym nfs) wp)).length) →
      TransSym nfs (wp ++ [n]) (E, st.2 ++ [x]) := by
    intro E x ⟨more, hE⟩ hx1 hx2 hx
    subst hE
    refine ⟨by rw [List.getElem?_append_left h0len]; exact h.empty, by simp [h.len], fun y hy => ?_,
      fun i hi => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨a1, a2⟩ := h.below y hy
        rw [List.length_append]
        exact ⟨by omega, by omega⟩
      · rw [List.mem_singleton.mp hy]
        exact ⟨hx1, hx2⟩
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < st.2.length
      · have e : (st.2 ++ [x])[i]'(by simp; omega) = st.2[i] := List.getElem_append_left hil
        obtain ⟨w1, w2, w3⟩ := h.word i hil
        have hb := h.below _ (List.getElem_mem hil)
        have hwp : WProg.word unitSym (nfSym nfs) (wp ++ [n]) i = WProg.word unitSym (nfSym nfs) wp i :=
          WProg.word_append _ _ wp [n] (by rw [← h.len]; exact hil)
        simp only [e, hwp]
        rw [DecoProgram.word_append _ _ hb.1, DecoProgram.word_append _ _ hb.2]
        exact ⟨w1, w2, w3⟩
      · have hi' : i = wp.length := by rw [← h.len]; omega
        subst hi'
        have e : (st.2 ++ [x])[wp.length]'(by simp [h.len]) = x := by
          rw [List.getElem_append_right (by rw [h.len])]
          simp [h.len]
        simp only [e]
        rw [WProg.word_push]
        exact hx
  cases n with
  | nil =>
      refine hext st.1 (0, 0, 0) ⟨[], by simp⟩ h0len h0len ?_
      simp [WNode.read, hw0]
  | unit c =>
      refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) ?_
      have e1 : (st.1 ++ [DecoNode.letter ((0, false), (0, 0)), DecoNode.letter ((0, true), (0, 0))]) =
          (st.1 ++ [DecoNode.letter ((0, false), (0, 0))]) ++ [DecoNode.letter ((0, true), (0, 0))] := by simp
      have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.letter ((0, false), (0, 0))]).length := by simp
      simp only
      rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
        (st.1 ++ [DecoNode.letter ((0, false), (0, 0))]).length), DecoProgram.word_push]
      simp [DecoNode.read, WNode.read, unitSym, DecoLetter.dual]
  | cat a b =>
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.getD a
      obtain ⟨b1, b2, b3, b4, b5⟩ := h.getD b
      refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) ?_
      set A := st.2.getD a (0, 0, 0)
      set Bb := st.2.getD b (0, 0, 0)
      have e1 : st.1 ++ [DecoNode.cat A.1 Bb.1, DecoNode.cat A.2.1 Bb.2.1] =
          (st.1 ++ [DecoNode.cat A.1 Bb.1]) ++ [DecoNode.cat A.2.1 Bb.2.1] := by simp
      have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.cat A.1 Bb.1]).length := by simp
      simp only
      rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
        (st.1 ++ [DecoNode.cat A.1 Bb.1]).length), DecoProgram.word_push]
      simp only [DecoNode.read, WNode.read, List.map_append, List.length_append]
      rw [DecoProgram.word_append _ _ a5, DecoProgram.word_append _ _ b5, a1, b1, a2, b2, a3, b3]
      exact ⟨rfl, rfl, rfl⟩
  | rev a =>
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.getD a
      refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) ?_
      set A := st.2.getD a (0, 0, 0)
      have e1 : st.1 ++ [DecoNode.dual A.2.1, DecoNode.dual A.1] =
          (st.1 ++ [DecoNode.dual A.2.1]) ++ [DecoNode.dual A.1] := by simp
      have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.dual A.2.1]).length := by simp
      simp only
      rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
        (st.1 ++ [DecoNode.dual A.2.1]).length), DecoProgram.word_push]
      simp only [DecoNode.read, WNode.read, List.length_reverse]
      rw [DecoProgram.word_append _ _ a4, a1, a2]
      refine ⟨?_, rfl, a3⟩
      rw [List.map_reverse, List.map_map]
      congr 1
      conv_rhs => rw [← List.map_id (WProg.word unitSym (nfSym nfs) wp a)]
      exact List.map_congr_left fun d _ => decoLetter_dual_dual d
  | app f a =>
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.getD a
      rcases hnf : nfs.getD f (.act false 0) with ⟨t, g⟩ | ⟨c, s, g⟩
      · have hst : transStep nfs st (.app f a) =
            (st.1 ++ [.deco g (if t then (st.2.getD a (0, 0, 0)).2.1 else (st.2.getD a (0, 0, 0)).1),
              .deco g (if t then (st.2.getD a (0, 0, 0)).1 else (st.2.getD a (0, 0, 0)).2.1)],
              st.2 ++ [(st.1.length, st.1.length + 1, (st.2.getD a (0, 0, 0)).2.2)]) := by
          simp only [transStep, hnf]
        rw [hst]
        refine hext _ _ ⟨_, rfl⟩ (by simp) (by simp) ?_
        set A := st.2.getD a (0, 0, 0)
        have e1 : st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1), DecoNode.deco g (if t then A.1 else A.2.1)] =
            (st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1)]) ++ [DecoNode.deco g (if t then A.1 else A.2.1)] := by
          simp
        have e2 : st.1.length + 1 = (st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1)]).length := by simp
        have hsym : nfSym nfs f = fun d => DecoLetter.decorate g (if t then DecoLetter.dual d else d) := by
          funext d
          simp only [nfSym, hnf, CutNF.sym]
        simp only
        rw [e1, e2, DecoProgram.word_push, DecoProgram.word_append _ _ (by simp : st.1.length <
          (st.1 ++ [DecoNode.deco g (if t then A.2.1 else A.1)]).length), DecoProgram.word_push]
        simp only [DecoNode.read, WNode.read, List.length_map, hsym]
        cases t
        · simp only [Bool.false_eq_true, ↓reduceIte] at *
          rw [DecoProgram.word_append _ _ a5, a1, a2]
          refine ⟨rfl, ?_, a3⟩
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun d _ => rfl
        · simp only [↓reduceIte] at *
          rw [DecoProgram.word_append _ _ a4, a2, a1]
          refine ⟨?_, ?_, a3⟩
          · rw [List.map_map]
            rfl
          · rw [List.map_map]
            refine List.map_congr_left fun d _ => ?_
            simp only [Function.comp_apply]
            rw [show DecoLetter.dual (DecoLetter.decorate g (DecoLetter.dual d)) =
              DecoLetter.decorate g (DecoLetter.dual (DecoLetter.dual d)) from rfl, decoLetter_dual_dual]
      · have hst : transStep nfs st (.app f a) =
            ((constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
                (st.2.getD a (0, 0, 0)).2.2).1,
              st.2 ++ [((constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).2,
                (constCopies (constCopies st.1 c s g (st.2.getD a (0, 0, 0)).2.2).1 (dualLetter c) s g
                  (st.2.getD a (0, 0, 0)).2.2).2, (st.2.getD a (0, 0, 0)).2.2)]) := by
          simp only [transStep, hnf]
        rw [hst]
        set A := st.2.getD a (0, 0, 0) with hA
        obtain ⟨⟨m₁, hm₁⟩, hl₁, hw₁⟩ := constCopies_spec hw0 h0len c s g A.2.2
        set E₁ := (constCopies st.1 c s g A.2.2).1
        have hE₁0 : E₁.word 0 = [] := by rw [hm₁, DecoProgram.word_append _ _ h0len]; exact hw0
        have hE₁len : 0 < E₁.length := by rw [hm₁, List.length_append]; omega
        obtain ⟨⟨m₂, hm₂⟩, hl₂, hw₂⟩ := constCopies_spec hE₁0 hE₁len (dualLetter c) s g A.2.2
        refine hext _ _ ⟨m₁ ++ m₂, by rw [hm₂, hm₁, List.append_assoc]⟩
          (by simp only; rw [hm₂, List.length_append]; omega) hl₂ ?_
        have hsym : nfSym nfs f = fun _ => DecoLetter.decorate g (c, s, []) := by
          funext d
          simp only [nfSym, hnf, CutNF.sym]
        simp only
        rw [hm₂, DecoProgram.word_append _ _ hl₁, ← hm₂, hw₁, hw₂]
        simp only [WNode.read, hsym, List.length_map]
        refine ⟨?_, ?_, a3⟩
        · rw [a3, List.map_const']
        · rw [a3, List.map_const', List.map_replicate]
          rfl

/-- **The value word as decorated nodes on decorated letters**: at every node of the value word, the decorated word of
its first node is its word over decorated letters, that of its second node the dual word, and its length is
recorded. -/
theorem translate_sym (wp : WProg) : TransSym nfs wp (translate nfs wp) := by
  have h0 : TransSym nfs [] (([DecoNode.empty], []) : DecoProgram × List (ℕ × ℕ × ℕ)) :=
    ⟨rfl, rfl, fun x hx => absurd hx List.not_mem_nil, fun i hi => absurd hi (by simp)⟩
  suffices ∀ (ns pre : WProg) (st : DecoProgram × List (ℕ × ℕ × ℕ)), TransSym nfs pre st →
      TransSym nfs (pre ++ ns) (ns.foldl (transStep nfs) st) by
    unfold translate
    simpa only [List.nil_append] using this wp [] _ h0
  intro ns
  induction ns with
  | nil => intro pre st h; simpa only [List.append_nil, List.foldl_nil] using h
  | cons n rest ih =>
      intro pre st h
      have := ih (pre ++ [n]) (transStep nfs st n) (transSym_step h n)
      rw [List.foldl_cons, show pre ++ n :: rest = pre ++ [n] ++ rest by simp]
      exact this

end Sym

/-! ## The nodes of the runs -/

section Runs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (c : CutReads R)

namespace CutReads

/-- The translation of the value word of the output on decorated letters. -/
theorem trans_sym : TransSym c.nf.2 c.sliced.1 c.trans := translate_sym c.sliced.1

/-- **The node of the values on decorated letters**: its decorated word is the word of the root over decorated
letters. -/
theorem word_rootNode_sym (hroot : c.root < c.wp.length) :
    c.trans.1.word c.rootNode = WProg.word unitSym (nfSym c.nf.2) c.wp c.root := by
  obtain ⟨⟨e, he⟩, -, -⟩ := c.sliced_spec hroot
  have h := (c.trans_sym.getD c.root).1
  rw [he, WProg.word_append _ _ _ _ hroot] at h
  exact h

/-- **The slice of a run on decorated letters**: its two nodes read the slice of the decorated word of the node of the
values and its dual. -/
theorem runEntry_sym (hroot : c.root < c.wp.length) {k : ℕ × ℕ} (hk : k ∈ c.runKeys) :
    c.trans.1.word (c.runEntry k).1 = ((c.trans.1.word c.rootNode).drop k.1).take k.2 ∧
      c.trans.1.word (c.runEntry k).2.1 = (((c.trans.1.word c.rootNode).drop k.1).take k.2).map DecoLetter.dual := by
  obtain ⟨hidx, hget⟩ := getD_idxOf_of_mem hk (0, 0)
  obtain ⟨-, -, hw⟩ := c.sliced_spec hroot
  obtain ⟨-, hword⟩ := hw _ hidx
  have hs : WProg.word unitSym (nfSym c.nf.2) c.sliced.1 (c.sliced.2.getD (c.runKeys.idxOf k) 0) =
      ((c.trans.1.word c.rootNode).drop k.1).take k.2 := by
    rw [hword, hget, c.word_rootNode_sym hroot]
  obtain ⟨h1, h2, -, -, -⟩ := c.trans_sym.getD (c.sliced.2.getD (c.runKeys.idxOf k) 0)
  rw [hs] at h1 h2
  exact ⟨h1, h2⟩

/-- **The decorated word of a run** read in its orientation: the slice of the decorated word of the node of the values,
reversed when the run is reversed, its letters dualized when flagged. -/
def runDecoWord (s n : ℕ) (rev dual : Bool) : DecoWord :=
  (if rev then (((c.trans.1.word c.rootNode).drop s).take n).reverse
    else ((c.trans.1.word c.rootNode).drop s).take n).map fun t => (if dual then dualLetter t.1 else t.1, t.2)

/-- **The node of a run reads the decorated word of the run** in the orientation of the reference of its segment. -/
theorem decoWordAt_runNode (hroot : c.root < c.wp.length) {s n : ℕ} (hk : (s, n) ∈ c.runKeys) (rev dual : Bool) :
    decoWordAt c.trans.1 (runNode (c.runEntry (s, n)).1 (c.runEntry (s, n)).2.1 rev dual) (!rev) =
      c.runDecoWord s n rev dual := by
  obtain ⟨h1, h2⟩ := c.runEntry_sym hroot hk
  have hd : (fun t : DecoLetter => ((dualLetter t.1, t.2) : DecoLetter)) = DecoLetter.dual := rfl
  have hid : (fun t : DecoLetter => ((t.1, t.2) : DecoLetter)) = id := rfl
  cases rev <;> cases dual <;>
    simp only [runNode, decoWordAt, runDecoWord, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h1, h2, hd, hid, List.map_id, List.map_reverse, List.map_map]
  have hdd : (DecoLetter.dual ∘ DecoLetter.dual) = id := funext decoLetter_dual_dual
  rw [hdd, List.map_id]

/-- The runs read at the keys and at the inputs have their slices among the slices of the runs. -/
theorem mem_runKeys_of_run {s n : ℕ} {rev dual : Bool} {g : AccTerm} (hg : ReadSeg.run s n rev dual g ∈ c.segs) :
    (s, n) ∈ c.runKeys := by
  unfold runKeys
  rw [List.mem_dedup, List.mem_filterMap]
  exact ⟨_, hg, rfl⟩

end CutReads

end Runs

end CutGraph

end SymPlGH.Record.Direct
