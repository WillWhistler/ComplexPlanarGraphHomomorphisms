module

public import SymPlGH.Even.Direct.CompactProgFacts
public import SymPlGH.Even.Direct.LabelNodeLetters

/-!
# The letters of the labels in the compressed decorated program

Lemma 14.34 (every letter carries the start variable of its strand; a strand meeting no port starts
fresh), Lemma 14.23 (the strings are stored by reference: each segment references a ribbon interval
forward or in reversed dual order, or starts a fresh letter).

The letter of a label in a decorated program is read off the name of the letter of the first letter node carrying the
label (`nodeLetterAt`, `labelNodeLetter`). The compiled decorated replay of a state and the compressed program written
from a straight-line program of the keys give the same name at every label (`compact_findSome_label`, at the route
`routeCompact_findSome_label`):

* both extend the ribbon program, so they agree at the labels the ribbon program carries;
* the cuts, the concatenations, the duals and the empty words written after the ribbon program add no letter node
  (`lettersWithin_cutStarts`, `lettersWithin_transNodes`, `lettersWithin_portCat`); the letter nodes of the compiled
  decorated replay beyond the ribbons are the copies of the letters of the recipe words (`derivedChains_letter`), and
  those of the compressed program are the pointwise duals of the ribbon program and the fresh letters of the intervals
  of copies of first letters of strands with their duals (`compactDeco_letter`);
* a letter keyed to a port place carries the label of the port place, which the ribbon program carries; so at a label
  the ribbon program does not carry, every letter node of either program is keyed to the copy of a letter of an
  interval of copies, the label is the fresh label of that copy, and the name of the letter node is the name of the
  copy (`derived_letter_fresh`, `compact_letter_fresh`). The decorated replay copies the leaves of the drawing's word
  program and the compressed program writes the letters as read, so the orientations of the two first letter nodes of
  such a label can differ; their names agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Programs adding no letter node -/

/-- **The letter nodes of a program lie among those of another.** -/
def LettersWithin (ps qs : DecoProgram) : Prop :=
  ∀ t : Letter × StrandStart, DecoNode.letter t ∈ qs → DecoNode.letter t ∈ ps

/-- The letters of a program lie within themselves. -/
theorem LettersWithin.refl (ps : DecoProgram) : LettersWithin ps ps := fun _ h => h

/-- Containment of the letters is transitive. -/
theorem LettersWithin.trans {ps qs rs : DecoProgram} (h : LettersWithin ps qs) (h' : LettersWithin qs rs) :
    LettersWithin ps rs := fun t ht => h t (h' t ht)

/-- A node other than a letter adds no letter node. -/
theorem lettersWithin_push {ps qs : DecoProgram} (h : LettersWithin ps qs) {n : DecoNode} (hn : ∀ t, n ≠ .letter t) :
    LettersWithin ps (DecoProgram.push qs n).1 := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  · exact absurd (List.mem_singleton.mp ht).symm (hn t)

/-- **A cut adds no letter node** (Lemma 14.23: a cut descends one path of the current program and writes
the two pieces at each node of it). -/
theorem lettersWithin_piece (ps : DecoProgram) : ∀ (i k : ℕ) (front : Bool),
    LettersWithin ps (DecoProgram.piece ps i k front).1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  have refl := LettersWithin.refl ps
  have pushEmpty : LettersWithin ps (DecoProgram.push ps .empty).1 :=
    lettersWithin_push refl (fun _ e => DecoNode.noConfusion e)
  rw [DecoProgram.piece]
  generalize ps.node i = n
  split_ifs
  · exact refl
  · exact refl
  · exact pushEmpty
  all_goals
    cases n <;> (try dsimp only) <;> (try split_ifs) <;> first
      | exact refl
      | exact pushEmpty
      | exact ih _ (by assumption) _ _
      | exact lettersWithin_push (ih _ (by assumption) _ _) (fun _ e => DecoNode.noConfusion e)

/-- **The cuts at a strand start add no letter node.** -/
theorem lettersWithin_cutStart (z : ℕ) (ps : DecoProgram) (A k : ℕ) : LettersWithin ps (cutStart z ps A k).1 := by
  have hc : ∀ (qs : DecoProgram) (a : ℕ), LettersWithin qs (DecoProgram.pushCopy qs z a).1 := fun qs _ =>
    lettersWithin_push (LettersWithin.refl qs) (fun _ e => DecoNode.noConfusion e)
  unfold cutStart
  exact (lettersWithin_piece ps A k true).trans ((hc _ _).trans ((lettersWithin_piece _ A (k + 1) false).trans
    ((hc _ _).trans ((lettersWithin_piece _ A (k + 1) true).trans ((lettersWithin_piece _ _ k false).trans
      (hc _ _))))))

/-- **The cuts at the strand starts add no letter node.** -/
theorem lettersWithin_cutStarts (z : ℕ) (addr : ℕ → ℕ) : ∀ (ps : DecoProgram) (sts : List StrandStart),
    LettersWithin ps (cutStarts z addr ps sts).1
  | ps, [] => LettersWithin.refl ps
  | ps, s :: rest => (lettersWithin_cutStart z ps (addr s.1) s.2).trans (lettersWithin_cutStarts z addr _ rest)

/-- **The compilation of a program adds no letter node**: the empty word and the cuts at the representative starts. -/
theorem lettersWithin_compressDeco (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
    (p : MacroState) : LettersWithin (progOf p) (compressDeco progOf addrOf p) :=
  (lettersWithin_push (LettersWithin.refl (progOf p)) (fun _ e => DecoNode.noConfusion e) :
    LettersWithin (progOf p) (progOf p ++ [DecoNode.empty])).trans (lettersWithin_cutStarts _ _ _ _)

/-- The cuts of the circles add no letter node to the written recipe words of the decorated replay. -/
theorem lettersWithin_derivedProg (dd : MacroState → RecipeDatum) (p : MacroState) :
    LettersWithin (derivedChains p (dd p)).1 (derivedProg dd p) :=
  lettersWithin_cutStarts _ _ _ _

/-- The cuts of the circles add no letter node to the written recipe words of the compressed program. -/
theorem lettersWithin_compactProg1 (C : CState) (cuts : List (ℕ × ℕ)) : LettersWithin C.1 (compactProg1 C cuts) :=
  lettersWithin_cutStarts _ _ _ _

/-- **The images of the nodes of a straight-line program add no letter node.** -/
theorem lettersWithin_transNodes (src : ℕ × ℕ × ℕ × ℕ) (Q : DecoProgram) (ns : List KNode) :
    LettersWithin Q (transNodes src Q ns).1 := by
  induction ns using List.reverseRecOn with
  | nil => exact LettersWithin.refl Q
  | append_singleton ns n ih =>
    rw [transNodes_append_singleton]
    generalize transNodes src Q ns = st at ih
    cases n with
    | ports b => exact ih
    | reps b => exact ih
    | sub u k m => exact ih.trans ((lettersWithin_piece _ _ _ _).trans (lettersWithin_piece _ _ _ _))
    | cat u v => exact ih.trans (lettersWithin_push (LettersWithin.refl _) (fun _ e => DecoNode.noConfusion e))
    | dual u => exact ih.trans (lettersWithin_push (LettersWithin.refl _) (fun _ e => DecoNode.noConfusion e))
    | empty => exact ih

/-- **The port words of a list of ports add no letter node.** -/
theorem lettersWithin_portCat (wa : ℕ → ℕ) (z : ℕ) : ∀ (qs : List (ℕ × Bool)) (ps : DecoProgram),
    LettersWithin ps (portCat wa z ps qs).1
  | [], ps => LettersWithin.refl ps
  | q :: qs, ps => by
      have ha : LettersWithin ps (if q.2 then DecoProgram.push ps (.dual (wa q.1)) else (ps, wa q.1)).1 := by
        split
        · exact lettersWithin_push (LettersWithin.refl ps) (fun _ e => DecoNode.noConfusion e)
        · exact LettersWithin.refl ps
      exact (ha.trans (lettersWithin_portCat wa z qs _)).trans
        (lettersWithin_push (LettersWithin.refl _) (fun _ e => DecoNode.noConfusion e))

/-! ## The letter nodes of the sources -/

/-- **Letters written one by one add exactly their letter nodes.** -/
theorem letter_mem_pushLetters : ∀ (ls : List (Letter × StrandStart)) (ps : DecoProgram) (z : ℕ)
    (t : Letter × StrandStart), DecoNode.letter t ∈ (pushLetters ps z ls).1 ↔ DecoNode.letter t ∈ ps ∨ t ∈ ls
  | [], ps, z, t => by simp [pushLetters]
  | u :: ls, ps, z, t => by
      have hcons : pushLetters ps z (u :: ls) = pushLetters (DecoProgram.push (DecoProgram.push ps (.letter u)).1
          (.cat z (DecoProgram.push ps (.letter u)).2)).1 (DecoProgram.push (DecoProgram.push ps (.letter u)).1
            (.cat z (DecoProgram.push ps (.letter u)).2)).2 ls := rfl
      rw [hcons, letter_mem_pushLetters ls]
      simp [DecoProgram.push, or_assoc]

/-- Letters written one by one extend the program. -/
theorem ext_pushLetters : ∀ (ls : List (Letter × StrandStart)) (ps : DecoProgram) (z : ℕ),
    Ext ps (pushLetters ps z ls).1
  | [], ps, _ => Ext.refl ps
  | u :: ls, ps, _ => ((ext_push ps (.letter u)).trans (ext_push _ _)).trans (ext_pushLetters ls _ _)

/-- **A letter node of a program followed by its pointwise-flipped copy** is a letter node of the program or the dual
of one. -/
theorem letter_mem_withFlip {ps : DecoProgram} {t : Letter × StrandStart} (h : DecoNode.letter t ∈ withFlip ps) :
    DecoNode.letter t ∈ ps ∨ ∃ t', DecoNode.letter t' ∈ ps ∧ t = dualLabelled t' := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · obtain ⟨n, hn, hne⟩ := List.mem_map.mp h
    rcases n with _ | t' | ⟨l, r⟩ | x | ⟨g, x⟩
    · simp [flipNode] at hne
    · simp only [flipNode, DecoNode.letter.injEq] at hne
      exact Or.inr ⟨t', hn, hne.symm⟩
    · simp [flipNode] at hne
    · simp [flipNode] at hne
    · simp [flipNode] at hne

/-- **The letter nodes of the sources**: those of the ribbon program and their duals, the fresh letters of the
intervals of copies and their duals. -/
theorem letter_mem_slpSources (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) {t : Letter × StrandStart}
    (h : DecoNode.letter t ∈ (slpSources p reps).1) :
    DecoNode.letter t ∈ ribbonProgram p ∨ (∃ t', DecoNode.letter t' ∈ ribbonProgram p ∧ t = dualLabelled t') ∨
      t ∈ repFresh p reps ∨ t ∈ (repFresh p reps).map dualLabelled := by
  have hs : (slpSources p reps).1 = (pushLetters (pushLetters (portCat (fun e => (ribbonProgram p).length +
      wrapperAddr p e) 0 (portCat (wrapperAddr p) 0 (withFlip (ribbonProgram p)) (allPorts p)).1 (allPorts p)).1 0
        (repFresh p reps)).1 0 ((repFresh p reps).map dualLabelled)).1 := rfl
  rw [hs, letter_mem_pushLetters, letter_mem_pushLetters] at h
  rcases h with (h | h) | h
  · have h' := ((lettersWithin_portCat (wrapperAddr p) 0 (allPorts p) (withFlip (ribbonProgram p))).trans
      (lettersWithin_portCat _ 0 (allPorts p) _)) t h
    rcases letter_mem_withFlip h' with h'' | h''
    · exact Or.inl h''
    · exact Or.inr (Or.inl h'')
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The letter nodes of the compressed program**: those of the ribbon program and their duals, the fresh letters of
the intervals of copies of the straight-line program and their duals. -/
theorem compactDeco_letter (p : MacroState) (S : KeySLP) (cuts : List (ℕ × ℕ)) {t : Letter × StrandStart}
    (h : DecoNode.letter t ∈ compactDeco p (slpChains p S) cuts) :
    DecoNode.letter t ∈ ribbonProgram p ∨ (∃ t', DecoNode.letter t' ∈ ribbonProgram p ∧ t = dualLabelled t') ∨
      t ∈ repFresh p S.2.1 ∨ t ∈ (repFresh p S.2.1).map dualLabelled := by
  have hw : LettersWithin (slpSources p S.2.1).1 (compactDeco p (slpChains p S) cuts) :=
    (lettersWithin_transNodes _ _ _).trans ((lettersWithin_compactProg1 (slpChains p S) cuts).trans
      (lettersWithin_compressDeco (fun _ => compactProg1 (slpChains p S) cuts) wrapperAddr p))
  exact letter_mem_slpSources p S.2.1 (hw t h)

/-- **The fresh letters of the intervals of copies are letter nodes of the compressed program.** -/
theorem fresh_mem_compactDeco (p : MacroState) (S : KeySLP) (cuts : List (ℕ × ℕ)) {t : Letter × StrandStart}
    (ht : t ∈ repFresh p S.2.1) : DecoNode.letter t ∈ compactDeco p (slpChains p S) cuts := by
  have h3 : DecoNode.letter t ∈ (pushLetters (portCat (fun e => (ribbonProgram p).length + wrapperAddr p e) 0
      (portCat (wrapperAddr p) 0 (withFlip (ribbonProgram p)) (allPorts p)).1 (allPorts p)).1 0
        (repFresh p S.2.1)).1 := (letter_mem_pushLetters _ _ _ t).mpr (Or.inr ht)
  have e4 : Ext (pushLetters (portCat (fun e => (ribbonProgram p).length + wrapperAddr p e) 0
      (portCat (wrapperAddr p) 0 (withFlip (ribbonProgram p)) (allPorts p)).1 (allPorts p)).1 0
        (repFresh p S.2.1)).1 (slpSources p S.2.1).1 := ext_pushLetters _ _ _
  obtain ⟨hext, -, hsrc⟩ := slpSources_bounds p S.2.1
  have hQ0 : 0 < (slpSources p S.2.1).1.length := lt_of_lt_of_le (zero_lt_ribbonProgram p) hext.length
  have eT : Ext (slpSources p S.2.1).1 (slpChains p S).1 := (transNodes_bounds hQ0 hsrc S.1).1
  have eC : Ext (slpChains p S).1 (compactDeco p (slpChains p S) cuts) :=
    (ext_compactProg1 _ cuts).trans ((ext_append_empty _).trans
      (ext_compressDeco p (fun _ => compactProg1 (slpChains p S) cuts) wrapperAddr))
  obtain ⟨extra, he⟩ := (e4.trans eT).trans eC
  rw [he]
  exact List.mem_append_left _ h3

/-! ## The letter nodes of the copies of the recipe words -/

/-- **A letter node of the copy of a word is the copy of one of its letters**: it carries the label of a place of the
word and the name of the letter of the word there; or it is a letter node of the program before the copy. -/
theorem copyTree_letter (ws : WordProgram) (a : ℕ) : ∀ (ps : DecoProgram) (labs : List StrandStart),
    labs.length = (ws.word a).length → ∀ t : Letter × StrandStart, DecoNode.letter t ∈ (copyTree ws ps a labs).1 →
      DecoNode.letter t ∈ ps ∨ ∃ i : ℕ, labs[i]? = some t.2 ∧ ((ws.word a)[i]?).map Prod.fst = some t.1.1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs hlen t ht
  have hwa := word_eq_read_getD ws a
  rw [copyTree] at ht
  split at ht
  · rcases List.mem_append.mp ht with h | h
    · exact Or.inl h
    · simp at h
  · rename_i x d hn
    rw [hwa, hn] at hlen ⊢
    simp only [WordNode.read, List.length_singleton] at hlen
    obtain ⟨lab, rfl⟩ : ∃ lab, labs = [lab] := List.length_eq_one_iff.mp hlen
    rcases List.mem_append.mp ht with h | h
    · exact Or.inl h
    · rw [List.mem_singleton, DecoNode.letter.injEq] at h
      subst h
      exact Or.inr ⟨0, rfl, rfl⟩
  · rename_i l r hn
    rw [hwa, hn] at hlen ⊢
    simp only [WordNode.read, List.length_append] at hlen ⊢
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.nil_append, List.append_nil,
        List.length_nil, Nat.zero_add, List.take_zero, List.drop_zero, DecoProgram.push] at hlen ht ⊢
    · rcases List.mem_append.mp ht with ht | ht
      · rcases ih r hr _ (labs.drop (ws.word l).length) (by simp; omega) t ht with h | ⟨i, hi1, hi2⟩
        · rcases ih l hl ps (labs.take (ws.word l).length) (by simp; omega) t h with h | ⟨i, hi1, hi2⟩
          · exact Or.inl h
          · right
            have hil : i < (ws.word l).length := by
              by_contra hc
              rw [List.getElem?_eq_none (by omega)] at hi2
              simp at hi2
            refine ⟨i, ?_, ?_⟩
            · rw [← hi1, List.getElem?_take_of_lt hil]
            · rw [List.getElem?_append_left hil]
              exact hi2
        · right
          refine ⟨(ws.word l).length + i, ?_, ?_⟩
          · rw [← hi1, List.getElem?_drop]
          · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact hi2
      · simp at ht
    · rcases List.mem_append.mp ht with ht | ht
      · rw [List.take_of_length_le (by omega)] at ht
        exact ih l hl ps labs (by omega) t ht
      · simp at ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact ih r hr ps labs hlen t ht
      · simp at ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact Or.inl ht
      · simp at ht
  · rename_i x hn
    rw [hwa, hn] at hlen ⊢
    simp only [WordNode.read, WordNode.dualWord, List.length_map, List.length_reverse] at hlen ⊢
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false, DecoProgram.push] at hlen ht ⊢
    · rcases List.mem_append.mp ht with ht | ht
      · rcases ih x hx ps labs.reverse (by simp; omega) t ht with h | ⟨i, hi1, hi2⟩
        · exact Or.inl h
        · right
          have hi : i < labs.length := by
            by_contra hc
            rw [List.getElem?_eq_none (by simp; omega)] at hi1
            exact absurd hi1 (by simp)
          refine ⟨labs.length - 1 - i, ?_, ?_⟩
          · rw [List.getElem?_reverse hi] at hi1
            exact hi1
          · rw [List.getElem?_map, List.getElem?_reverse (by omega),
              show (ws.word x).length - 1 - (labs.length - 1 - i) = i by omega]
            cases hy : (ws.word x)[i]? with
            | none => rw [hy] at hi2; simp at hi2
            | some y =>
              rw [hy] at hi2
              obtain ⟨y1, y2⟩ := y
              simpa using hi2
      · simp at ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact Or.inl ht
      · simp at ht

/-- **A letter node of the recipe words copied after a program** is a letter node of the program or the copy of a
letter of a copied word, with the label of its place and the name of its letter. -/
theorem copyChains_letter (ws : WordProgram) (labs : ℕ → List StrandStart) :
    ∀ (addrs : List ℕ) (r : DecoProgram × (ℕ → ℕ)), (∀ w ∈ addrs, (labs w).length = (ws.word w).length) →
      ∀ t : Letter × StrandStart, DecoNode.letter t ∈ (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w);
        (q.1, Function.update r.2 w q.2)) r).1 →
        DecoNode.letter t ∈ r.1 ∨ ∃ w ∈ addrs, ∃ i : ℕ, (labs w)[i]? = some t.2 ∧
          ((ws.word w)[i]?).map Prod.fst = some t.1.1
  | [], _, _, _, ht => Or.inl ht
  | w :: addrs, r, hl, t, ht => by
      rcases copyChains_letter ws labs addrs _ (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw')) t ht with
        h | ⟨w', hw', h⟩
      · rcases copyTree_letter ws w r.1 (labs w) (hl w List.mem_cons_self) t h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨w, List.mem_cons_self, h⟩
      · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', h⟩

/-- **A letter node of the written recipe words of the decorated replay** is a letter node of the ribbon program, or the
copy of a letter of a recipe word: labelled by the node of its segment, with the name of the letter of the drawing. -/
theorem derivedChains_letter (p : MacroState) (d : RecipeDatum) {t : Letter × StrandStart}
    (ht : DecoNode.letter t ∈ (derivedChains p d).1) :
    DecoNode.letter t ∈ ribbonProgram p ∨ ∃ w ∈ recipeAddrs p, ∃ i, i < (p.1.1.word w).length ∧
      t.2 = nodeLabel p (((d.segs w)[i]?.map Prod.fst).getD 0) ∧ ((p.1.1.word w)[i]?).map Prod.fst = some t.1.1 := by
  rcases copyChains_letter p.1.1 (fun w => (recipeLabelled p (d.segs w) w).map Prod.snd) (recipeAddrs p)
      (ribbonProgram p, fun _ => 0) (fun w _ => length_recipeLabels p (d.segs w) w) t ht with
    h | ⟨w, hw, i, hi1, hi2⟩
  · exact Or.inl h
  · right
    have hi : i < (p.1.1.word w).length := by
      have h := (List.getElem?_eq_some_iff.mp hi1).1
      rwa [length_recipeLabels] at h
    refine ⟨w, hw, i, hi, ?_, hi2⟩
    simp only [recipeLabelled, List.map_map, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq, Function.comp_apply, Nat.zero_add] at hi1
    exact hi1.symm

/-! ## The labels of the nodes of the ribbon program -/

/-- **A letter node of the ribbon program labels its address by its own label.** -/
theorem nodeLabel_ribbon_letter {p : MacroState} {c : ℕ} {u : Letter × StrandStart}
    (hu : (ribbonProgram p).node c = .letter u) : nodeLabel p c = u.2 ∧ DecoNode.letter u ∈ ribbonProgram p := by
  have hc : c < (ribbonProgram p).length := DecoProgram.lt_length_of_node_ne (by rw [hu]; exact DecoNode.noConfusion)
  have hmem : DecoNode.letter u ∈ ribbonProgram p := by
    rw [← hu, DecoProgram.node, List.getD_eq_getElem _ _ hc]
    exact List.getElem_mem hc
  refine ⟨?_, hmem⟩
  by_cases hr : c < (realProgram p).length
  · have e : (ribbonProgram p).node c = (realProgram p).node c := DecoProgram.node_append _ _ hr
    unfold nodeLabel
    rw [ite_eq_left hc, ← e, hu]
  · exfalso
    unfold DecoProgram.node ribbonProgram at hu
    rw [List.getD_append_right _ _ _ _ (by omega)] at hu
    unfold ribbonWrappers at hu
    rcases Nat.lt_or_ge (c - (realProgram p).length) p.1.2.1.length with h | h
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map] at hu
      exact DecoNode.noConfusion hu
    · rw [List.getD_eq_default _ _ (by simpa using h)] at hu
      exact DecoNode.noConfusion hu

/-- An address off the ribbon program carries the fresh label of its node. -/
theorem nodeLabel_of_not_lt {p : MacroState} {c : ℕ} (hc : ¬ c < (ribbonProgram p).length) :
    nodeLabel p c = (freshRibbon p, c) := by
  unfold nodeLabel
  rw [ite_eq_right hc]

/-! ## The keys of the letters of the owner recipes -/

section Keys

variable {dd : MacroState → RecipeDatum} {p : MacroState}
  {key : MacroVertex → SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × Bool} {S : KeySLP}

/-- **The node of the key of a letter of an owner recipe** is a letter node of the written recipe words: an address of
the ribbon program, or the copy of a letter of an interval of copies of the straight-line program. -/
theorem key_node_cases (hS : KeySLPOK p key S) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {e : SymPlGH.Record.Direct.Expr} (he : v.1 = .inr e) {w : ℕ} (hw : w ∈ e.addresses) {i : ℕ}
    (hi : i < (p.1.1.word w).length) :
    (∃ x, (derivedChains p (dd p)).1.node (key v e (w, i)).1 = .letter x) ∧
      ((key v e (w, i)).1 < (ribbonProgram p).length ∨ ∃ r ∈ S.2.1, ∃ j, r.2.1 ≤ j ∧ j < r.2.1 + r.2.2 ∧
        ((chainOccs p r.1).getD j (0, false)).1 = (key v e (w, i)).1) := by
  have hk := hS.keys v hv e he w hw
  have hmem : key v e (w, i) ∈ slpWord p S (rootOf S w) := by
    rw [hk]
    exact List.mem_map_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  obtain ⟨l, hl, hkl⟩ := mem_getD_words hmem
  refine slpReadsOf_good (fun c => (∃ x, (derivedChains p (dd p)).1.node c = .letter x) ∧
    (c < (ribbonProgram p).length ∨ ∃ r ∈ S.2.1, ∃ j, r.2.1 ≤ j ∧ j < r.2.1 + r.2.2 ∧
      ((chainOccs p r.1).getD j (0, false)).1 = c)) ?_ ?_ S.1 l hl _ hkl
  · intro k hk
    exact ⟨portKeysOf_good dd p k hk, Or.inl (portKeysOf_lt p k hk)⟩
  · intro k hk
    refine ⟨repKeys_good dd p S.2.1 k hk, Or.inr ?_⟩
    unfold repKeys at hk
    obtain ⟨r, hr, hkr⟩ := List.mem_flatMap.mp hk
    obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp hkr
    simp only [List.length_take, List.length_drop] at hm
    refine ⟨r, hr, r.2.1 + m, by omega, by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega), ← hme, List.getElem_take, List.getElem_drop]

/-- **The segment of a letter of an owner recipe lies at the node of its key.** -/
theorem seg_node_key
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {e : SymPlGH.Record.Direct.Expr} (he : v.1 = .inr e) {w : ℕ}
    (hw : w ∈ e.addresses) {i : ℕ} (hi : i < (p.1.1.word w).length) :
    (((dd p).segs w)[i]?.map Prod.fst).getD 0 = (key v e (w, i)).1 := by
  have hpos : (Expr.posWord p.1.1 w)[i]? = some (w, i) := by
    simp [Expr.posWord, List.getElem?_map, List.getElem?_range hi]
  rw [← List.getElem?_map, hF4 v hv e he w hw, List.getElem?_map, hpos]
  rfl

/-- **The decorated letter of the key of a letter of an owner recipe** is the letter of the drawing labelled by the
label of the node of the key, when the recipe words read the letters of their keys (`hF1`) and the segments lie at the
nodes of the keys (`hF4`). -/
theorem keyLetter_key
    (hF1 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      derivedWord dd p w = (Expr.posWord p.1.1 w).map fun x => keyLetter (derivedChains p (dd p)).1 (key v e x))
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {e : SymPlGH.Record.Direct.Expr} (he : v.1 = .inr e) {w : ℕ}
    (hw : w ∈ e.addresses) {i : ℕ} (hi : i < (p.1.1.word w).length) :
    keyLetter (derivedChains p (dd p)).1 (key v e (w, i)) =
      ((p.1.1.word w).getD i (0, false), nodeLabel p (key v e (w, i)).1, []) := by
  have hwr := recipeAddrs_of_owner hv he hw
  have hget := derivedWord_getElem? dd p hwr hi
  rw [hF1 v hv e he w hw, List.getElem?_map] at hget
  have hpos : (Expr.posWord p.1.1 w)[i]? = some (w, i) := by
    simp [Expr.posWord, List.getElem?_map, List.getElem?_range hi]
  rw [hpos, Option.map_some, Option.some.injEq] at hget
  rw [hget, seg_node_key hF4 hv he hw hi]

/-- **The letter node at the key of a letter of an owner recipe** has the name of the letter of the drawing there and
labels its address. -/
theorem name_of_key
    (hF1 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      derivedWord dd p w = (Expr.posWord p.1.1 w).map fun x => keyLetter (derivedChains p (dd p)).1 (key v e x))
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {e : SymPlGH.Record.Direct.Expr} (he : v.1 = .inr e) {w : ℕ}
    (hw : w ∈ e.addresses) {i : ℕ} (hi : i < (p.1.1.word w).length) {u : Letter × StrandStart}
    (hu : (derivedChains p (dd p)).1.node (key v e (w, i)).1 = .letter u) :
    ((p.1.1.word w).getD i (0, false)).1 = u.1.1 ∧ u.2 = nodeLabel p (key v e (w, i)).1 := by
  have h := keyLetter_key hF1 hF4 hv he hw hi
  unfold keyLetter orientedLetter at h
  rw [hu] at h
  cases hb : (key v e (w, i)).2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
  · exact ⟨by rw [← h.1], h.2.1⟩
  · exact ⟨by rw [← h.1], h.2.1⟩

/-- The name of the letter of a letter node (`0` at any other node). -/
def nodeName (P : DecoProgram) (c : ℕ) : ℕ :=
  match P.node c with
  | .letter u => u.1.1
  | _ => 0

variable (hS : KeySLPOK p key S)
  (hF1 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
    derivedWord dd p w = (Expr.posWord p.1.1 w).map fun x => keyLetter (derivedChains p (dd p)).1 (key v e x))
  (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
    ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
include hS hF1 hF4

/-- **A letter node of the compiled decorated replay at a label the ribbon program does not carry** is keyed to the copy
of a letter of an interval of copies: the label is the fresh label of that copy, off the ribbons, the copy is a letter
node with the label, and the name of the letter node is the name of the copy. -/
theorem derived_letter_fresh {lab : ℕ × ℕ} (hR : ∀ u, DecoNode.letter u ∈ ribbonProgram p → u.2 ≠ lab)
    {t : Letter × StrandStart} (ht : DecoNode.letter t ∈ compressDeco (derivedProg dd) wrapperAddr p)
    (htl : t.2 = lab) :
    ∃ u, (derivedChains p (dd p)).1.node lab.2 = .letter u ∧ u.2 = lab ∧ t.1.1 = u.1.1 ∧
      ¬ lab.2 < (ribbonProgram p).length ∧ lab = (freshRibbon p, lab.2) ∧
        ∃ r ∈ S.2.1, ∃ j, r.2.1 ≤ j ∧ j < r.2.1 + r.2.2 ∧ ((chainOccs p r.1).getD j (0, false)).1 = lab.2 := by
  have hDC : DecoNode.letter t ∈ (derivedChains p (dd p)).1 :=
    (lettersWithin_derivedProg dd p).trans (lettersWithin_compressDeco (derivedProg dd) wrapperAddr p) t ht
  rcases derivedChains_letter p (dd p) hDC with hRt | ⟨w, hw, i, hi, hlab, hname⟩
  · exact absurd htl (hR t hRt)
  obtain ⟨v, hv, e, he, hwe⟩ := mem_recipeAddrs hw
  obtain ⟨⟨u, hu⟩, hcases⟩ := key_node_cases (dd := dd) hS hv he hwe hi
  obtain ⟨hn, hul⟩ := name_of_key hF1 hF4 hv he hwe hi hu
  rw [seg_node_key hF4 hv he hwe hi] at hlab
  have hcR : ¬ (key v e (w, i)).1 < (ribbonProgram p).length := by
    intro hlt
    have hRu : (ribbonProgram p).node (key v e (w, i)).1 = .letter u := by
      rw [← ext_node (chainsInv_derived p (dd p)).ext hlt]
      exact hu
    obtain ⟨hl', hmem⟩ := nodeLabel_ribbon_letter hRu
    exact hR u hmem (by rw [← hl', ← hlab, htl])
  have hlab' : lab = (freshRibbon p, (key v e (w, i)).1) := by
    rw [← htl, hlab, nodeLabel_of_not_lt hcR]
  have hc2 : lab.2 = (key v e (w, i)).1 := by rw [hlab']
  rcases hcases with hlt | hrep
  · exact absurd hlt hcR
  refine ⟨u, by rw [hc2]; exact hu, by rw [hul, nodeLabel_of_not_lt hcR, hlab'], ?_, by rw [hc2]; exact hcR,
    by rw [hc2]; exact hlab', by rw [hc2]; exact hrep⟩
  rw [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hname
  rw [← hname, ← hn, List.getD_eq_getElem _ _ hi]

/-- **A letter node of the compressed program at a label the ribbon program does not carry** is a fresh letter of an
interval of copies or its dual: the node of the label is a letter node of the written recipe words with the label, and
the name of the letter node is its name. -/
theorem compact_letter_fresh (cuts : List (ℕ × ℕ)) {lab : ℕ × ℕ}
    (hR : ∀ u, DecoNode.letter u ∈ ribbonProgram p → u.2 ≠ lab) {t : Letter × StrandStart}
    (ht : DecoNode.letter t ∈ compactDeco p (slpChains p S) cuts) (htl : t.2 = lab) :
    ∃ u, (derivedChains p (dd p)).1.node lab.2 = .letter u ∧ u.2 = lab ∧ t.1.1 = u.1.1 := by
  have hfresh : ∀ t' ∈ repFresh p S.2.1, t'.2 = lab →
      ∃ u, (derivedChains p (dd p)).1.node lab.2 = .letter u ∧ u.2 = lab ∧ t'.1.1 = u.1.1 := by
    intro t' ht' htl'
    unfold repFresh at ht'
    obtain ⟨r, hr, hr'⟩ := List.mem_flatMap.mp ht'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr'
    rw [List.mem_range] at hj
    obtain ⟨v, hv, e, he, hwe, hle, hk⟩ := hS.reps r hr
    have hi : r.2.1 + j < (p.1.1.word r.1).length := by omega
    have hkey := hk (r.2.1 + j) (by omega) (by omega)
    obtain ⟨⟨u, hu⟩, -⟩ := key_node_cases (dd := dd) hS hv he hwe hi
    obtain ⟨hn, hul⟩ := name_of_key hF1 hF4 hv he hwe hi hu
    have hlab : nodeLabel p (key v e (r.1, r.2.1 + j)).1 = lab := by rw [hkey]; exact htl'
    have hcR : ¬ (key v e (r.1, r.2.1 + j)).1 < (ribbonProgram p).length := by
      intro hlt
      have hRu : (ribbonProgram p).node (key v e (r.1, r.2.1 + j)).1 = .letter u := by
        rw [← ext_node (chainsInv_derived p (dd p)).ext hlt]
        exact hu
      obtain ⟨hl', hmem⟩ := nodeLabel_ribbon_letter hRu
      exact hR u hmem (by rw [← hl', hlab])
    have hc2 : lab.2 = (key v e (r.1, r.2.1 + j)).1 := by rw [← hlab, nodeLabel_of_not_lt hcR]
    exact ⟨u, by rw [hc2]; exact hu, by rw [hul, hlab], hn⟩
  rcases compactDeco_letter p S cuts ht with h | ⟨t', ht', rfl⟩ | h | h
  · exact absurd htl (hR t h)
  · exact absurd htl (hR t' ht')
  · exact hfresh t h htl
  · obtain ⟨t'', ht'', rfl⟩ := List.mem_map.mp h
    exact hfresh t'' ht'' htl

end Keys

/-! ## The first letter of every label -/

/-- A search for the letter of a label finds the name shared by its letter nodes, when a letter node carries it. -/
theorem findSome_nodeLetterAt_of_carry {P : DecoProgram} {lab : ℕ × ℕ} {n : ℕ}
    (hP : ∀ t : Letter × StrandStart, DecoNode.letter t ∈ P → t.2 = lab → t.1.1 = n)
    (h : ∃ t : Letter × StrandStart, DecoNode.letter t ∈ P ∧ t.2 = lab) :
    P.findSome? (nodeLetterAt lab) = some n := by
  obtain ⟨t, ht, htl⟩ := h
  have hs : (P.findSome? (nodeLetterAt lab)).isSome :=
    List.findSome?_isSome_iff.mpr ⟨_, ht, by simp [nodeLetterAt, htl]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨m, hm, hfm⟩ := List.exists_of_findSome?_eq_some hx
  rw [hx]
  rcases m with _ | u | ⟨_, _⟩ | _ | ⟨_, _⟩
  · simp [nodeLetterAt] at hfm
  · simp only [nodeLetterAt] at hfm
    split_ifs at hfm with hu
    rw [← Option.some.inj hfm, hP u hm hu]
  · simp [nodeLetterAt] at hfm
  · simp [nodeLetterAt] at hfm
  · simp [nodeLetterAt] at hfm

/-- A search for the letter of a label no letter node carries finds nothing. -/
theorem findSome_nodeLetterAt_of_not_carry {P : DecoProgram} {lab : ℕ × ℕ}
    (h : ¬ ∃ t : Letter × StrandStart, DecoNode.letter t ∈ P ∧ t.2 = lab) :
    P.findSome? (nodeLetterAt lab) = none := by
  rw [List.findSome?_eq_none_iff]
  intro m hm
  rcases m with _ | u | ⟨_, _⟩ | _ | ⟨_, _⟩
  · rfl
  · simp only [nodeLetterAt]
    split_ifs with hu
    · exact absurd ⟨u, hm, hu⟩ h
    · rfl
  · rfl
  · rfl
  · rfl

/-- **Two programs carrying a label at the same time, all of whose letter nodes of the label have one name, give the
same letter of the label.** -/
theorem findSome_nodeLetterAt_congr {P Q : DecoProgram} {lab : ℕ × ℕ} {n : ℕ}
    (hP : ∀ t : Letter × StrandStart, DecoNode.letter t ∈ P → t.2 = lab → t.1.1 = n)
    (hQ : ∀ t : Letter × StrandStart, DecoNode.letter t ∈ Q → t.2 = lab → t.1.1 = n)
    (hPQ : (∃ t : Letter × StrandStart, DecoNode.letter t ∈ P ∧ t.2 = lab) ↔
      (∃ t : Letter × StrandStart, DecoNode.letter t ∈ Q ∧ t.2 = lab)) :
    P.findSome? (nodeLetterAt lab) = Q.findSome? (nodeLetterAt lab) := by
  by_cases hc : ∃ t : Letter × StrandStart, DecoNode.letter t ∈ P ∧ t.2 = lab
  · rw [findSome_nodeLetterAt_of_carry hP hc, findSome_nodeLetterAt_of_carry hQ (hPQ.mp hc)]
  · rw [findSome_nodeLetterAt_of_not_carry hc, findSome_nodeLetterAt_of_not_carry fun h => hc (hPQ.mpr h)]

/-- **The compiled decorated replay and the compressed program give the same letter at every label**
(Lemma 14.34): from a straight-line program of the keys (`KeySLPOK`), when the recipe words of the decorated replay read
the letters of their keys (`hF1`) and the segments of the recipe datum lie at the nodes of the keys (`hF4`). -/
theorem compact_findSome_label (dd : MacroState → RecipeDatum) (p : MacroState)
    {key : MacroVertex → SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × Bool} {S : KeySLP} (hS : KeySLPOK p key S)
    (hF1 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      derivedWord dd p w = (Expr.posWord p.1.1 w).map fun x => keyLetter (derivedChains p (dd p)).1 (key v e x))
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    (cuts : List (ℕ × ℕ)) (lab : ℕ × ℕ) :
    (compressDeco (derivedProg dd) wrapperAddr p).findSome? (nodeLetterAt lab) =
      (compactDeco p (slpChains p S) cuts).findSome? (nodeLetterAt lab) := by
  by_cases hRs : ((ribbonProgram p).findSome? (nodeLetterAt lab)).isSome
  · exact findSome_ribbon_compact dd p S cuts hRs
  have hR : ∀ u, DecoNode.letter u ∈ ribbonProgram p → u.2 ≠ lab := fun u hu hul =>
    hRs (List.findSome?_isSome_iff.mpr ⟨_, hu, by simp [nodeLetterAt, hul]⟩)
  refine findSome_nodeLetterAt_congr (n := nodeName (derivedChains p (dd p)).1 lab.2) ?_ ?_ ?_
  · intro t ht htl
    obtain ⟨u, hu, -, hn, -⟩ := derived_letter_fresh hS hF1 hF4 hR ht htl
    rw [hn, nodeName, hu]
  · intro t ht htl
    obtain ⟨u, hu, -, hn⟩ := compact_letter_fresh hS hF1 hF4 cuts hR ht htl
    rw [hn, nodeName, hu]
  · constructor
    · rintro ⟨t, ht, htl⟩
      obtain ⟨u, -, -, -, hcR, hlab, r, hr, j, hj1, hj2, hjc⟩ := derived_letter_fresh hS hF1 hF4 hR ht htl
      refine ⟨freshLetter p r.1 j, fresh_mem_compactDeco p S cuts ?_, ?_⟩
      · unfold repFresh
        exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨j - r.2.1, List.mem_range.mpr (by omega),
          by rw [Nat.add_sub_cancel' hj1]⟩⟩
      · show nodeLabel p ((chainOccs p r.1).getD j (0, false)).1 = lab
        rw [hjc, nodeLabel_of_not_lt hcR]
        exact hlab.symm
    · rintro ⟨t, ht, htl⟩
      obtain ⟨u, hu, hul, -⟩ := compact_letter_fresh hS hF1 hF4 cuts hR ht htl
      refine ⟨u, ?_, hul⟩
      have hlt : lab.2 < (derivedChains p (dd p)).1.length :=
        DecoProgram.lt_length_of_node_ne (by rw [hu]; exact DecoNode.noConfusion)
      have hmem : DecoNode.letter u ∈ (derivedChains p (dd p)).1 := by
        rw [← hu, DecoProgram.node, List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      obtain ⟨extra, he⟩ := ext_chains_prog dd p
      rw [he]
      exact List.mem_append_left _ hmem

/-! ## At the terminal datum and at the route -/

section Terminal

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **At the terminal datum the decorated replay and the compressed program give the same letter at every label**
(Lemma 14.34), from the terminal segment facts and the typing of the owner recipes by their segments. -/
theorem compact_findSome_label_terminal (rail : Letter → Bool) (NT : NodeTables R.signature) {p : MacroState}
    (hF : SegFacts listOne tsrc p)
    (hwords : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses,
      segDecoWord ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)) =
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))
    {S : KeySLP} (hS : KeySLPOK p (termKey listOne tsrc p) S) (lab : ℕ × ℕ) :
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).findSome? (nodeLetterAt lab) =
      (compactDeco p (slpChains p S) (circleCuts listOne tsrc rail p)).findSome? (nodeLetterAt lab) :=
  compact_findSome_label (fun _ => terminalDatum listOne tsrc rail NT p) p hS
    (fun _ hv _ hr _ hw => derivedWord_terminal rail NT hF hwords hv hr hw)
    (fun _ hv _ hr _ hw => segs_terminal hF.nodup (rkTerminal listOne tsrc p) hv hr hw) _ lab

end Terminal

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The first letter of every label is one letter in the decorated replay of the route and in its compressed
program** (Lemma 14.34): at the respelled state of a typed terminal state with its owner labels and label
components, from a straight-line program of the keys of the recipe words. -/
theorem routeCompact_findSome_label {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (lab : ℕ × ℕ) :
    ((routeDeco X p).prog (respellState p)).findSome? (nodeLetterAt lab) =
      (compactDeco (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).findSome?
        (nodeLetterAt lab) :=
  compact_findSome_label_terminal (routeRail X) (routeTableSide X).NT (route_seg_facts X hT hprobes typed hlabels)
    (fun v hv r hr w hw => wordsOK_atom r ((routeDeco_laws X hT hprobes typed hlabels hLC).owners v hv r hr).1 w hw)
    hS lab

end Route

end KeyRuns

end SymPlGH.Record.Direct
