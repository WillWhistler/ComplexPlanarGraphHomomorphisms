module

public import SymPlGH.Even.Direct.KeySLP
public import SymPlGH.Even.Direct.Compile.CompileReplay
public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Even.Direct.PieceShape

/-!
# Pieces, key letters and the written recipe words

Lemma 14.23 (the strings are stored by reference as nodes of the program; a
cut descends one path of the current program and writes the two pieces at each node of it).

The compressed decorated program is written with interval pieces of earlier words, cut by two descents (`slice`,
`slice_spec`). Its letters are read through keys: the decorated letter of a key is the letter of its node in its
orientation (`keyLetter`), and in a plain program the word of a node is its leaf occurrences read as letters
(`word_eq_keyLetters`). The written recipe words of the decorated replay (`derivedWord`) are their leaf occurrences read
as letters (`derivedWord_eq`), each letter the drawing's letter labelled by the node of its segment
(`derivedWord_getElem?`). The first letter of a strand meeting no port is written fresh (`freshLetter`). The invariant
of a written set of recipe words (`ChainsOK`): the program extends the ribbon program and every written word reads the
word of the decorated replay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Pieces of words -/

/-- **An interval of a word**: the letters `k ≤ i < k + n` of the word at `a`, cut by two descents. -/
def slice (ps : DecoProgram) (a k n : ℕ) : DecoProgram × ℕ :=
  DecoProgram.piece (DecoProgram.piece ps a (k + n) true).1 (DecoProgram.piece ps a (k + n) true).2 k false

/-- Pushing a node extends the program. -/
theorem ext_push (ps : DecoProgram) (n : DecoNode) : Ext ps (DecoProgram.push ps n).1 := DecoProgram.ext_push ps n

/-- The address of a pushed node lies inside the extended program. -/
theorem lt_push (ps : DecoProgram) (n : DecoNode) :
    (DecoProgram.push ps n).2 < (DecoProgram.push ps n).1.length := by
  simp [DecoProgram.push]

/-- **An interval of a word** extends the program and reads the letters `k ≤ i < k + n` of the word at `a`. -/
theorem slice_spec (ps : DecoProgram) (a k n : ℕ) :
    Ext ps (slice ps a k n).1 ∧ (slice ps a k n).1.word (slice ps a k n).2 = ((ps.word a).drop k).take n := by
  obtain ⟨e1, w1⟩ := DecoProgram.piece_spec ps a (k + n) true
  obtain ⟨e2, w2⟩ := DecoProgram.piece_spec (DecoProgram.piece ps a (k + n) true).1
    (DecoProgram.piece ps a (k + n) true).2 k false
  refine ⟨(show Ext ps _ from e1).trans (show Ext _ _ from e2), ?_⟩
  unfold slice
  rw [w2]
  simp only [Bool.false_eq_true, ↓reduceIte] at w1 ⊢
  rw [w1, List.drop_take]
  congr 1
  omega

/-- The ribbon program is nonempty. -/
theorem zero_lt_ribbonProgram (p : MacroState) : 0 < (ribbonProgram p).length := by
  have := wrapperAddr_lt p 0
  omega

/-- Address zero of the ribbon program spells the empty word. -/
theorem word_ribbonProgram_zero (p : MacroState) : (ribbonProgram p).word 0 = [] := by
  rw [ribbonProgram, DecoProgram.word_append _ _ (by rw [length_realProgram]; exact (good_labelTable p).ne),
    word_realProgram_zero]

/-! ## The letters of keys -/

/-- **The decorated letter of a key**: the letter of its node read in its orientation. -/
def keyLetter (P : DecoProgram) (k : ℕ × Bool) : DecoLetter := orientedLetter P (k.1, k.2, false, 0)

/-- A key of a letter node read in the other orientation is the dual of its letter. -/
theorem keyLetter_flip {P : DecoProgram} {k : ℕ × Bool} {l : Letter × (ℕ × ℕ)} (h : P.node k.1 = .letter l) :
    keyLetter P (k.1, !k.2) = DecoLetter.dual (keyLetter P k) := by
  obtain ⟨a, b⟩ := k
  unfold keyLetter orientedLetter
  simp only at h ⊢
  rw [h]
  cases b <;> simp [DecoLetter.dual, dualLetter]

/-- **Keys of letter nodes read in reversed dual order** are the reversed duals of their letters. -/
theorem map_dualKeys {P : DecoProgram} {l : List (ℕ × Bool)} (h : ∀ k ∈ l, ∃ x, P.node k.1 = .letter x) :
    (dualKeys l).map (keyLetter P) = ((l.map (keyLetter P)).reverse).map DecoLetter.dual := by
  unfold dualKeys
  rw [List.map_reverse, List.map_map, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨x, hx⟩ := h k hk
  exact keyLetter_flip hx

/-- A letter node read in an orientation is the letter of its key. -/
theorem wordAt_letter {P : DecoProgram} {x : ℕ × Bool} {l : Letter × (ℕ × ℕ)} (h : P.node x.1 = .letter l) :
    P.wordAt x.1 x.2 = [keyLetter P x] := by
  unfold DecoProgram.wordAt keyLetter orientedLetter
  rw [word_of_node_letter h]
  simp only [h]
  cases x.2 <;> simp [DecoLetter.dual, dualLetter]

/-- A flat map whose values are singletons is a map. -/
theorem flatMap_eq_map_of_singleton {α β : Type} (l : List α) (f : α → List β) (g : α → β)
    (h : ∀ x ∈ l, f x = [g x]) : l.flatMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.map_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
      rfl

/-- The leaf occurrences of a node are letter nodes. -/
theorem occs_letterNode (P : DecoProgram) (i : ℕ) : ∀ k ∈ P.occs i, ∃ x, P.node k.1 = .letter x := fun k hk =>
  (DecoProgram.occs_letter P i k hk).2

/-- **In a plain program the word of a node is its leaf occurrences read as letters.** -/
theorem word_eq_keyLetters (P : DecoProgram) (hP : P.Plain) (i : ℕ) :
    P.word i = (P.occs i).map (keyLetter P) := by
  rw [← DecoProgram.word_eq_occs P hP i]
  exact flatMap_eq_map_of_singleton _ _ _ fun x hx => by
    obtain ⟨l, hl⟩ := occs_letterNode P i x hx
    exact wordAt_letter hl

/-- An extension keeps the nodes of a program. -/
theorem ext_node {P Q : DecoProgram} (h : Ext P Q) {i : ℕ} (hi : i < P.length) : Q.node i = P.node i := by
  obtain ⟨extra, rfl⟩ := h; exact DecoProgram.node_append P extra hi

/-- An extension keeps the letters of the keys of a program. -/
theorem keyLetter_ext {P Q : DecoProgram} (h : Ext P Q) {k : ℕ × Bool} (hk : k.1 < P.length) :
    keyLetter Q k = keyLetter P k := by
  unfold keyLetter orientedLetter
  rw [ext_node h hk]

/-- The leaf occurrences of a node lie in the program. -/
theorem occs_lt (P : DecoProgram) (i : ℕ) : ∀ k ∈ P.occs i, k.1 < P.length := fun k hk => by
  obtain ⟨x, hx⟩ := occs_letterNode P i k hk
  exact DecoProgram.lt_length_of_node_ne (by rw [hx]; exact DecoNode.noConfusion)

/-- **Every port place is a letter node of the ribbon program.** -/
theorem portKeysOf_letterNode (p : MacroState) : ∀ k ∈ portKeysOf p, ∃ x, (ribbonProgram p).node k.1 = .letter x := by
  intro k hk
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
  obtain ⟨v, -, hsv⟩ := List.mem_flatMap.mp hs
  obtain ⟨q, -, x, hx, e⟩ := mem_portSegsZero hsv
  obtain ⟨l, hl⟩ := occs_letterNode _ _ x hx
  exact ⟨l, by simp only; rw [e]; exact hl⟩

/-- Every port place lies in the ribbon program. -/
theorem portKeysOf_lt (p : MacroState) : ∀ k ∈ portKeysOf p, k.1 < (ribbonProgram p).length := by
  intro k hk
  obtain ⟨x, hx⟩ := portKeysOf_letterNode p k hk
  exact DecoProgram.lt_length_of_node_ne (by rw [hx]; exact DecoNode.noConfusion)

/-! ## The written recipe words of the decorated replay -/

/-- The words of the recipe words in the decorated replay. -/
def derivedWord (dd : MacroState → RecipeDatum) (p : MacroState) (w : ℕ) : DecoWord :=
  (derivedChains p (dd p)).1.word (derivedRa dd p w)

/-- **A written recipe word is its leaf occurrences read as letters.** -/
theorem derivedWord_eq (dd : MacroState → RecipeDatum) (p : MacroState) (w : ℕ) :
    derivedWord dd p w = (chainOccs p w).map (keyLetter (derivedChains p (dd p)).1) := by
  have hP : (derivedChains p (dd p)).1.Plain := plain_copyChains _ (plain_ribbonProgram p) _ _
  unfold derivedWord derivedRa
  rw [word_eq_keyLetters _ hP, occs_derivedChains, derivedChains_snd]
  rfl

/-- The leaf occurrences of a written recipe word are letter nodes of the written recipe words. -/
theorem chainOccs_letterNode (dd : MacroState → RecipeDatum) (p : MacroState) (w : ℕ) :
    ∀ k ∈ chainOccs p w, ∃ x, (derivedChains p (dd p)).1.node k.1 = .letter x := by
  intro k hk
  have e : chainOccs p w = (derivedChains p (dd p)).1.occs ((derivedChains p (dd p)).2 w) := by
    rw [occs_derivedChains, derivedChains_snd]; rfl
  rw [e] at hk
  exact occs_letterNode _ _ k hk

/-- **A written recipe word has the length of the drawing's word.** -/
theorem length_derivedWord (dd : MacroState → RecipeDatum) (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) :
    (derivedWord dd p w).length = (p.1.1.word w).length := by
  have hE := (chainsInv_derived p (dd p)).word w
  simp only [hw, ↓reduceIte] at hE
  have h1 : (derivedWord dd p w).length = (recipeLabelled p ((dd p).segs w) w).length := by
    have := congrArg List.length hE
    rwa [List.length_map] at this
  have h2 := congrArg List.length (map_fst_recipeLabelled p ((dd p).segs w) w)
  rw [List.length_map] at h2
  exact h1.trans h2

/-- **The copy of a recipe word has one leaf occurrence per letter.** -/
theorem length_chainOccs (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) :
    (chainOccs p w).length = (p.1.1.word w).length := by
  have h1 := congrArg List.length (derivedWord_eq (fun _ => (⟨fun _ => [], fun _ _ => .one, []⟩ : RecipeDatum)) p w)
  rw [List.length_map] at h1
  rw [← h1, length_derivedWord _ p hw]

/-- **The letter of a written recipe word** at a place: the letter of the drawing there, labelled by the node of its
segment in the recipe datum, without decorations. -/
theorem derivedWord_getElem? (dd : MacroState → RecipeDatum) (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p)
    {s : ℕ} (hs : s < (p.1.1.word w).length) :
    (derivedWord dd p w)[s]? =
      some ((p.1.1.word w).getD s (0, false), nodeLabel p ((((dd p).segs w)[s]?.map Prod.fst).getD 0), []) := by
  have inv := chainsInv_derived p (dd p)
  have hE := inv.word w
  simp only [hw, ↓reduceIte] at hE
  have hP : (derivedChains p (dd p)).1.Plain := plain_copyChains _ (plain_ribbonProgram p) _ _
  have hlen : (derivedWord dd p w).length = (p.1.1.word w).length := by
    have h1 : (derivedWord dd p w).length = (recipeLabelled p ((dd p).segs w) w).length := by
      have := congrArg List.length hE
      rwa [List.length_map] at this
    have h2 := congrArg List.length (map_fst_recipeLabelled p ((dd p).segs w) w)
    rw [List.length_map] at h2
    exact h1.trans h2
  have hs' : s < (derivedWord dd p w).length := by omega
  rw [List.getElem?_eq_getElem hs']
  congr 1
  have hmem : (derivedWord dd p w)[s] ∈ (derivedChains p (dd p)).1.word (derivedRa dd p w) := List.getElem_mem hs'
  have hdeco : ((derivedWord dd p w)[s]).2.2 = [] := by
    obtain ⟨l, -, h | h⟩ := mem_word_letterNode hP hmem <;> rw [h]
  have he : DecoLetter.erase ((derivedWord dd p w)[s]) = (recipeLabelled p ((dd p).segs w) w)[s]'(by
      rw [← hE, List.length_map]; exact hs') := by
    have : ((derivedWord dd p w).map DecoLetter.erase)[s]'(by rw [List.length_map]; exact hs') =
        (recipeLabelled p ((dd p).segs w) w)[s]'(by rw [← hE, List.length_map]; exact hs') := by
      unfold derivedWord derivedRa
      simp only [hE]
    rw [List.getElem_map] at this
    exact this
  have hr : (recipeLabelled p ((dd p).segs w) w)[s]'(by rw [← hE, List.length_map]; exact hs') =
      ((p.1.1.word w).getD s (0, false), nodeLabel p ((((dd p).segs w)[s]?.map Prod.fst).getD 0)) := by
    unfold recipeLabelled
    simp [List.getElem_zipIdx, List.getElem?_eq_getElem hs]
  calc (derivedWord dd p w)[s]
      = ((DecoLetter.erase (derivedWord dd p w)[s]).1, (DecoLetter.erase (derivedWord dd p w)[s]).2,
          ((derivedWord dd p w)[s]).2.2) := rfl
    _ = _ := by rw [he, hr, hdeco]

/-- **The fresh letter at the place `s` of the recipe word `w`**: the letter of the drawing there, labelled by the node
of the copy of the word at that place (Lemma 14.23: a strand meeting no port starts at the copy of its first letter). -/
def freshLetter (p : MacroState) (w s : ℕ) : Letter × StrandStart :=
  ((p.1.1.word w).getD s (0, false), nodeLabel p ((chainOccs p w).getD s (0, false)).1)

/-! ## The written recipe words -/

/-- A program with the addresses of the written recipe words. -/
abbrev CState := DecoProgram × List (ℕ × ℕ)

/-- **The invariant of the written recipe words**: the program extends the ribbon program, the table lists the written
words in order, and every written word lies in the program and reads its word. -/
def ChainsOK (p : MacroState) (Dword : ℕ → DecoWord) (done : List ℕ) (st : CState) : Prop :=
  Ext (ribbonProgram p) st.1 ∧ st.2.map Prod.fst = done ∧ ∀ e ∈ st.2, e.2 < st.1.length ∧ st.1.word e.2 = Dword e.1

end KeyRuns

end SymPlGH.Record.Direct
