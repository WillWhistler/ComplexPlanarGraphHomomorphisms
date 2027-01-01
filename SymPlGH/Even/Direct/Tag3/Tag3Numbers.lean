module

public import SymPlGH.Even.Direct.ShapeNumbers
public import SymPlGH.Even.Direct.Tag3.Tag3NamesRun
public import SymPlGH.Even.Direct.Tag3.Tag3Scale

/-!
# The numbers of the state after the move of tag 3

See Theorem 14.10 and Lemma 14.23 (the count). The steps of the move of tag 3 append
word nodes reading earlier words: the empty word, the concatenated words of the crossings of the passes, the clearings
and the bundlings (`Grown.withCross`), the atoms and the crossings of the fusion, whose letters are the currents of the
vacua (`FoldedExtraction.grown_fuseWrite`), and the dual, the concatenation and the letter node of the ungluing, whose
letter is one of a word of the program (`WordProgram.word_letters_le`); their new ribbons read words of the program.
So the drawing after the clearing and the gather is grown from the program of the state with the empty word, whose
letters are bounded (`ReplayTable.grown_tag3Gathered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The address of a key of the concatenated words of a list of crossings lies below them, or is `0`. -/
theorem crossSeqAddress_lt_or (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))) (k : ℕ),
    crossSeqAddress addr n ξs k < n + (crossNodesSeq addr n ξs).length ∨ crossSeqAddress addr n ξs k = 0
  | _, [], k => Or.inr (by cases k <;> rfl)
  | n, ξ :: ξs, 0 => by
      left
      have := crossNodes_ne_nil addr n ξ
      simp only [crossSeqAddress, crossAddress, crossNodesSeq, List.length_append]
      omega
  | n, ξ :: ξs, k + 1 => by
      simp only [crossSeqAddress, crossNodesSeq, List.length_append]
      rcases crossSeqAddress_lt_or addr (n + (crossNodes addr n ξ).length) ξs k with h | h
      · left
        omega
      · exact Or.inr h

/-- The empty node carries no letter. -/
theorem letters_append_empty {ws : WordProgram} {Λ : ℕ} (h : ∀ n ∈ ws, ∀ a b, n = .letter a b → a ≤ Λ) :
    ∀ n ∈ ws ++ [.empty], ∀ a b, n = .letter a b → a ≤ Λ := by
  intro n hn a b e
  rcases List.mem_append.mp hn with hn | hn
  · exact h n hn a b e
  · rw [List.mem_singleton] at hn
    subst hn
    cases e

/-- **The letters of the words of a program are those of its letter nodes**: when every letter node of a program has
its letter at most `Λ`, so has every letter of every word of it. -/
theorem WordProgram.word_letters_le {ws : WordProgram} {Λ : ℕ} (h : ∀ n ∈ ws, ∀ a b, n = .letter a b → a ≤ Λ) :
    ∀ i, ∀ a ∈ ws.word i, a.1 ≤ Λ := by
  intro i a ha
  refine word_append_letters [] ws (· ≤ Λ) (fun n hn => ?_) i (Nat.zero_le _) a (by simpa using ha)
  cases n with
  | empty => trivial
  | letter c o => exact h _ hn c o rfl
  | cat x y => exact ⟨Or.inl (Nat.zero_le _), Or.inl (Nat.zero_le _)⟩
  | dual x => exact Or.inl (Nat.zero_le _)

namespace Grown

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram} {m : Macro}

/-- **The letter nodes of a grown drawing have letters at most `Λ`** when those of the program it grew from do. -/
theorem letters_le (h : Grown Λ ws₀ m) (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    ∀ n ∈ m.1, ∀ a b, n = .letter a b → a ≤ Λ := by
  obtain ⟨more, e, hm⟩ := h.words
  intro n hn a b hab
  rw [e] at hn
  rcases List.mem_append.mp hn with hn | hn
  · exact h₀ n hn a b hab
  · exact (hm n hn).1 a b hab

/-- Permuting a copy keeps a state grown. -/
theorem permCopy (h : Grown Λ ws₀ m) (l l' : List ℕ) : Grown Λ ws₀ (T.permCopy m l l') :=
  h.replaceRegion _ _ _ fun _ hp => absurd hp List.not_mem_nil

/-- Inserting a strip keeps a state grown. -/
theorem insertStrip (h : Grown Λ ws₀ m) {s : Bool} {ra ra' y y' e₀ : ℕ} {others : List ℕ}
    (he₀ : e₀ < m.1.length) : Grown Λ ws₀ (T.insertStrip m s ra ra' y y' e₀ others) := by
  refine h.replaceRegion _ _ _ fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h.address_lt ra
  · exact he₀
  · exact he₀

/-- Bundling a chain keeps a state grown. -/
theorem bundleChainStep (h : Grown Λ ws₀ m) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ) :
    Grown Λ ws₀ (T.bundleChainStep m s root links B B' e₀) := by
  refine (h.withCross _).replaceRegion _ _ _ fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact Macro.crossAt_lt m _

/-- A clearing step keeps a state grown. -/
theorem clearStep (h : Grown Λ ws₀ m) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) : Grown Λ ws₀ (T.clearStep m s root links ts B B' e₀) := by
  have hb := h.bundleChainStep T s root links B B' e₀
  refine hb.replaceRegion _ _ _ fun p hp => ?_
  simp only [moveStripFresh, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨t, -, rfl⟩ | ⟨w, -, rfl⟩
  · exact hb.address_lt root
  · exact hb.address_lt B

/-- The optional clearing keeps a state grown. -/
theorem clearOpt (h : Grown Λ ws₀ m) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) : Grown Λ ws₀ (T.clearOpt m s root links ts B B' e₀) := by
  unfold ReplayTable.clearOpt
  split_ifs
  · exact h
  · exact ((h.permCopy T _ _).clearStep T _ _ _ _ _ _ _).permCopy T _ _

/-- A pass step keeps a state grown. -/
theorem passStep (h : Grown Λ ws₀ m) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    Grown Λ ws₀ (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) := by
  have hw := h.withCross (pathCrossings fs)
  refine hw.replaceRegion _ _ _ fun p hp => ?_
  simp only [bundlePassFresh, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨e, -, rfl⟩ | (rfl | rfl | rfl) | ⟨e, -, rfl⟩
  · exact hw.address_lt e
  · exact hw.address_lt ℓ
  · exact Macro.crossAt_lt m _
  · exact Macro.crossAt_lt m _
  · exact hw.address_lt e

/-- The optional pass keeps a state grown. -/
theorem passOpt (h : Grown Λ ws₀ m) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    Grown Λ ws₀ (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) := by
  unfold ReplayTable.passOpt
  split_ifs
  · exact h
  · exact h.passStep T s σ fs ℓ a b h₀ g B B' e₀

/-- The vacuum exit keeps a state grown. -/
theorem exitVac (h : Grown Λ ws₀ m) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ) :
    Grown Λ ws₀ (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') := by
  refine h.replaceRegion _ _ _ fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h.address_lt ℓ
  · exact h.address_lt r

omit [Field K] [StarRing K] in
/-- **The ungluing keeps a drawing grown with letters at most `Λ`**: its letter node copies a letter of the program. -/
theorem unglueWriteLast (h : Grown Λ ws₀ m) (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) (v : MacroVertex)
    (vb J : Expr) (κ ω x y r : ℕ) (hy : y < m.1.length) : Grown Λ ws₀ (unglueWriteLast m v vb J κ ω x y r) := by
  have hhead : ((m.1.word y).headD (0, false)).1 ≤ Λ := by
    cases hw : m.1.word y with
    | nil => exact Nat.zero_le _
    | cons c w =>
        exact WordProgram.word_letters_le (h.letters_le h₀) y c (by rw [hw]; exact List.mem_cons_self)
  have he : Grown Λ ws₀ (m.extendWords (unglueWords m y)) := by
    refine h.extendWords ?_
    simp only [unglueWords, unglueLetter, List.length_cons]
    exact (WordsAfter.dual (by omega)).cons ((WordsAfter.cat (by omega) (by omega)).cons (WordsAfter.letter hhead))
  refine he.replaceRegion _ _ _ fun p hp => ?_
  rw [List.mem_singleton] at hp
  subst hp
  simp only [Macro.extendWords, List.length_append, unglueWords, List.length_cons, List.length_nil]
  omega

end Grown

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {Λ : ℕ} {ws₀ : WordProgram}
  {m : Macro}

/-- **The words of the fusion read earlier words**: the atoms carry the currents of the vacua, at most `Λ`, and the
crossings read the words of the ribbons of the disk and the atoms. -/
theorem wordsAfter_fuseMoreOf (h : Grown Λ ws₀ m) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ) :
    WordsAfter Λ (m.1.length + (X.fuseMoreOf m O IO Bd).length) (X.fuseMoreOf m O IO Bd) := by
  have hrs : ∀ r ∈ fuseRibs m IO Bd, r < m.1.length := by
    intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    exact h.address_lt e
  have hrows : ∀ row ∈ fuseRows m O, ∀ c ∈ row, c.1 < m.1.length + (X.vacLetters.length + 1) := by
    intro row hrow c hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
    exact Nat.lt_of_lt_of_le (h.address_lt q.1) (Nat.le_add_right _ _)
  have hlt := X.fuseLists_lt hrs hrows
  have hseq := crossNodesSeq_wordsAfter (Λ := Λ) id (m.1.length + (X.vacLetters.length + 1))
    (X.fuseLists m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O))
    (fun ξ hξ p hp => hlt ξ hξ p.1 (List.mem_map_of_mem hp))
  have hatoms : WordsAfter Λ (m.1.length + (X.vacLetters.length + 1)) (fuseAtoms X.vacLetters) := by
    intro nd hnd
    simp only [fuseAtoms, List.mem_cons, List.mem_map] at hnd
    rcases hnd with rfl | ⟨M, hM, rfl⟩
    · exact WordsAfter.empty _ List.mem_cons_self
    · exact WordsAfter.letter (hvl M hM) _ List.mem_cons_self
  unfold fuseMoreOf fuseMore
  rw [List.length_append, length_fuseAtoms]
  exact (hatoms.mono (by omega)).append (hseq.mono (by omega))

/-- Writing the fusion keeps a state grown, when the vacuum letters are bounded. -/
theorem grown_fuseWrite (h : Grown Λ ws₀ m) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ) : Grown Λ ws₀ (X.fuseWrite m O IO Bd) :=
  (h.extendWords (X.wordsAfter_fuseMoreOf h O IO Bd hvl)).replaceRegion _ _ _ fun _ hp => absurd hp List.not_mem_nil

/-- The flagged one-letter word of a current lies in the program after the fusion. -/
theorem letter_lt_fuseWrite (h : Grown Λ ws₀ m) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (M : ℕ) : (X.fuseF m O IO Bd).letter M true < (X.fuseWrite m O IO Bd).1.length := by
  have hl : (X.fuseWrite m O IO Bd).1.length = m.1.length + (X.fuseMoreOf m O IO Bd).length := by
    simp [fuseWrite, Macro.replaceRegion, Macro.extendWords]
  rw [hl]
  show X.fuseKeyAddr m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O) _ < _
  unfold fuseKeyAddr fuseMoreOf fuseMore
  rw [List.length_append, length_fuseAtoms]
  rcases crossSeqAddress_lt_or id (m.1.length + (X.vacLetters.length + 1))
    (X.fuseLists m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O))
    ((fuseKeys m.1.length X.vacLetters (fuseRibs m IO Bd) (fuseRows m O).length).idxOf
      (FuseWordKey.dualOf (atomAddr m.1.length X.vacLetters M))) with e | e
  · omega
  · rw [e]
    have := h.pos
    omega

end ReplayTable.FoldedExtraction

/-! ## The steps of the clearing and of the gather -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

/-- The clearing pass keeps the state grown. -/
theorem grown_clearPassD (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (i b kk e₀ : ℕ) :
    Grown Λ ws₀ (T.clearPassD M D i b kk e₀).m := by
  unfold clearPassD
  split_ifs
  · exact h
  · exact (h.passOpt T _ _ _ _ _ _ _ _ _ _ _).rename _

/-- Rotating keeps the state grown. -/
theorem grown_rotateD {D : ClearData} (h : Grown Λ ws₀ D.m) (v : ℕ) (l' : List ℕ) :
    Grown Λ ws₀ (T.rotateD D v l').m :=
  h.permCopy T _ _

/-- Clearing a root keeps the state grown. -/
theorem grown_clearRootD (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ) :
    Grown Λ ws₀ (T.clearRootD M D i ds b kk e₀).m := by
  unfold clearRootD
  split_ifs
  · exact h
  · exact h.clearOpt T _ _ _ _ _ _ _

/-- Inserting a root keeps the state grown. -/
theorem grown_insertRootD (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (i : ℕ) (others : List ℕ)
    (b kk e₀ : ℕ) (he₀ : e₀ < D.m.1.length) : Grown Λ ws₀ (T.insertRootD M D i others b kk e₀).m :=
  h.insertStrip T he₀

/-- Bundling a root keeps the state grown. -/
theorem grown_bundleRootD (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (i b kk e₀ : ℕ) :
    Grown Λ ws₀ (T.bundleRootD M D i b kk e₀).m :=
  h.bundleChainStep T _ _ _ _ _ _

/-- Bundling a corner keeps the state grown. -/
theorem grown_bundleCornerD (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (i b kk e₀ : ℕ) :
    Grown Λ ws₀ (T.bundleCornerD M D i b kk e₀).m :=
  h.bundleChainStep T _ _ _ _ _ _

/-- The exit keeps the state grown. -/
theorem grown_exitD (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (i : ℕ) (pre : List StripLink)
    (y₁ y₂ ω r x r'' : ℕ) : Grown Λ ws₀ (T.exitD M D i pre y₁ y₂ ω r x r'').m :=
  h.exitVac T _ _ _ _ _ _ _ _ _

/-- **The clearing of a white bigon writes a grown drawing** (Theorem 14.10 and Lemma 14.23): its
passes, clearings and bundlings
append concatenated words of crossings, and its new ribbons read words of the program. -/
theorem grown_tag3ClearD (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) (h : Grown Λ ws₀ D₀.m)
    (he₀ : e₀ < ws₀.length) : Grown Λ ws₀ (T.tag3ClearD M D₀ d b e₀ dsx dsy).m := by
  have hP : Grown Λ ws₀ (T.tag3ClearP M D₀ d b e₀ dsx dsy).m := by
    unfold tag3ClearP
    dsimp only
    have g₁ := T.grown_clearPassD M h (M.bigonP d) b 0 e₀
    generalize T.clearPassD M D₀ (M.bigonP d) b 0 e₀ = D₁ at g₁ ⊢
    have g₂ := T.grown_clearPassD M g₁ (M.bigonQ d) b 1 e₀
    generalize T.clearPassD M D₁ (M.bigonQ d) b 1 e₀ = D₂ at g₂ ⊢
    have g₃ := T.grown_clearRootD M (T.grown_rotateD g₂ (M.vertex (M.face (M.bigonQ d)))
      ((M.face (M.bigonQ d) :: dsx).map D₂.root)) (M.face (M.bigonQ d)) dsx b 2 e₀
    generalize T.clearRootD M (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d)))
      ((M.face (M.bigonQ d) :: dsx).map D₂.root)) (M.face (M.bigonQ d)) dsx b 2 e₀ = D₃ at g₃ ⊢
    have g₄ := T.grown_clearRootD M (T.grown_rotateD g₃ (M.vertex (M.face (M.bigonP d)))
      ((M.face (M.bigonP d) :: dsy).map D₃.root)) (M.face (M.bigonP d)) dsy b 3 e₀
    generalize T.clearRootD M (T.rotateD D₃ (M.vertex (M.face (M.bigonP d)))
      ((M.face (M.bigonP d) :: dsy).map D₃.root)) (M.face (M.bigonP d)) dsy b 3 e₀ = D₄ at g₄ ⊢
    split_ifs
    · have gr := T.grown_rotateD g₄ (M.vertex (M.bigonP d))
        (rotateAt (D₄.root (M.bigonP d)) (D₄.legs (M.vertex (M.bigonP d))))
      exact T.grown_bundleRootD M (T.grown_insertRootD M gr _ _ b 4 e₀ (he₀.trans_le gr.length_le)) _ b 5 e₀
    · exact T.grown_bundleRootD M g₄ _ b 5 e₀
  unfold tag3ClearD
  dsimp only
  generalize T.tag3ClearP M D₀ d b e₀ dsx dsy = D₅ at hP ⊢
  split_ifs
  · have gr := T.grown_rotateD hP (M.vertex (M.bigonQ d))
      (rotateAt (D₅.root (M.bigonQ d)) (D₅.legs (M.vertex (M.bigonQ d))))
    exact T.grown_insertRootD M gr _ _ b 6 e₀ (he₀.trans_le gr.length_le)
  · exact T.grown_bundleCornerD M hP _ b 7 e₀

end ReplayTable

/-- Ungluing keeps the state grown. -/
theorem grown_unglueD {Λ : ℕ} {ws₀ : WordProgram} {D : ClearData} (h : Grown Λ ws₀ D.m)
    (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) (v : MacroVertex)
    (rest : List MacroVertex) (vb J : Expr) (κ ω x y r f : ℕ) (hy : y < D.m.1.length) :
    Grown Λ ws₀ (unglueD D v rest vb J κ ω x y r f).m :=
  h.unglueWriteLast h₀ v vb J κ ω x y r hy

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {Λ : ℕ} {ws₀ : WordProgram}

/-- Fusion keeps the state grown. -/
theorem grown_fuseD {D : ClearData} (h : Grown Λ ws₀ D.m) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ) : Grown Λ ws₀ (X.fuseD D O rest IO Bd).m :=
  X.grown_fuseWrite h O IO Bd hvl

/-- The owner gather keeps the state grown. -/
theorem grown_ownerGatherD (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (d b kk : ℕ)
    (O rest : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ)
    (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    Grown Λ ws₀ (X.ownerGatherD M D d b kk O rest IO Bd).1.m := by
  unfold ownerGatherD
  split
  · exact X.grown_fuseD h O rest IO Bd hvl
  · exact T.grown_exitD M (grown_unglueD (X.grown_fuseD h O rest IO Bd hvl) h₀ _ _ _ _ _ _ _ _ _ _
      (X.letter_lt_fuseWrite h O IO Bd _)) _ _ _ _ _ _ _ _

/-- The preparation of the chord gather keeps the state grown. -/
theorem grown_chordGatherPre (M : LiveMap) {D : ClearData} (h : Grown Λ ws₀ D.m) (d b u w : ℕ)
    (O rest : List MacroVertex) (IO : List ℕ) (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ)
    (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    Grown Λ ws₀ (X.chordGatherPre M D d b u w O rest IO).1.m := by
  unfold chordGatherPre
  split_ifs
  · exact X.grown_ownerGatherD M h d b 8 O rest IO _ hvl h₀
  · unfold chordGatherTwo
    dsimp only
    exact X.grown_ownerGatherD M (X.grown_ownerGatherD M h d b 8 _ _ _ _ hvl h₀) d b _ _ _ _ _ hvl h₀

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

/-- **The clearing and the gather of a white bigon write a grown drawing** (for Lemma 14.13). -/
theorem grown_tag3Gathered (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) (h : Grown Λ ws₀ D₀.m) (he₀ : e₀ < ws₀.length) (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ)
    (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    Grown Λ ws₀ (T.tag3Gathered X M D₀ d b e₀ rest).m := by
  unfold tag3Gathered tag3GatherPre
  exact T.grown_bundleCornerD M
    (X.grown_chordGatherPre M (T.grown_tag3ClearD M D₀ d b e₀ _ _ h he₀) d b _ _ _ _ _ hvl h₀) _ b _ e₀

end ReplayTable

/-! ## The chord -/

/-- The new ribbons of the unfolded segment read the word of `aW` or the words of names. -/
theorem unfoldFresh_addr (m : Macro) (aW : ℕ) :
    ∀ (ts : List SegTerm), ∀ p ∈ unfoldFresh m aW ts, p.2 = aW ∨ ∃ e, p.2 = m.address e
  | [], p, hp => absurd hp List.not_mem_nil
  | [t], p, hp => by
      simp only [unfoldFresh, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inr ⟨t.r, rfl⟩
      · exact Or.inl rfl
  | t :: t' :: ts, p, hp => by
      simp only [unfoldFresh, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | hp
      · exact Or.inr ⟨t.r, rfl⟩
      · exact Or.inr ⟨t.x, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact unfoldFresh_addr m aW (t' :: ts) p hp

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

/-- **The move on the chord writes a grown drawing** (Theorem 14.10 and Lemma 14.23): it renames
ribbons, appends the empty word,
and its new ribbons read words of names and of `e₃`. -/
theorem grown_tag3WriteChord (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) {m : Macro}
    (h : Grown Λ ws₀ m) :
    Grown Λ ws₀ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) := by
  have hp : Grown Λ ws₀ (chordPrepared M fringe base d m) := by
    refine (h.rename _).extendWords ?_
    exact WordsAfter.empty
  have haW : m.address e₃ < (chordPrepared M fringe base d m).1.length := by
    have := h.address_lt e₃
    simp only [chordPrepared, Macro.extendWords, Macro.rename, List.length_append, List.length_singleton]
    omega
  unfold tag3WriteChord tag3WriteChordSeg
  refine hp.replaceRegion _ _ _ fun q hq => ?_
  simp only [chordSegFresh, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | ⟨e, -, rfl⟩) | rfl | hq
  · exact hp.address_lt _
  · exact hp.address_lt e
  · exact hp.address_lt _
  · rcases unfoldFresh_addr _ _ _ q hq with e | ⟨e, e'⟩
    · rw [e]
      exact haW
    · rw [e']
      exact hp.address_lt e

/-- **The move of tag 3 writes a grown drawing** (Theorem 14.10 and Lemma 14.23): from the program
of the state with the empty word,
by word nodes with the currents of the vacua as letters, reading earlier words. -/
theorem grown_tag3State (X : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ)
    (wf : s.1.WellFormed) (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ)
    (hlet : ∀ n ∈ s.1.1, ∀ a b, n = .letter a b → a ≤ Λ) :
    Grown Λ (s.1.1 ++ [.empty]) (T.tag3State X M hostIn legs root stem fringe d s).1 := by
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = clearData₀ s hostIn legs [] root stem fringe (fun _ => 0) := ⟨_, rfl⟩
  have h₀ : Grown Λ (s.1.1 ++ [.empty]) D₀.m := by
    rw [hD₀]
    have hpos : 0 < (s.1.extendWords [.empty]).1.length := by
      simp only [Macro.extendWords, List.length_append, List.length_singleton]
      omega
    have haddr : ∀ r ∈ (s.1.extendWords [.empty]).2.1, r.2 < (s.1.extendWords [.empty]).1.length := by
      intro r hr
      have := wf.addresses r hr
      simp only [Macro.extendWords, List.length_append, List.length_singleton]
      omega
    exact Grown.start hpos haddr
  have hG := T.grown_tag3Gathered X M D₀ d s.freshBase s.1.1.length [] h₀ (by simp) hvl
    (letters_append_empty hlet)
  have e₂ : (T.tag3GatherState X M D₀ d [] s).1 = (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).m := by
    unfold ReplayTable.tag3GatherState MacroState.afterBorn
    rfl
  have hS : Grown Λ (s.1.1 ++ [.empty]) (T.tag3GatherState X M D₀ d [] s).1 := by
    rw [e₂]
    exact hG
  unfold tag3State tag3StateFrom
  rw [← hD₀]
  exact T.grown_tag3WriteChord M _ _ _ _ d _ _ _ _ _ _ _ hS

end ReplayTable

/-! ## The events of the move -/

/-- The event shape at `2 ^ a` holds at every larger power. -/
theorem EventShape.pow_mono {E : List WiringEvent} {a b : ℕ} (h : EventShape (2 ^ a) E) (hab : a ≤ b) :
    EventShape (2 ^ b) E :=
  h.mono (Nat.pow_le_pow_right (by norm_num) hab)

/-- **The events of a bundling on a drawing** have lengths at most two to its word program and the crossings of the
chain. -/
theorem bundleEventsD_eventShape (m : Macro) (links : List StripLink) (b kk : ℕ) :
    EventShape (2 ^ (m.1.length + (chainCross links).length)) (bundleEventsD m links b kk) :=
  (clearEvents_eventShape _ _ links [] _ _).mono (crossLength_le_two_pow m _)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

/-- **A bundling appends at least one word per crossing** of its chain to the word program. -/
theorem le_length_bundleChainStep (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ) :
    m.1.length + (chainCross links).length ≤ (T.bundleChainStep m s root links B B' e₀).1.length := by
  simp only [ReplayTable.bundleChainStep, Macro.replaceRegion, Macro.withCross, Macro.extendWords,
    List.length_append, CoreProg.length_crossNodes]
  omega

/-- The pass events have the event shape of the state after the pass. -/
theorem passEventsD_eventShape (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    EventShape (2 ^ (T.clearPassD M D i b kk e₀).m.1.length) (passEventsD D i b kk) := by
  unfold passEventsD clearPassD
  split_ifs with hf
  · exact EventShape.nil _
  · exact (passEvents_eventShape D.m _ _ _ _ _).pow_mono (T.le_length_passOpt D.m _ _ hf _ _ _ _ _ _ _ _)

/-- The clearing step events have the event shape of the state after the clearing. -/
theorem clearStepEvents_eventShapeD (M : LiveMap) (R : ClearData) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ)
    (os : List ℕ) :
    EventShape (2 ^ (T.clearRootD M R i ds b kk e₀).m.1.length) (clearStepEvents R.m b kk os (R.stem i)) := by
  unfold clearRootD
  split_ifs with hs
  · simp only [clearStepEvents, hs, ↓reduceIte]
    exact EventShape.nil _
  · exact (clearStepEvents_eventShape R.m b kk os (R.stem i)).pow_mono (T.le_length_clearOpt R.m _ _ hs _ _ _ _)

/-- The bundle events of a root have the event shape of the state after the bundling. -/
theorem bundleRootD_eventShape (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    EventShape (2 ^ (T.bundleRootD M D i b kk e₀).m.1.length) (bundleEventsD D.m (D.stem i) b kk) :=
  (bundleEventsD_eventShape D.m (D.stem i) b kk).pow_mono (T.le_length_bundleChainStep _ _ _ _ _ _ _)

/-- The bundle events of a corner have the event shape of the state after the bundling. -/
theorem bundleCornerD_eventShape (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    EventShape (2 ^ (T.bundleCornerD M D i b kk e₀).m.1.length)
      (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) :=
  (bundleEventsD_eventShape D.m _ b kk).pow_mono (T.le_length_bundleChainStep _ _ _ _ _ _ _)

/-- **The events of the passes, the clearings and the bundling of the stem of `pD`** have lengths at most two to the
word program after them. -/
theorem tag3ClearP_eventShape (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ)
    (h : Grown Λ ws₀ D₀.m) :
    EventShape (2 ^ (T.tag3ClearP M D₀ d b e₀ dsx dsy).m.1.length) (T.tag3ClearEventsP M D₀ d b e₀ dsx dsy) := by
  unfold tag3ClearP tag3ClearEventsP
  dsimp only
  have ev₁ := T.passEventsD_eventShape M D₀ (M.bigonP d) b 0 e₀
  have g₁ := T.grown_clearPassD M h (M.bigonP d) b 0 e₀
  generalize T.clearPassD M D₀ (M.bigonP d) b 0 e₀ = D₁ at ev₁ g₁ ⊢
  have ev₂ := T.passEventsD_eventShape M D₁ (M.bigonQ d) b 1 e₀
  have l₂ := (T.grown_clearPassD M (Grown.start (Λ := Λ) g₁.pos g₁.addrs) (M.bigonQ d) b 1 e₀).length_le
  have g₂ := T.grown_clearPassD M g₁ (M.bigonQ d) b 1 e₀
  generalize T.clearPassD M D₁ (M.bigonQ d) b 1 e₀ = D₂ at ev₂ l₂ g₂ ⊢
  generalize hR₂ : T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root) = R₂
  have r₂ : R₂.m.1 = D₂.m.1 := by rw [← hR₂]; rfl
  have gr₂ : Grown Λ ws₀ R₂.m := by rw [← hR₂]; exact T.grown_rotateD g₂ _ _
  have ev₃ := T.clearStepEvents_eventShapeD M R₂ (M.face (M.bigonQ d)) dsx b 2 e₀ (dsx.map R₂.root)
  have l₃ := (T.grown_clearRootD M (Grown.start (Λ := Λ) gr₂.pos gr₂.addrs) (M.face (M.bigonQ d)) dsx b 2 e₀).length_le
  have g₃ := T.grown_clearRootD M gr₂ (M.face (M.bigonQ d)) dsx b 2 e₀
  generalize T.clearRootD M R₂ (M.face (M.bigonQ d)) dsx b 2 e₀ = D₃ at ev₃ l₃ g₃ ⊢
  generalize hR₃ : T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root) = R₃
  have r₃ : R₃.m.1 = D₃.m.1 := by rw [← hR₃]; rfl
  have gr₃ : Grown Λ ws₀ R₃.m := by rw [← hR₃]; exact T.grown_rotateD g₃ _ _
  have ev₄ := T.clearStepEvents_eventShapeD M R₃ (M.face (M.bigonP d)) dsy b 3 e₀ (dsy.map R₃.root)
  have l₄ := (T.grown_clearRootD M (Grown.start (Λ := Λ) gr₃.pos gr₃.addrs) (M.face (M.bigonP d)) dsy b 3 e₀).length_le
  have g₄ := T.grown_clearRootD M gr₃ (M.face (M.bigonP d)) dsy b 3 e₀
  generalize T.clearRootD M R₃ (M.face (M.bigonP d)) dsy b 3 e₀ = D₄ at ev₄ l₄ g₄ ⊢
  rw [r₂] at l₃
  rw [r₃] at l₄
  -- the bundling of the stem of `pD`
  have ev₅ : EventShape (2 ^ (if D₄.stem (M.bigonP d) = [] then
      T.bundleRootD M (T.insertRootD M (T.rotateD D₄ (M.vertex (M.bigonP d))
        (rotateAt (D₄.root (M.bigonP d)) (D₄.legs (M.vertex (M.bigonP d))))) (M.bigonP d)
        (rotateAt (D₄.root (M.bigonP d)) (D₄.legs (M.vertex (M.bigonP d)))).tail b 4 e₀) (M.bigonP d) b 5 e₀
      else T.bundleRootD M D₄ (M.bigonP d) b 5 e₀).m.1.length) (T.tag3BundleEventsP M D₄ (M.bigonP d) b e₀) ∧
      D₄.m.1.length ≤ (if D₄.stem (M.bigonP d) = [] then
      T.bundleRootD M (T.insertRootD M (T.rotateD D₄ (M.vertex (M.bigonP d))
        (rotateAt (D₄.root (M.bigonP d)) (D₄.legs (M.vertex (M.bigonP d))))) (M.bigonP d)
        (rotateAt (D₄.root (M.bigonP d)) (D₄.legs (M.vertex (M.bigonP d)))).tail b 4 e₀) (M.bigonP d) b 5 e₀
      else T.bundleRootD M D₄ (M.bigonP d) b 5 e₀).m.1.length := by
    unfold tag3BundleEventsP
    split_ifs with hst
    · refine ⟨T.bundleRootD_eventShape M _ (M.bigonP d) b 5 e₀, ?_⟩
      exact (T.le_length_bundleChainStep _ _ _ _ _ _ _).trans' (by
        simp [insertRootD, rotateD, ReplayTable.insertStrip, ReplayTable.permCopy, Macro.replaceRegion])
    · exact ⟨T.bundleRootD_eventShape M D₄ (M.bigonP d) b 5 e₀,
        (T.le_length_bundleChainStep _ _ _ _ _ _ _).trans' (Nat.le_add_right _ _)⟩
  obtain ⟨ev₅, l₅⟩ := ev₅
  exact EventShape.append (EventShape.append (EventShape.append (EventShape.append
    (ev₁.pow_mono (by omega)) (ev₂.pow_mono (by omega))) (ev₃.pow_mono (by omega))) (ev₄.pow_mono l₅)) ev₅

/-- The clearing events of tag 3 have the event shape of the cleared state. -/
theorem tag3ClearD_eventShape (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ)
    (h : Grown Λ ws₀ D₀.m) :
    EventShape (2 ^ (T.tag3ClearD M D₀ d b e₀ dsx dsy).m.1.length) (T.tag3ClearEvents M D₀ d b e₀ dsx dsy) := by
  have evP := T.tag3ClearP_eventShape M D₀ d b e₀ dsx dsy h
  unfold tag3ClearEvents tag3ClearD tag3BundleEventsQ
  dsimp only
  generalize T.tag3ClearP M D₀ d b e₀ dsx dsy = D₅ at evP ⊢
  split_ifs with hs
  · rw [List.append_nil]
    exact evP.pow_mono (by simp [insertRootD, rotateD, ReplayTable.insertStrip, ReplayTable.permCopy,
      Macro.replaceRegion])
  · exact (evP.pow_mono ((T.le_length_bundleChainStep _ _ _ _ _ _ _).trans' (Nat.le_add_right _ _))).append
      (T.bundleCornerD_eventShape M D₅ _ b 7 e₀)

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The events of the gather of a fused disk: none, or the continuation of the one-letter wire of its vacuum. -/
theorem ownerEvents_eventShape (D : ClearData) (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : EventShape 1 (X.ownerEvents D b kk O IO Bd) := by
  unfold ownerEvents
  split
  · exact EventShape.nil _
  · exact contEvents_shape _ _ _

/-- The chord events have the event shape of one. -/
theorem chordEvents_eventShape (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) : EventShape 1 (X.chordEvents M D d b u w O rest IO) := by
  unfold chordEvents chordEventsTwo
  split_ifs
  · exact X.ownerEvents_eventShape _ _ _ _ _ _
  · exact (X.ownerEvents_eventShape _ _ _ _ _ _).append (X.ownerEvents_eventShape _ _ _ _ _ _)

end ReplayTable.FoldedExtraction

/-- The continuations of born wires of one letter onto themselves have length `1`. -/
theorem bornEvents_eventShape {Bn : List (ℕ × Word)} (h : ∀ p ∈ Bn, p.2.length = 1) :
    EventShape 1 (bornEvents Bn) := by
  intro ev hev
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hev
  refine ⟨by simp [WiringEvent.continuation], fun iv hiv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
  rcases hiv with rfl | rfl <;> exact ⟨rfl, (h p hp).le⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

/-- **The events of the clearing and the gather of a white bigon** have lengths at most two to the word program
after the gather (for Lemma 14.13). -/
theorem tag3GatherEvents_eventShape (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) (h : Grown Λ ws₀ D₀.m) (he₀ : e₀ < ws₀.length) (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ)
    (hlet₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    EventShape (2 ^ (T.tag3Gathered X M D₀ d b e₀ rest).m.1.length) (T.tag3GatherEvents X M D₀ d b e₀ rest) := by
  have gC := T.grown_tag3ClearD M D₀ d b e₀ (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d))) h he₀
  have ev₁ := T.tag3ClearD_eventShape M D₀ d b e₀ (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d))) h
  have l₂ : (T.tag3ClearedD M D₀ d b e₀).m.1.length ≤ (T.tag3GatherPre X M D₀ d b e₀ rest).1.m.1.length :=
    (X.grown_chordGatherPre M (Grown.start (Λ := Λ) gC.pos gC.addrs) d b _ _ _ _ _ hvl
      (gC.letters_le hlet₀)).length_le
  have l₃ : (T.tag3GatherPre X M D₀ d b e₀ rest).1.m.1.length ≤ (T.tag3Gathered X M D₀ d b e₀ rest).m.1.length :=
    (T.le_length_bundleChainStep _ _ _ _ _ _ _).trans' (Nat.le_add_right _ _)
  unfold tag3GatherEvents
  refine EventShape.append (EventShape.append (ev₁.pow_mono (l₂.trans l₃)) ?_) ?_
  · exact (X.chordEvents_eventShape M _ d b _ _ _ rest _).mono Nat.one_le_two_pow
  · exact T.bundleCornerD_eventShape M _ (M.bigonQ d) b _ e₀

/-- The chord step keeps the probes. -/
theorem tag3StateChord_probes (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (S : MacroState) :
    (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold S).probes = S.probes := by
  simp only [tag3StateChord]

/-- The nesting after the chord step is the nesting of its drawing. -/
theorem tag3StateChord_nesting (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (S : MacroState) :
    (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold S).nesting =
      (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold S).1.nestingOf := by
  simp only [tag3StateChord]

/-- **The events of the move on the chord** (for Lemma 14.13): the continuations of the word of `e₃`
onto the new `Y` ribbons,
of lengths at most two to the word program after the move, after events of that shape. -/
theorem tag3StateChord_eventsFrom (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (S : MacroState)
    {s₀ : MacroState} {E₀ : List WiringEvent} (hw : S.wiring = s₀.wiring ++ E₀)
    (hE₀ : EventShape (2 ^ S.1.1.length) E₀) (hs : Grown Λ ws₀ S.1) :
    ∃ E, (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold S).wiring = s₀.wiring ++ E ∧
      EventShape (2 ^ (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold S).1.1.length) E := by
  have hl : S.1.1.length ≤ (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold S).1.1.length :=
    (T.grown_tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold S.freshBase
      (Grown.start (Λ := Λ) hs.pos hs.addrs)).length_le
  refine ⟨E₀ ++ contEvents e₃ (macroWord S.1 e₃).length (chordNewYs M fringe S.freshBase d), ?_,
    (hE₀.pow_mono hl).append ?_⟩
  · show S.wiring ++ _ = _
    rw [hw, List.append_assoc]
  · exact EventShape.mono (L := (macroWord S.1 e₃).length) (contEvents_shape e₃ _ _)
      ((macroWord_length_le S.1 e₃).trans (Nat.pow_le_pow_right (by norm_num) hl))

/-- **The events of the move of tag 3** (for Lemma 14.13): after the events of the state, events
with starts `0` and lengths at
most two to the word program after the move. -/
theorem tag3State_events (X : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ)
    (wf : s.1.WellFormed) (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ)
    (hlet : ∀ n ∈ s.1.1, ∀ a b, n = .letter a b → a ≤ Λ) :
    ∃ E, (T.tag3State X M hostIn legs root stem fringe d s).wiring = s.wiring ++ E ∧
      EventShape (2 ^ (T.tag3State X M hostIn legs root stem fringe d s).1.1.length) E := by
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = clearData₀ s hostIn legs [] root stem fringe (fun _ => 0) := ⟨_, rfl⟩
  have h₀ : Grown Λ (s.1.1 ++ [.empty]) D₀.m := by
    rw [hD₀]
    have hpos : 0 < (s.1.extendWords [.empty]).1.length := by
      simp only [Macro.extendWords, List.length_append, List.length_singleton]
      omega
    have haddr : ∀ r ∈ (s.1.extendWords [.empty]).2.1, r.2 < (s.1.extendWords [.empty]).1.length := by
      intro r hr
      have := wf.addresses r hr
      simp only [Macro.extendWords, List.length_append, List.length_singleton]
      omega
    exact Grown.start hpos haddr
  have he₀ : s.1.1.length < (s.1.1 ++ [.empty] : WordProgram).length := by simp
  have hG := T.grown_tag3Gathered X M D₀ d s.freshBase s.1.1.length [] h₀ he₀ hvl (letters_append_empty hlet)
  have evG := T.tag3GatherEvents_eventShape X M D₀ d s.freshBase s.1.1.length [] h₀ he₀ hvl
    (letters_append_empty hlet)
  have hB := (T.tag3Born_size X M D₀ d s.freshBase s.1.1.length []).2
  have e₂ : (T.tag3GatherState X M D₀ d [] s).1 = (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).m := by
    unfold ReplayTable.tag3GatherState MacroState.afterBorn
    rfl
  have ew : (T.tag3GatherState X M D₀ d [] s).wiring = s.wiring ++
      (T.tag3GatherEvents X M D₀ d s.freshBase s.1.1.length [] ++
        bornEvents (T.tag3Born X M D₀ d s.freshBase s.1.1.length [])) := by
    unfold ReplayTable.tag3GatherState MacroState.afterBorn
    exact List.append_assoc _ _ _
  have hS : Grown Λ (s.1.1 ++ [.empty]) (T.tag3GatherState X M D₀ d [] s).1 := by
    rw [e₂]
    exact hG
  have hE₀ : EventShape (2 ^ (T.tag3GatherState X M D₀ d [] s).1.1.length)
      (T.tag3GatherEvents X M D₀ d s.freshBase s.1.1.length [] ++
        bornEvents (T.tag3Born X M D₀ d s.freshBase s.1.1.length [])) := by
    rw [e₂]
    exact evG.append ((bornEvents_eventShape hB).mono Nat.one_le_two_pow)
  unfold tag3State tag3StateFrom
  rw [← hD₀]
  exact T.tag3StateChord_eventsFrom M _ _ _ _ d _ _ _ _ _ _ _ ew hE₀ hS

/-- **The strand starts, the probes and the nesting record after the move of tag 3** (for Lemma 14.13): the starts
of the state and of the wires born in the gather, the probes of the state, the nesting record of the new drawing. -/
theorem tag3State_record (X : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) :
    (T.tag3State X M hostIn legs root stem fringe d s).strands = s.strands ++
        bornStarts (T.tag3Born X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
          s.1.1.length []) ∧
      (T.tag3State X M hostIn legs root stem fringe d s).probes = s.probes ∧
      (T.tag3State X M hostIn legs root stem fringe d s).nesting =
        (T.tag3State X M hostIn legs root stem fringe d s).1.nestingOf := by
  unfold tag3State tag3StateFrom
  refine ⟨?_, ?_, ?_⟩
  · rw [tag3StateChord_strands]
    unfold tag3GatherState MacroState.afterBorn
    rfl
  · rw [tag3StateChord_probes]
    unfold tag3GatherState MacroState.afterBorn
    rfl
  · exact T.tag3StateChord_nesting M _ _ _ _ d _ _ _ _ _ _ _

end ReplayTable

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState} {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The move of tag 3 keeps the numbers of the state below `B`** (Lemma 14.23) when the state
after it is a shape, `B` is
at least `5`, above its coupon labels, the labels of the record and the currents of the vacua, two to its word program,
its names and its ports: its word nodes are those of the state, the empty word and nodes grown after them; its new
events have starts `0` and lengths at most two to its word program; the wires born in the gather start at `0`; it keeps
the probes and writes the nesting record of its drawing. -/
theorem tag3State (h : s.NumbersBelow B) (h5 : 5 ≤ B) (X : T.FoldedExtraction) {M M' : LiveMap} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {d : ℕ}
    {entrance : MacroState} {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {physical' old' : List MacroVertex}
    (wf : s.1.WellFormed)
    (shape : Shape T entrance M' (T.tag3State X M hostIn legs root stem fringe d s) hostIn' legs' [] physical' old')
    (hinl : ∀ v ∈ (T.tag3State X M hostIn legs root stem fringe d s).1.2.2, ∀ l, v.1 = .inl l → l ≤ B)
    (hrec : ∀ l ∈ T.recordLabels, l ≤ B) (hvl : ∀ M ∈ X.vacLetters, M ≤ B)
    (hP : 2 ^ (T.tag3State X M hostIn legs root stem fringe d s).1.1.length ≤ B)
    (hnames : (T.tag3State X M hostIn legs root stem fringe d s).nameBound ≤ B)
    (hports : ((T.tag3State X M hostIn legs root stem fringe d s).1.2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag3State X M hostIn legs root stem fringe d s).NumbersBelow B := by
  obtain ⟨hw, -, -, he, hs, hp, -⟩ := h
  have hlen : (T.tag3State X M hostIn legs root stem fringe d s).1.1.length ≤ B := Nat.lt_two_pow_self.le.trans hP
  have hlet : ∀ n ∈ s.1.1, ∀ a b, n = .letter a b → a ≤ B := by
    intro n hn a b e
    subst e
    have := (hw _ hn).2.1
    cases b <;> simpa [wordNodeCode] using this
  have g := T.grown_tag3State X M s hostIn legs root stem fringe d wf hvl hlet
  obtain ⟨E, hwE, hE⟩ := T.tag3State_events X M s hostIn legs root stem fringe d wf hvl hlet
  obtain ⟨hst, hpr, hne⟩ := T.tag3State_record X M s hostIn legs root stem fringe d
  refine of_shape shape h5 hinl hrec hlen hnames (g.codes (by omega) le_rfl hlen ?_) ?_ ?_ ?_ ?_
  · intro nd hnd
    rcases List.mem_append.mp hnd with hnd | hnd
    · exact hw nd hnd
    · rw [List.mem_singleton] at hnd
      subst hnd
      simp [wordNodeCode]
  · intro ev hev iv hiv
    rw [hwE] at hev
    rcases List.mem_append.mp hev with hev | hev
    · exact ⟨((he ev hev).2 iv hiv).2.1, ((he ev hev).2 iv hiv).2.2⟩
    · have hiv' := (hE ev hev).2 iv hiv
      exact ⟨by rw [hiv'.1]; exact Nat.zero_le _, hiv'.2.trans hP⟩
  · intro st hst'
    rw [hst] at hst'
    rcases List.mem_append.mp hst' with hst' | hst'
    · exact (hs st hst').2
    · obtain ⟨p, hp', hst''⟩ := List.mem_flatMap.mp hst'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst''
      have := (T.tag3Born_size X M _ d s.freshBase s.1.1.length []).2 p hp'
      rw [List.mem_range, this] at hj
      show j ≤ B
      omega
  · intro e he'
    rw [hpr] at he'
    exact hp e he'
  · rw [hne]
    exact Macro.nestingOf_numbers hports

end MacroState.NumbersBelow

end SymPlGH.Record.Direct
