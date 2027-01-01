module

public import SymPlGH.Even.Direct.Tag4Objects
public import SymPlGH.Even.Direct.MoveNumbers
public import SymPlGH.Even.Direct.Tag2DigonNumbers

/-!
# The numbers of the state after the move of a white petal

Lemmas 14.11 and 14.23 (the count). Every writer of
the move of a white petal grows the drawing from the program of the state with the empty word: the contraction of the
stem of the leaf, the connection of the petal (the bare loop, or the pass, the clearing and the fused loop), the bundle
of the loop, the fusion of the interior with the ungluing of its factor and the fold, or the clear
(`ReplayTable.grown_tag4Write`); its events are those of the pass, of the clearing and of the bundle of the loop, of
lengths at most two to the word program after the move (`ReplayTable.tag4Events_eventShape`). So the move keeps the
numbers of the state below a bound under the conditions of `MacroState.NumbersBelow.afterBorn_of_grown`
(`MacroState.NumbersBelow.tag4State`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace Grown

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram} {m : Macro}

/-- Fusing a loop keeps a state grown. -/
theorem loopFuse (h : Grown Λ ws₀ m) (s : Bool) (ℓ₁ ℓ₂ h' a b : ℕ) (X : List ℕ) :
    Grown Λ ws₀ (T.loopFuse m s ℓ₁ ℓ₂ h' a b X) :=
  h.replaceRegion _ _ _ fun _ hp => absurd hp List.not_mem_nil

/-- The bare loop keeps a state grown. -/
theorem bareLoop (h : Grown Λ ws₀ m) (s : Bool) (ℓ₁ ℓ₂ h' a b : ℕ) (X₁ X₂ : List ℕ) :
    Grown Λ ws₀ (T.bareLoop m s ℓ₁ ℓ₂ h' a b X₁ X₂) :=
  h.replaceRegion _ _ _ fun _ hp => absurd hp List.not_mem_nil

/-- The petal connection keeps a state grown. -/
theorem petalConnect (h : Grown Λ ws₀ m) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx rb : ℕ) (Ob : List ℕ) (Lb : List StripLink) (hb : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ)
    (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' e₀ : ℕ) :
    Grown Λ ws₀ (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) := by
  unfold ReplayTable.petalConnect
  split_ifs
  · exact h.bareLoop T _ _ _ _ _ _ _ _
  · exact ((h.passOpt T _ _ _ _ _ _ _ _ _ _ _).clearOpt T _ _ _ _ _ _ _).loopFuse T _ _ _ _ _ _ _

/-- The petal front keeps a state grown. -/
theorem petalFront (h : Grown Λ ws₀ m) (s : Bool) (rv : ℕ) (Lv : List StripLink) (av bv : ℕ) (rx : ℕ)
    (Lx : List StripLink) (ax hx : ℕ) (fx fv : List FringeLeaf) (bx rb : ℕ) (Ob : List ℕ) (Lb : List StripLink)
    (hb : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' e₀ : ℕ) :
    Grown Λ ws₀ (T.petalFront m s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) :=
  (h.mergeRegion _ _ _).petalConnect T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The petal clearing keeps a state grown. -/
theorem petalClear (h : Grown Λ ws₀ m) (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ X₂ IO : List ℕ) (O : List MacroVertex) :
    Grown Λ ws₀ (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) := by
  refine h.replaceRegion _ _ _ fun p hp => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
  exact h.address_lt e

/-- The petal fold keeps a state grown. -/
theorem petalFold (h : Grown Λ ws₀ m) (s : Bool) (X : T.FoldedExtraction) (ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h' : ℕ)
    (X₁ X₂ IO : List ℕ) (O : List MacroVertex) :
    Grown Λ ws₀ (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h' X₁ X₂ IO O) := by
  unfold ReplayTable.petalFold ReplayTable.petalFoldRaw
  refine (h.replaceRegion _ _ _ fun p hp => ?_).rename _
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
  rcases hp with (rfl | ⟨e, -, rfl⟩) | rfl | rfl
  · exact h.address_lt r
  · exact h.address_lt e
  · exact h.address_lt ℓ₁
  · exact h.address_lt a

omit [Field K] [StarRing K] in
/-- **The ungluing of a first factor keeps a drawing grown with letters at most `Λ`**: its letter node copies a letter
of the program. -/
theorem unglueWriteFirst (h : Grown Λ ws₀ m) (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) (v : MacroVertex)
    (va J : Expr) (κ ω x y r : ℕ) (hy : y < m.1.length) : Grown Λ ws₀ (unglueWriteFirst m v va J κ ω x y r) := by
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

/-- **The gather of a fused interior writes a grown drawing** (for Lemma 14.13): the fusion, then
the ungluing of its factor
on the bank of the shore onto the born wire. -/
theorem grown_gatherWrite (h : Grown Λ ws₀ m) (O : List MacroVertex) (IO : List ℕ) (u : ℕ) (s : Bool) (ω r : ℕ)
    (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ) (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    Grown Λ ws₀ (X.gatherWrite m O IO u s ω r) := by
  unfold gatherWrite
  cases s
  · exact (X.grown_fuseWrite h O IO _ hvl).unglueWriteLast h₀ _ _ _ _ _ _ _ _ (X.letter_lt_fuseWrite h O IO _ _)
  · exact (X.grown_fuseWrite h O IO _ hvl).unglueWriteFirst h₀ _ _ _ _ _ _ _ _ (X.letter_lt_fuseWrite h O IO _ _)

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {Λ : ℕ} {ws₀ : WordProgram}

section Writers

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ)

/-- The swept front is grown from the program of the state with the empty word (Lemma 14.11). -/
theorem grown_tag4WriteSwept {m : Macro} (h : Grown Λ ws₀ (m.extendWords [.empty])) :
    Grown Λ ws₀ (T.tag4WriteSwept M hostIn legs root stem fringe d base m) := by
  unfold tag4WriteSwept tag4WriteFront
  dsimp only
  exact (h.permCopy T _ _).petalFront T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The bundled front is grown from the program of the state with the empty word (for Lemma 14.13). -/
theorem grown_tag4WriteLoop {m : Macro} (h : Grown Λ ws₀ (m.extendWords [.empty])) :
    Grown Λ ws₀ (T.tag4WriteLoop M hostIn legs root stem fringe d base m) :=
  (T.grown_tag4WriteSwept M hostIn legs root stem fringe d base h).bundleChainStep T _ _ _ _ _ _

/-- **The move of a white petal writes a grown drawing** (for Lemma 14.13): the swept front when the petal is
bare; else the fold of the gather of the bundled front, or the clear. -/
theorem grown_tag4Write (X : T.FoldedExtraction) {m : Macro} (h : Grown Λ ws₀ (m.extendWords [.empty]))
    (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ) (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    Grown Λ ws₀ (T.tag4Write X M hostIn legs root stem fringe d base m) := by
  have hL := T.grown_tag4WriteLoop M hostIn legs root stem fringe d base h
  unfold tag4Write
  split_ifs
  · exact T.grown_tag4WriteSwept M hostIn legs root stem fringe d base h
  · split
    · exact (X.grown_gatherWrite hL _ _ _ _ _ _ hvl h₀).petalFold T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact hL.petalClear T _ _ _ _ _ _ _ _ _ _

end Writers

section Events

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ)

/-- Off a bare petal the program of the swept front is the program of the clearing of the stem of `P_j` after the
pass of `P_i`. -/
theorem tag4WriteSwept_prog (m : Macro) (hb : ¬Tag4Bare M stem fringe d) :
    (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1 =
      (T.clearOpt (T.tag4Passed M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
        (root (M.face (M.rot d))) (stem (M.face (M.rot d))) (tag4Chain M legs root d base) (sweepName base 2 0)
        (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length).1 := by
  have hp : ¬PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) := by
    intro ⟨h₁, h₂, h₃⟩
    unfold tag4Leaves at h₁
    rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at h₁
    exact hb ⟨h₁.1, h₁.2, h₂, h₃⟩
  unfold tag4WriteSwept tag4WriteFront petalFront petalConnect
  dsimp only
  split_ifs with hp'
  · exact absurd hp' hp
  · rfl

/-- The program of the bundled front has the program of the swept front and a word per crossing of the chain of the
loop. -/
theorem le_length_tag4WriteLoop (m : Macro) :
    (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.length +
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)).length ≤
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1.length := by
  simp only [tag4WriteLoop, bundleChainStep, Macro.replaceRegion, Macro.withCross, Macro.extendWords,
    List.length_append, CoreProg.length_crossNodes]
  omega

/-- **The events of the move of a white petal** have kinds at most `4`, starts `0` and lengths at most two to the word
program after the move. -/
theorem tag4Events_eventShape (X : T.FoldedExtraction) {m : Macro} (h : Grown Λ ws₀ (m.extendWords [.empty]))
    (hvl : ∀ M ∈ X.vacLetters, M ≤ Λ) (h₀ : ∀ n ∈ ws₀, ∀ a b, n = .letter a b → a ≤ Λ) :
    EventShape (2 ^ (T.tag4Write X M hostIn legs root stem fringe d base m).1.length)
      (T.tag4Events M hostIn legs root stem fringe d base m) := by
  have pow : ∀ {a a' : ℕ}, a ≤ a' → 2 ^ a ≤ 2 ^ a' := fun h => Nat.pow_le_pow_right (by norm_num) h
  by_cases hb : Tag4Bare M stem fringe d
  · unfold tag4Events
    rw [ite_eq_left hb]
    exact EventShape.nil _
  have hL := T.grown_tag4WriteLoop M hostIn legs root stem fringe d base h
  -- the program after the move extends the program of the bundled front
  have pW : (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1.length ≤
      (T.tag4Write X M hostIn legs root stem fringe d base m).1.length := by
    unfold tag4Write
    rw [ite_eq_right hb]
    split
    · exact length_le_of_grown hL fun g =>
        (X.grown_gatherWrite g _ _ _ _ _ _ hvl (hL.letters_le h₀)).petalFold T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact length_le_of_grown hL fun g => g.petalClear T _ _ _ _ _ _ _ _ _ _
  have pL := T.le_length_tag4WriteLoop M hostIn legs root stem fringe d base m
  -- the pass and the clearing
  have hM : Grown Λ ws₀ (T.tag4Merged M hostIn legs root stem d m) := (h.permCopy T _ _).mergeRegion _ _ _
  have hP : Grown Λ ws₀ (T.tag4Passed M hostIn legs root stem fringe d base m) :=
    hM.passOpt T _ _ _ _ _ _ _ _ _ _ _
  have pS := T.tag4WriteSwept_prog M hostIn legs root stem fringe d base m hb
  have pP : (T.tag4Passed M hostIn legs root stem fringe d base m).1.length ≤
      (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.length := by
    rw [pS]
    exact length_le_of_grown hP fun g => g.clearOpt T _ _ _ _ _ _ _
  unfold tag4Events
  rw [ite_eq_right hb]
  refine EventShape.append (EventShape.append ?_ ?_) ?_
  · exact (T.passOpt_eventShape (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d))
      (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d) (linkEnd (root (M.pair d)) (stem (M.pair d)))
      (hostIn (M.pair d)) (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d)))) (hostName (M.name (M.pair d))) (sweepName base 0 0) (sweepName base 0 1)
      (sweepName base 0 2) m.1.length _ _ _ _).mono (pow (pP.trans (by omega)))
  · by_cases hl : stem (M.face (M.rot d)) = []
    · unfold clearStepEvents
      rw [ite_eq_left hl]
      exact EventShape.nil _
    · refine (clearStepEvents_eventShape _ _ _ _ _).mono (pow ?_)
      have := T.le_length_clearOpt (T.tag4Passed M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
        (root (M.face (M.rot d))) hl (tag4Chain M legs root d base) (sweepName base 2 0)
        (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length
      rw [← pS] at this
      omega
  · exact (clearEvents_eventShape _ _ _ _ _ _).mono ((crossLength_le_two_pow _ _).trans (pow (by omega)))

end Events

end ReplayTable

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState} {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The move of a white petal keeps the numbers of the state below `B`** (for Lemma 14.13) when the state
after it is a shape, `B` is at least `5`, above the currents of the vacua, its coupon labels, the labels of the record,
two to its word program, its names and its ports. -/
theorem tag4State (h : s.NumbersBelow B) (h5 : 5 ≤ B) (X : T.FoldedExtraction) {M M' : LiveMap} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {d : ℕ}
    (wf : s.1.WellFormed) (hvl : ∀ M ∈ X.vacLetters, M ≤ B) {entrance : MacroState} {hostIn' : ℕ → ℕ}
    {legs' : ℕ → List ℕ} {detached' : List (List ℕ)} {physical' old' : List MacroVertex}
    (shape : Shape T entrance M' (T.tag4State X M hostIn legs root stem fringe d s) hostIn' legs' detached' physical'
      old')
    (hinl : ∀ v ∈ (T.tag4State X M hostIn legs root stem fringe d s).1.2.2, ∀ l, v.1 = .inl l → l ≤ B)
    (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hP : 2 ^ (T.tag4State X M hostIn legs root stem fringe d s).1.1.length ≤ B)
    (hnames : (T.tag4State X M hostIn legs root stem fringe d s).nameBound ≤ B)
    (hports : ((T.tag4State X M hostIn legs root stem fringe d s).1.2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag4State X M hostIn legs root stem fringe d s).NumbersBelow B := by
  have h₀ := grown_extendWords_empty (B := B) wf
  have hlet : ∀ n ∈ s.1.1 ++ [.empty], ∀ a b, n = .letter a b → a ≤ B := by
    refine letters_append_empty fun n hn a b e => ?_
    subst e
    have := (h.1 _ hn).2.1
    cases b <;> simpa [wordNodeCode] using this
  exact h.afterBorn_of_grown h5 (T.grown_tag4Write M hostIn legs root stem fringe d s.freshBase X h₀ hvl hlet)
    (T.tag4Events_eventShape M hostIn legs root stem fringe d s.freshBase X h₀ hvl hlet)
    (T.tag4Born_words M hostIn legs root stem fringe d s.freshBase s.1 X) shape hinl hrec hP hnames hports

end MacroState.NumbersBelow

end SymPlGH.Record.Direct
