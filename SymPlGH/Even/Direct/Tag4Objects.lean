module

public import SymPlGH.Even.Direct.Tag4Names
public import SymPlGH.Even.Direct.Tag3.Tag3Objects

/-!
# The words, the events and the born wires of the move of a white petal

Lemmas 14.11 and 14.23 (the count). The move of a
white leaf petal appends the empty word, the words of the bundle of the pass, of the clearing of the stem of
`face (rot d)` and of the bundle of the loop, and at a fold the words of the fusion of the interior and the three words
of the ungluing (`ReplayTable.tag4State_wordsLength`); its events are those of the pass, of the clearing and of the
bundle of the loop (`ReplayTable.evSize_tag4Events_le`), and a fold bears one wire reading one letter
(`ReplayTable.tag4Born_length_le`, `ReplayTable.tag4Born_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Words

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro)

/-- **The words of the swept front**: the empty word, the words of the bundle of the pass and of the clearing. -/
theorem tag4WriteSwept_wordsLength :
    (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.length ≤ m.1.length +
      4 * ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum +
        2 * (stem (M.face (M.rot d))).length + 3 := by
  unfold tag4WriteSwept tag4WriteFront petalFront petalConnect
  dsimp only
  split_ifs
  · simp only [bareLoop, program_replaceRegion, Macro.mergeRegion, permCopy, Macro.extendWords,
      List.length_append, List.length_singleton]
    omega
  · have e : ((fringe (M.pair d) ++ (fringe (M.rot d)).map (FringeLeaf.renameAll (mergeRename
        (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))))).map
          fun f => f.links.length + 2).sum =
        ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum := rfl
    simp only [loopFuse, program_replaceRegion]
    refine ((T.clearOpt_grows _ _ _ _ _ _ _ _).words).trans ?_
    refine (Nat.add_le_add_right ((T.passOpt_grows _ _ _ _ _ _ _ _ _ _ _ _).words) _).trans ?_
    simp only [Macro.mergeRegion, permCopy, program_replaceRegion, Macro.extendWords, List.length_append,
      List.length_singleton]
    omega

/-- **The words of the bundled front**: those of the swept front and of the bundle of the loop. -/
theorem tag4WriteLoop_wordsLength :
    (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1.length ≤
      (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.length + 2 * (stem (M.pair d)).length + 5 := by
  have hL : (tag4LoopLinks M hostIn legs root stem fringe d base).length ≤ (stem (M.pair d)).length + 2 := by
    unfold tag4LoopLinks petalLoopLinks
    rw [List.length_append]
    have := length_passLinks_le (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (sweepName base 0 0)
      (sweepName base 0 1) (sweepName base 0 2)
    split_ifs <;> simp <;> omega
  have g := (T.bundleChainStep_grows (T.tag4WriteSwept M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
    (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base) (sweepName base 4 0)
    (sweepName base 4 1) m.1.length).words
  unfold tag4WriteLoop
  omega

/-- **The words of the folded drawing**: those of the bundled front, of the fusion of the interior and of the
ungluing. -/
theorem tag4Folded_wordsLength (X : T.FoldedExtraction) (ω : ℕ) :
    (T.tag4Folded X M hostIn legs root stem fringe d base m ω).1.length ≤
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1.length +
        (X.fuseMoreOf (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1, false)]).length + 3 := by
  unfold tag4Folded tag4WriteFold petalFold petalFoldRaw tag4Gathered FoldedExtraction.gatherWrite
  split <;>
  simp only [Macro.rename, program_replaceRegion, unglueWriteFirst, unglueWriteLast, unglueWords,
    FoldedExtraction.fuseWrite, Macro.extendWords, List.length_append, List.length_cons, List.length_nil] <;>
  omega

/-- The clear keeps the words of the bundled front. -/
theorem tag4WriteClear_wordsLength (IO : List ℕ) (O : List MacroVertex) :
    (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m).1.length =
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1.length := by
  unfold tag4WriteClear petalClear
  rfl

/-- **The events of the move of a white petal**: those of the pass, of the clearing and of the bundle of the loop. -/
theorem evSize_tag4Events_le :
    evSize (T.tag4Events M hostIn legs root stem fringe d base m) ≤
      20 * ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum +
        7 * (stem (M.face (M.rot d))).length + 3 * (legs (M.vertex (M.face (M.rot d)))).length +
          7 * (stem (M.pair d)).length + 32 := by
  have hL : (tag4LoopLinks M hostIn legs root stem fringe d base).length ≤ (stem (M.pair d)).length + 2 := by
    unfold tag4LoopLinks petalLoopLinks
    rw [List.length_append]
    have := length_passLinks_le (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (sweepName base 0 0)
      (sweepName base 0 1) (sweepName base 0 2)
    split_ifs <;> simp <;> omega
  have hOb : ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail).length ≤
      (legs (M.vertex (M.face (M.rot d)))).length := by
    rw [List.length_tail, rotateAt, List.length_rotate]
    omega
  have h₂ := evSize_clearStepEvents (T.tag4Passed M hostIn legs root stem fringe d base m) base 2
    ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail) (stem (M.face (M.rot d)))
  have h₃ := evSize_clearEvents
    (fun e => (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e).length)
    (fun j => sweepName base 4 (2 + j)) (tag4LoopLinks M hostIn legs root stem fringe d base) [] (sweepName base 4 0)
    (sweepName base 4 1)
  unfold tag4Events
  split_ifs
  · simp
  · rw [evSize_append, evSize_append, evSize_nil]
    simp only [List.length_nil] at h₃
    omega
  · rw [evSize_append, evSize_append]
    have h₁ := evSize_passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
      (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
      (sweepName base 0 1) (sweepName base 0 2)
    simp only [List.length_nil] at h₃
    omega

/-- A move of a white petal bears at most one wire. -/
theorem tag4Born_length_le (X : T.FoldedExtraction) :
    (T.tag4Born X M hostIn legs root stem fringe d base m).length ≤ 1 := by
  unfold tag4Born
  split_ifs
  · simp
  · split <;> simp

/-- The wire born at a fold reads one letter. -/
theorem tag4Born_words (X : T.FoldedExtraction) :
    ∀ p ∈ T.tag4Born X M hostIn legs root stem fringe d base m, p.2.length = 1 := by
  intro p hp
  unfold tag4Born at hp
  split_ifs at hp
  · simp at hp
  · split at hp
    · rw [List.mem_singleton] at hp
      subst hp
      rfl
    · simp at hp

end Words

/-- **The words after the move of a white petal**: the words of the state, at most four times the weights of the
passed leaves, twice the stems of `face (rot d)` and `pair d`, ten, and at a fold the words of the fusion of the
interior. -/
theorem tag4State_wordsLength (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) :
    (T.tag4State X M hostIn legs root stem fringe d s).1.1.length ≤ s.1.1.length +
      4 * ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum +
        2 * (stem (M.face (M.rot d))).length + 2 * (stem (M.pair d)).length + 11 +
          (X.fuseMoreOf (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
            [(sweepName s.freshBase 4 1, false)]).length := by
  have h₁ := T.tag4WriteSwept_wordsLength M hostIn legs root stem fringe d s.freshBase s.1
  have h₂ := T.tag4WriteLoop_wordsLength M hostIn legs root stem fringe d s.freshBase s.1
  show (T.tag4Write X M hostIn legs root stem fringe d s.freshBase s.1).1.length ≤ _
  by_cases hb : Tag4Bare M stem fringe d
  · rw [T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb]
    omega
  · cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
      rw [T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf, T.tag4WriteClear_wordsLength]
      omega
    | some ω =>
      rw [T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
      have h₃ := T.tag4Folded_wordsLength M hostIn legs root stem fringe d s.freshBase s.1 X ω
      omega

end ReplayTable

end SymPlGH.Record.Direct
