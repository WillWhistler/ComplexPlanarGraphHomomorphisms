module

public import SymPlGH.Even.Direct.StepReplay
public import SymPlGH.Even.Direct.OppositeSteps

/-!
# The replay through the steps without events

See Section 14. The steps of a writer that write no events keep labelled words that
reproduce the ribbons of old letters: an extension of the word program, a reordered COPY node and a merge keep every
name with its word; the two-leg COPY node before a corner adds a ribbon of the host letter, which is not old; the strip
on the empty word adds a leg carrying the strand letter and two wires of the empty word, which the labels reproduce when
they are empty there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **An extension of the word program keeps the replay.** -/
theorem ReplaysOn.extendWords {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (rep : ReplaysOn oldLetters m L) (h : NamesOK m) (more : WordProgram) :
    ReplaysOn oldLetters (m.extendWords more) L := by
  intro e he old
  rw [macroWord_extendWords' m h more e he] at old ⊢
  exact rep e he old

/-- **A merge keeps the replay**: it keeps every remaining name with its word. -/
theorem ReplaysOn.mergeRegion {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (rep : ReplaysOn oldLetters m L) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) :
    ReplaysOn oldLetters (m.mergeRegion R I pairs) L := by
  intro e he old
  obtain ⟨hm,hI,hS⟩ := (Macro.mem_names_mergeRegion m R I pairs e).mp he
  rw [Macro.macroWord_mergeRegion m R I pairs e hI hS] at old ⊢
  exact rep e hm old

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A reordered COPY node keeps the replay.** -/
theorem replaysOn_permCopy (m : Macro) (l l' : List ℕ) {L : ℕ → LabelledWord} (rep : ReplaysOn T.oldLetters m L) :
    ReplaysOn T.oldLetters (T.permCopy m l l') L := by
  intro e he old
  rw [T.permCopy_word] at old ⊢
  exact rep e (T.permCopy_names' m l l' e he) old

/-- **The two-leg COPY node before a corner keeps the replay**: its new ribbon carries the host letter. -/
theorem replaysOn_insertHostCopy (m : Macro) (wf : m.WellFormed) (label r bin bout u : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord m bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ m.2.1.map Prod.fst) {L : ℕ → LabelledWord}
    (rep : ReplaysOn T.oldLetters m L) :
    ReplaysOn T.oldLetters (T.insertHostCopy m label r bin bout u) L := by
  obtain ⟨-,-,-,keep,names,wu,-⟩ := T.insertHostCopy_spec m wf label r bin bout u X hn wbin nd new
  intro e he old
  rcases names e he with h | h
  · rw [(keep e h).2] at old ⊢
    exact rep e h old
  · rw [h,wu] at old
    exact absurd (old _ (List.mem_singleton_self _)) T.physicalLetters.2.2

/-- **The strip on the empty word keeps the replay** when the labels of its two wires are empty: its new leg carries
the strand letter of the leg it replaces, its wires the empty word. -/
theorem replaysOn_insertStrip (m : Macro) (wf : m.WellFormed) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (copyNode T.L (ra :: others) :: X))
    (wra : macroWord m ra = [(T.L.strand s,false)]) (new : ∀ e ∈ [ra',y,y'], e ∉ m.2.1.map Prod.fst)
    (nd : [ra',y,y'].Nodup) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) {L : ℕ → LabelledWord}
    (rep : ReplaysOn T.oldLetters m L) (fy : L y = []) (fy' : L y' = []) :
    ReplaysOn T.oldLetters (T.insertStrip m s ra ra' y y' e₀ others) L := by
  obtain ⟨-,-,-,keep,names,wra',wy,wy',-⟩ := T.insertStrip_spec m wf s ra ra' y y' e₀ others X hn wra new nd empty
    helen
  intro e he old
  rcases names e he with h | h
  · rw [(keep e h).2] at old ⊢
    exact rep e h old
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h
    · rw [h,wra'] at old
      exact absurd (old _ (List.mem_singleton_self _)) (T.strand_notOld s)
    · rw [h,wy,fy,List.map_nil]
    · rw [h,wy',fy',List.map_nil]

end ReplayTable

end SymPlGH.Record.Direct
