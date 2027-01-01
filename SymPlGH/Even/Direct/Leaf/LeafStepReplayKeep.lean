module

public import SymPlGH.Even.Direct.Leaf.LeafSteps
public import SymPlGH.Even.Direct.StepReplayKeep

/-!
# Steps that keep the leaf-labelled replay

Lemmas 14.7, 14.23, 14.34 and 14.37
(in replay retain only old letters, giving the empty word to
fresh physical legs). The two-leg COPY node before a corner (`leafReplaysOn_insertHostCopy`) and the strip on the empty
word (`leafReplaysOn_insertStrip`) keep the leaf-labelled replay: their old ribbons keep their addresses, their new legs
carry a physical letter, and the wires of the strip read the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The two-leg COPY node before a corner keeps the leaf-labelled replay**: its new ribbon carries the host letter. -/
theorem leafReplaysOn_insertHostCopy (m : Macro) (wf : m.WellFormed) (label r bin bout u : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord m bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ m.2.1.map Prod.fst) {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn T.oldLetters m L) :
    LeafReplaysOn T.oldLetters (T.insertHostCopy m label r bin bout u) L := by
  obtain ⟨-,-,-,keep,names,wu,-⟩ := T.insertHostCopy_spec m wf label r bin bout u X hn wbin nd new
  intro e he old
  rcases names e he with h | h
  · have k : (T.insertHostCopy m label r bin bout u).leafWord e = m.leafWord e :=
      Macro.leafWord_replaceRegion m _ _ [] [(u,m.address bin)] e (by simp) (fun h' => by
        simp only [List.map_cons,List.map_nil,List.mem_singleton] at h'
        exact new (h' ▸ h))
    rw [(keep e h).2] at old
    rw [k]
    exact rep e h old
  · rw [h,wu] at old
    exact absurd (old _ (List.mem_singleton_self _)) T.physicalLetters.2.2

/-- **The strip on the empty word keeps the leaf-labelled replay** when the labels of its two wires are empty: its new
leg carries the strand letter of the leg it replaces, its wires the empty word. -/
theorem leafReplaysOn_insertStrip (m : Macro) (wf : m.WellFormed) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (copyNode T.L (ra :: others) :: X))
    (wra : macroWord m ra = [(T.L.strand s,false)]) (new : ∀ e ∈ [ra',y,y'], e ∉ m.2.1.map Prod.fst)
    (nd : [ra',y,y'].Nodup) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn T.oldLetters m L) (fy : L y = []) (fy' : L y' = []) :
    LeafReplaysOn T.oldLetters (T.insertStrip m s ra ra' y y' e₀ others) L := by
  obtain ⟨-,-,-,keep,names,wra',-,-,-⟩ := T.insertStrip_spec m wf s ra ra' y y' e₀ others X hn wra new nd empty
    helen
  have ndF : ([(ra',m.address ra),(y,e₀),(y',e₀)].map Prod.fst).Nodup := by simpa using nd
  have leafE : m.1.leafWord e₀ = [] :=
    List.eq_nil_of_length_eq_zero (by rw [WordProgram.length_leafWord, empty, List.length_nil])
  intro e he old
  rcases names e he with h | h
  · have k : (T.insertStrip m s ra ra' y y' e₀ others).leafWord e = m.leafWord e :=
      Macro.leafWord_replaceRegion m _ _ [] [(ra',m.address ra),(y,e₀),(y',e₀)] e (by simp)
        (fun h' => new e (by simpa using h') h)
    rw [(keep e h).2] at old
    rw [k]
    exact rep e h old
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h
    · rw [h,wra'] at old
      exact absurd (old _ (List.mem_singleton_self _)) (T.strand_notOld s)
    · have k : (T.insertStrip m s ra ra' y y' e₀ others).leafWord y = m.1.leafWord e₀ :=
        Macro.leafWord_replaceRegion_fresh m _ _ [] _ ndF y e₀ (by simp) (fun h' => absurd h' (new y (by simp)))
      rw [h, fy, k, leafE]
    · have k : (T.insertStrip m s ra ra' y y' e₀ others).leafWord y' = m.1.leafWord e₀ :=
        Macro.leafWord_replaceRegion_fresh m _ _ [] _ ndF y' e₀ (by simp) (fun h' => absurd h' (new y' (by simp)))
      rw [h, fy', k, leafE]

end ReplayTable

end SymPlGH.Record.Direct
