module

public import SymPlGH.Even.Direct.WriterStepLabels
public import SymPlGH.Even.Direct.ClearOpt
public import SymPlGH.Even.Direct.Connect

/-!
# The labels through the steps that keep the drawing

See Section 14. The corner pass of an empty path and the clearing of a bare
stem keep the drawing and write no event (`ReplayTable.passOpt`, `ReplayTable.clearOpt`). Such a step, and more
generally an extension of the word program without events, is a step in region form with an empty region, so it keeps
the labels (`ReplayTable.extendWords_labels`, `ReplayTable.sameDrawing_labels`, `ReplayTable.passOpt_nil_labels`,
`ReplayTable.clearOpt_nil_labels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A step that extends the word program and writes no event keeps the labels**: a step in region form with an
empty region. -/
theorem extendWords_labels (st : MacroState) (more : WordProgram) (rec : WiringWellFormed st.wiring)
    (wf : st.1.WellFormed) :
    RegionStep st (st.afterMove (st.1.extendWords more) []) [] more [] [] [] [] ∧
      LocalJoins T listOne tsrc st (st.afterMove (st.1.extendWords more) []) [] [] [] [] ∧
      OriginsInDrawing T st (st.afterMove (st.1.extendWords more) []) [] ∧
      NewNodeStarts T listOne tsrc st (st.afterMove (st.1.extendWords more) []) ∧
      (StripLabels T st → StripLabels T (st.afterMove (st.1.extendWords more) [])) := by
  have hd : st.1.extendWords more = (st.1.extendWords more).replaceRegion [] [] [] [] := by
    simp [Macro.replaceRegion, eraseAll]
  have h := regionStep_noEvents hd rec wf (Macro.wellFormed_extendWords st.1 wf more)
    (fun _ h => absurd h List.not_mem_nil) (fun _ _ _ _ _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
  obtain ⟨j, o, n⟩ := h.no_old T listOne tsrc (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil)
  exact ⟨h, j, o, n, fun hs => h.stripLabels hs fun _ h => absurd h List.not_mem_nil⟩

end ReplayTable

end SymPlGH.Record.Direct
