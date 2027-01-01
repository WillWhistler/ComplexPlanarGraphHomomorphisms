module

public import SymPlGH.Even.Direct.StartsLabels

/-!
# The strand starts are distinct

Lemmas 14.23 and 14.34 (every strand has one chosen start).
When the starts of a state are the positions of words `W` (`MacroState.StartsOf`), the starts on a ribbon are the
positions of its word, each once; so no start is listed twice (`MacroState.StartsOf.nodup`). With the replay history
of a terminal state (`MacroState.StartsHistory`) this gives the distinct starts of its decorated replay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The starts of a state are distinct** when they are the positions of words `W`: on every ribbon they are the
positions of its word, each once. -/
theorem MacroState.StartsOf.nodup {m : MacroState} {W : ℕ → Word} (h : m.StartsOf W) : m.strands.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro s
  have hf : (startsLabelled m.strands s.1).map Prod.snd = m.strands.filter fun x => x.1 = s.1 := by
    simp [startsLabelled, List.map_map, Function.comp_def]
  have hnd : (m.strands.filter fun x => x.1 = s.1).Nodup := by
    rw [← hf, h s.1]
    simp only [entranceLabel, List.map_map]
    refine List.Nodup.map (fun i j hij => Fin.ext ?_) (List.nodup_finRange _)
    simpa [Function.comp_def] using hij
  have hc : List.count s (m.strands.filter fun x => x.1 = s.1) = List.count s m.strands :=
    List.count_filter (by simp)
  rw [← hc]
  exact List.nodup_iff_count_le_one.mp hnd s

/-- **The starts of a state with a replay history are distinct.** -/
theorem MacroState.StartsHistory.nodup {m : MacroState} (h : m.StartsHistory) : m.strands.Nodup :=
  let ⟨_, hs, _⟩ := h
  hs.nodup

end SymPlGH.Record.Direct
