module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearSteps
public import SymPlGH.Even.Direct.StepReplayClear
public import SymPlGH.Even.Direct.Bigon.BigonEventsWF
public import SymPlGH.Even.Direct.RetireProbes
public import SymPlGH.Even.Direct.OldBasedSteps

/-!
# The record clauses of a run of steps of the clearing

Theorem 14.10 and Lemmas 14.20 and 14.23. A run of steps of the clearing
of a white bigon from the step `k₁` to the step `k₂` (`StepsRecord`): every ribbon after it is a ribbon before it with
its word, or a ribbon of a slot of the run; the old nodes after it are those before and grouping junctions reading old
words, whose ports read old letters; the word program is extended by nodes reading old and physical letters; every
ribbon of old letters keeps a port of each flag, and its word stays based at the source one; its events are a
well-formed record naming ribbons below the base or of slots before `k₂` and writing slots of the run; and the replay of
its events keeps labelled words that reproduce the ribbons of old letters, when they are empty on the slots of the run,
and leaves the later slots empty. Runs compose (`StepsRecord.trans`) and widen (`StepsRecord.widen`). The events of a
corner pass and of a bundling are named in the slots of their step (`passEvents_oneStep`, `bundleEvents_oneStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The events of the step `kk` of a corner pass of the corner of `i`: none when its interval is empty; the bundles in
the slots `1`, `2`, the renamed old ribbons from the slot `3`, the auxiliary ribbons after them. -/
def passEventsD (D : ClearData) (i b kk : ℕ) : List WiringEvent :=
  if D.fringe i = [] then [] else
    passEvents (fun e => (macroWord D.m e).length)
      (fun j => sweepName b kk (3 + ((D.fringe i).flatMap leafOld).length + j))
      (passName b kk 3 ((D.fringe i).flatMap leafOld)) (D.fringe i) (sweepName b kk 1) (sweepName b kk 2)

/-- The events of the step `kk` of a bundling of the chain `links`: the bundles in the slots `3`, `4`, the auxiliary
ribbons from the slot `5`. -/
def bundleEventsD (m : Macro) (links : List StripLink) (b kk : ℕ) : List WiringEvent :=
  clearEvents (fun e => (macroWord m e).length) (fun j => sweepName b kk (5 + j)) links [] (sweepName b kk 3)
    (sweepName b kk 4)

/-- **The events of a corner pass named in one step** (Section 14): a well-formed record naming the old ribbons of the
passed leaves and the slots of the step, writing the slots of the step. -/
theorem passEvents_oneStep (len : ℕ → ℕ) (b k : ℕ) (fs : List FringeLeaf) (ndOld : (fs.flatMap leafOld).Nodup)
    (old : ∀ e ∈ fs.flatMap leafOld, e < b ∨ ∃ k' j, k' < k ∧ e = sweepName b k' j) :
    WiringWellFormed (passEvents len (fun j => sweepName b k (3 + (fs.flatMap leafOld).length + j))
      (passName b k 3 (fs.flatMap leafOld)) fs (sweepName b k 1) (sweepName b k 2)) ∧
    NamesBefore b (k + 1) (passEvents len (fun j => sweepName b k (3 + (fs.flatMap leafOld).length + j))
      (passName b k 3 (fs.flatMap leafOld)) fs (sweepName b k 1) (sweepName b k 2)) ∧
    OutputsFrom b k (passEvents len (fun j => sweepName b k (3 + (fs.flatMap leafOld).length + j))
      (passName b k 3 (fs.flatMap leafOld)) fs (sweepName b k 1) (sweepName b k 2)) := by
  set olds := fs.flatMap leafOld with holds
  have inj : ∀ {a c d e : ℕ}, sweepName b a c = sweepName b d e → a = d ∧ c = e := fun h => sweepName_injective b h
  have idx : ∀ e ∈ olds, olds.idxOf e < olds.length := fun e he => List.idxOf_lt_length_of_mem he
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ olds := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  have oldK : ∀ e ∈ olds, e < b ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName b k' j := fun e he =>
    (old e he).imp_right fun ⟨k', j, hk, e'⟩ => ⟨k', j, by omega, e'⟩
  refine ⟨?_, ?_, ?_⟩
  · refine wiringWellFormed_passEvents len _ _ (fun a c h => by have := (inj h).2; omega) fs _ _
      (fun h => by have := (inj h).2; omega) (?_)
      (fun j => ⟨fun h => by have := (inj h).2; omega, fun h => by have := (inj h).2; omega,
        fun e he => ⟨fun h => ne_sweepName_of_before (old e he) _ h.symm, fun h => ?_⟩⟩)
      (fun e he => ⟨fun h => ne_sweepName_of_before (old e he) _ h.symm,
        fun h => ne_sweepName_of_before (old e he) _ h.symm, fun h => by
          have := (inj h).2; omega, fun h => by have := (inj h).2; omega,
        fun e' he' h => ne_sweepName_of_before (old e' he') _ h.symm⟩)
    · exact ndOld.map_on fun x hx y _ e => passName_injOn b k 3 olds hx e
    · have := (inj h).2
      have := idx e he
      omega
  · intro ev hev iv hiv
    simp only [passEvents, List.mem_append] at hev
    rcases hev with (h | h) | h
    · rcases bundleEvents_names _ _ _ _ ev h iv hiv with h' | ⟨p, hp, h'⟩ | ⟨j, h'⟩
      · exact Or.inr ⟨k, 1, by omega, h'⟩
      · rw [h']; exact oldK _ (crossMem p hp)
      · exact Or.inr ⟨k, _, by omega, h'⟩
    · simp [contEvents] at h; subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl
      · exact Or.inr ⟨k, 1, by omega, rfl⟩
      · exact Or.inr ⟨k, 2, by omega, rfl⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl
      · exact oldK e he
      · exact Or.inr ⟨k, _, by omega, rfl⟩
  · intro ev hev out hout
    rcases passEvents_outputs _ _ _ _ _ _ ev hev out hout with h | h | h | ⟨j, h⟩
    · exact ⟨k, 1, le_rfl, h⟩
    · exact ⟨k, 2, le_rfl, h⟩
    · obtain ⟨e, -, h'⟩ := List.mem_map.mp h
      exact ⟨k, _, le_rfl, h'.symm⟩
    · exact ⟨k, _, le_rfl, h⟩

/-- **The events of a bundling named in one step** (Section 14): a well-formed record naming the crossed ribbons and the
slots of the step, writing the slots of the step. -/
theorem bundleEvents_oneStep (m : Macro) (links : List StripLink) (b k : ℕ)
    (cross : ∀ p ∈ chainCross links, p.1 < b ∨ ∃ k' j, k' < k ∧ p.1 = sweepName b k' j) :
    WiringWellFormed (bundleEventsD m links b k) ∧ NamesBefore b (k + 1) (bundleEventsD m links b k) ∧
      OutputsFrom b k (bundleEventsD m links b k) := by
  have inj : ∀ {a c d e : ℕ}, sweepName b a c = sweepName b d e → a = d ∧ c = e := fun h => sweepName_injective b h
  have mid : chainMiddles ([] : List (ℕ × ℕ × ℕ)) = [] := rfl
  have outs : ∀ w ∈ sweepName b k 3 :: (chainMiddles ([] : List (ℕ × ℕ × ℕ)) ++ [sweepName b k 4]),
      w = sweepName b k 3 ∨ w = sweepName b k 4 := by
    intro w hw; simpa [mid] using hw
  refine ⟨?_, ?_, ?_⟩
  · refine wiringWellFormed_clearEvents _ _ (fun a c h => by have := (inj h).2; omega) links _ _ _
      (List.nodup_cons.mpr ⟨fun h => by
        simp only [mid, List.nil_append, List.mem_singleton] at h; have := (inj h).2; omega, by simp [mid]⟩)
      (fun j => ⟨fun w hw h => ?_, fun p hp h => ne_sweepName_of_before (cross p hp) _ h.symm⟩)
      (fun w hw p hp h => ?_)
    · rcases outs w hw with rfl | rfl <;> (have := (inj h).2; omega)
    · rcases outs w hw with rfl | rfl
      · exact ne_sweepName_of_before (cross p hp) 3 h.symm
      · exact ne_sweepName_of_before (cross p hp) 4 h.symm
  · intro ev hev iv hiv
    unfold bundleEventsD clearEvents at hev
    rcases List.mem_append.mp hev with h | h
    · rcases bundleEvents_names _ _ _ _ ev h iv hiv with h' | ⟨p, hp, h'⟩ | ⟨j, h'⟩
      · exact Or.inr ⟨k, 3, by omega, h'⟩
      · rw [h']; exact (cross p hp).imp_right fun ⟨k', j, hk, e'⟩ => ⟨k', j, by omega, e'⟩
      · exact Or.inr ⟨k, _, by omega, h'⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl
      · exact Or.inr ⟨k, 3, by omega, rfl⟩
      · simp only [mid, List.nil_append, List.mem_singleton] at hw
        exact Or.inr ⟨k, 4, by omega, hw⟩
  · intro ev hev out hout
    rcases clearEvents_outputs _ _ _ _ _ _ ev hev out hout with h | ⟨j, h⟩
    · rcases outs _ h with h' | h'
      · exact ⟨k, 3, le_rfl, h'⟩
      · exact ⟨k, 4, le_rfl, h'⟩
    · exact ⟨k, _, le_rfl, h⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The record clauses of a run of steps of the clearing** from the step `k₁` to the step `k₂`, with events `E`, over
the word program `ws` of the state before the move and the empty word `e₀`. -/
structure StepsRecord (ws : WordProgram) (e₀ b k₁ k₂ : ℕ) (D D' : ClearData) (E : List WiringEvent) : Prop where
  kept : ∀ e ∈ D'.m.2.1.map Prod.fst, (e ∈ D.m.2.1.map Prod.fst ∧ macroWord D'.m e = macroWord D.m e) ∨
    ∃ k j, k₁ ≤ k ∧ k < k₂ ∧ e = sweepName b k j
  olds : ∃ J : List MacroVertex, D'.old = D.old ++ J ∧
    ∀ v ∈ J, T.OldJunction e₀ D'.m v ∧ ∀ p ∈ v.2, ∀ x ∈ macroWord D'.m p.1, x.1 ∈ T.oldLetters
  prog : ∃ more : WordProgram, D'.m.1 = D.m.1 ++ more ∧ ∀ n ∈ more, NodeLetters ws T.LetterOK n
  opposite : OldOpposite T.oldLetters D.m → OldOpposite T.oldLetters D'.m
  based : T.OldBased D.m → T.OldBased D'.m
  wf : WiringWellFormed E
  names : NamesBefore b k₂ E
  outputs : OutputsFrom b k₁ E
  replay : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters D.m L → (∀ k j, k₁ ≤ k → L (sweepName b k j) = []) →
    ReplaysOn T.oldLetters D'.m (replayRecord L E) ∧ ∀ k j, k₂ ≤ k → replayRecord L E (sweepName b k j) = []

/-- The empty run. -/
theorem StepsRecord.refl (ws : WordProgram) (e₀ b k : ℕ) (D : ClearData) : T.StepsRecord ws e₀ b k k D D [] where
  kept := fun _ he => Or.inl ⟨he, rfl⟩
  olds := ⟨[], by simp, fun _ hv => absurd hv List.not_mem_nil⟩
  prog := ⟨[], by simp, fun _ hn => absurd hn List.not_mem_nil⟩
  opposite := id
  based := id
  wf := wiringWellFormed_nil
  names := fun _ hev => absurd hev List.not_mem_nil
  outputs := fun _ hev => absurd hev List.not_mem_nil
  replay := fun _ rep fresh => ⟨rep, fresh⟩

/-- A run between two steps is a run between any earlier and any later step. -/
theorem StepsRecord.widen {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {D D' : ClearData} {E : List WiringEvent}
    (h : T.StepsRecord ws e₀ b k₁ k₂ D D' E) {k₀ k₃ : ℕ} (h₀ : k₀ ≤ k₁) (h₃ : k₂ ≤ k₃) :
    T.StepsRecord ws e₀ b k₀ k₃ D D' E where
  kept := fun e he => (h.kept e he).imp_right fun ⟨k, j, a, c, e'⟩ => ⟨k, j, by omega, by omega, e'⟩
  olds := h.olds
  prog := h.prog
  opposite := h.opposite
  based := h.based
  wf := h.wf
  names := fun ev hev iv hiv => (h.names ev hev iv hiv).imp_right fun ⟨k, j, a, e'⟩ => ⟨k, j, by omega, e'⟩
  outputs := fun ev hev out hout => by
    obtain ⟨k, j, a, e'⟩ := h.outputs ev hev out hout
    exact ⟨k, j, by omega, e'⟩
  replay := fun L rep fresh => by
    obtain ⟨r, f⟩ := h.replay L rep fun k j hk => fresh k j (by omega)
    exact ⟨r, fun k j hk => f k j (by omega)⟩

/-- **Runs compose** (Section 14): the second run keeps the words at the ports of the junctions of the first, which are
ribbons named before its slots. -/
theorem StepsRecord.trans {M : LiveMap} {ws : WordProgram} {e₀ b k₁ k₂ k₃ : ℕ} {D D' D'' : ClearData}
    {E E' : List WiringEvent} (h₁ : T.StepsRecord ws e₀ b k₁ k₂ D D' E) (h₂ : T.StepsRecord ws e₀ b k₂ k₃ D' D'' E')
    (hk : k₁ ≤ k₂) (hk' : k₂ ≤ k₃) (W' : D'.Written T M) (W'' : D''.Written T M) (sl : SlotsBelow b k₂ D'.m) :
    T.StepsRecord ws e₀ b k₁ k₃ D D'' (E ++ E') where
  kept := fun e he => by
    rcases h₂.kept e he with ⟨he', hw⟩ | ⟨k, j, a, c, e'⟩
    · rcases h₁.kept e he' with ⟨he'', hw'⟩ | ⟨k, j, a, c, e'⟩
      · exact Or.inl ⟨he'', hw.trans hw'⟩
      · exact Or.inr ⟨k, j, a, by omega, e'⟩
    · exact Or.inr ⟨k, j, by omega, c, e'⟩
  olds := by
    obtain ⟨J₁, e₁, hJ₁⟩ := h₁.olds
    obtain ⟨J₂, e₂, hJ₂⟩ := h₂.olds
    obtain ⟨more, hmore, -⟩ := h₂.prog
    refine ⟨J₁ ++ J₂, by rw [e₂, e₁, List.append_assoc], fun v hv => ?_⟩
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨oj, op⟩ := hJ₁ v hv
      refine ⟨oj.extend T ⟨more, hmore⟩, fun p hp x hx => ?_⟩
      have v' : v ∈ D'.old := by rw [e₁]; exact List.mem_append_right _ hv
      have v'' : v ∈ D''.old := by rw [e₂]; exact List.mem_append_left _ v'
      have in' : p.1 ∈ D'.m.2.1.map Prod.fst :=
        W'.wf.ports v (W'.nodes.symm.subset (List.mem_append_right _ v')) p hp
      have in'' : p.1 ∈ D''.m.2.1.map Prod.fst :=
        W''.wf.ports v (W''.nodes.symm.subset (List.mem_append_right _ v'')) p hp
      rcases h₂.kept p.1 in'' with ⟨-, hw⟩ | ⟨k, j, a, -, e'⟩
      · rw [hw] at hx; exact op p hp x hx
      · exact absurd e' (ne_sweepName_of_before ((sl _ in').imp_right fun ⟨k', j', hk'', e''⟩ =>
          ⟨k', j', by omega, e''⟩) j)
    · exact hJ₂ v hv
  prog := by
    obtain ⟨more₁, e₁, ok₁⟩ := h₁.prog
    obtain ⟨more₂, e₂, ok₂⟩ := h₂.prog
    refine ⟨more₁ ++ more₂, by rw [e₂, e₁, List.append_assoc], fun n hn => ?_⟩
    rcases List.mem_append.mp hn with hn | hn
    · exact ok₁ n hn
    · exact ok₂ n hn
  opposite := fun opp => h₂.opposite (h₁.opposite opp)
  based := fun hb => h₂.based (h₁.based hb)
  wf := wiringWellFormed_append_steps b k₂ E E' h₁.wf h₂.wf h₁.names h₂.outputs
  names := fun ev hev iv hiv => by
    rcases List.mem_append.mp hev with h | h
    · exact (h₁.names ev h iv hiv).imp_right fun ⟨k, j, a, e'⟩ => ⟨k, j, by omega, e'⟩
    · exact h₂.names ev h iv hiv
  outputs := fun ev hev out hout => by
    rcases List.mem_append.mp hev with h | h
    · exact h₁.outputs ev h out hout
    · obtain ⟨k, j, a, e'⟩ := h₂.outputs ev h out hout
      exact ⟨k, j, by omega, e'⟩
  replay := fun L rep fresh => by
    obtain ⟨r₁, f₁⟩ := h₁.replay L rep fresh
    obtain ⟨r₂, f₂⟩ := h₂.replay _ r₁ f₁
    rw [replayRecord_append]
    exact ⟨r₂, f₂⟩

end ReplayTable

end SymPlGH.Record.Direct
