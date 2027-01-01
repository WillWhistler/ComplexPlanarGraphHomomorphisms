module

public import SymPlGH.Even.Direct.RegionStepLabels

/-!
# The strips carry equal replays

Lemma 14.23 (a strip passes the strand through an old word on
a root edge, letter for letter). The third invariant of the sweep (`StripLabels`): the two `Y` ribbons of every strip
of the drawing carry one labelled word.

A step in region form writes no ribbon of both drawings: an event writes only fresh ribbons, and a fresh ribbon with the
name of a ribbon of the drawing is no output (`RegionStep.replay_both`, `RegionStep.replay_kept`). So a strip that the
step keeps keeps its equal replays (`RegionStep.strip_kept`), and the invariant passes through the step when its new
strips carry equal replays (`RegionStep.stripLabels`); the continuation of a whole word onto a fresh ribbon carries the
labelled word (`RegionStep.replay_continued`), and a node with unflagged ports is no strip
(`ne_stripNode_of_unflagged`). A renaming of the ribbons that fixes the `Y` ribbons of the strips keeps the
invariant (`stripLabels_rename`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Invariant

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The strips carry equal replays** (Lemma 14.23: a strip passes the strand through the old word letter for letter):
the two `Y` ribbons of every strip of the drawing have one labelled word. -/
def StripLabels (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ (s : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip s) legIn yIn yOut legOut →
    replayRecord (startsLabelled p.strands) p.wiring yIn = replayRecord (startsLabelled p.strands) p.wiring yOut

/-- **A renaming of the ribbons keeps the equal replays of the strips** when it fixes their `Y` ribbons and keeps the
record. -/
theorem stripLabels_rename {s s' : MacroState} (σ : ℕ → ℕ) (hd : s'.1 = s.1.rename σ) (hst : s'.strands = s.strands)
    (hw : s'.wiring = s.wiring)
    (fixY : ∀ v ∈ s.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut → σ yIn = yIn ∧ σ yOut = yOut)
    (hs : StripLabels T s) : StripLabels T s' := by
  intro v' hv' sh legIn yIn yOut legOut hvs
  rw [hd] at hv'
  obtain ⟨⟨l, ports⟩, hv, rfl⟩ := List.mem_map.mp hv'
  rcases ports with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, _ | ⟨p₄, _ | ⟨p₅, ports⟩⟩⟩⟩⟩ <;>
    simp only [renameNode, stripNode, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, reduceCtorEq,
      and_false] at hvs
  obtain ⟨rfl, ⟨-, f₁⟩, ⟨e₂, f₂⟩, ⟨-, f₃⟩, ⟨e₄, f₄⟩, -⟩ := hvs
  obtain ⟨q₁, b₁⟩ := p₁
  obtain ⟨q₂, b₂⟩ := p₂
  obtain ⟨q₃, b₃⟩ := p₃
  obtain ⟨q₄, b₄⟩ := p₄
  simp only at f₁ f₂ f₃ f₄ e₂ e₄
  subst f₁ f₂ f₃ f₄
  have hv₀ : ((.inl (T.strip sh), [(q₁, false), (q₂, false), (q₃, false), (q₄, true)]) : MacroVertex) =
      stripNode (T.strip sh) q₁ q₂ q₄ q₃ := rfl
  obtain ⟨σ₂, σ₄⟩ := fixY _ hv sh q₁ q₂ q₄ q₃ hv₀
  rw [← e₂, ← e₄, σ₂, σ₄, hst, hw]
  exact hs _ hv sh q₁ q₂ q₄ q₃ hv₀

end Invariant

/-- **A node with unflagged ports is no strip**: a strip reads its `Y out` port flagged. -/
theorem ne_stripNode_of_unflagged {v : MacroVertex} (hv : ∀ q ∈ v.2, q.2 = false) (l legIn yIn yOut legOut : ℕ) :
    v ≠ stripNode l legIn yIn yOut legOut := by
  rintro rfl
  exact absurd (hv (yOut, true) (by simp [stripNode])) (by simp)

namespace RegionStep

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {s s' : MacroState} {E : List WiringEvent}
  {more : WordProgram} {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)} {y ym : ℕ}

/-- **A ribbon of both drawings keeps its replay**: no event writes it. -/
theorem replay_both (h : RegionStep s s' E more R R' I fresh) {e : ℕ} (he : e ∈ s'.1.ribbonNames)
    (hs : e ∈ s.1.ribbonNames) :
    replayRecord (startsLabelled s'.strands) s'.wiring e = replayRecord (startsLabelled s.strands) s.wiring e := by
  rw [h.strands, h.wiring, replayRecord_append, replayRecord_off_outputs e _ E (h.both_ribbon he hs).2]

/-- **A step in region form keeps the replays of the ports of a node of both drawings.** -/
theorem replay_kept (h : RegionStep s s' E more R R' I fresh) {v : MacroVertex} (hv : v ∈ s.1.2.2)
    (hv' : v ∈ s'.1.2.2) {e : ℕ} {b : Bool} (hq : (e, b) ∈ v.2) :
    replayRecord (startsLabelled s'.strands) s'.wiring e = replayRecord (startsLabelled s.strands) s.wiring e :=
  h.replay_both (h.wf'.ports v hv' _ hq) (h.wf.ports v hv _ hq)

/-- **The continuation of a whole word onto a fresh ribbon carries the labelled word through a step in region form.** -/
theorem replay_continued (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y ym) more R R' I fresh)
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y).length ≤ (macroWord s.1 y).length) (ne : y ≠ ym)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring ym = []) :
    replayRecord (startsLabelled s'.strands) s'.wiring ym = replayRecord (startsLabelled s.strands) s.wiring y := by
  rw [h.strands, h.wiring, replayRecord_append]
  exact (replay_slideEvents _ y ym _ hlen ne hfresh).1

/-- **A strip of both drawings keeps its equal replays.** -/
theorem strip_kept (h : RegionStep s s' E more R R' I fresh) (hs : StripLabels T s) {v : MacroVertex}
    (hv : v ∈ s.1.2.2) (hv' : v ∈ s'.1.2.2) {sh : Bool} {legIn yIn yOut legOut : ℕ}
    (hvs : v = stripNode (T.strip sh) legIn yIn yOut legOut) :
    replayRecord (startsLabelled s'.strands) s'.wiring yIn =
      replayRecord (startsLabelled s'.strands) s'.wiring yOut := by
  have hIn : (yIn, false) ∈ v.2 := by
    rw [hvs]
    simp [stripNode]
  have hOut : (yOut, true) ∈ v.2 := by
    rw [hvs]
    simp [stripNode]
  rw [h.replay_kept hv hv' hIn, h.replay_kept hv hv' hOut]
  exact hs v hv sh legIn yIn yOut legOut hvs

/-- **The strips keep equal replays through a step in region form** when the strips that it adds carry them. -/
theorem stripLabels (h : RegionStep s s' E more R R' I fresh) (hs : StripLabels T s)
    (hnew : ∀ v ∈ R', v ∉ s.1.2.2 → ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut →
        replayRecord (startsLabelled s'.strands) s'.wiring yIn =
          replayRecord (startsLabelled s'.strands) s'.wiring yOut) :
    StripLabels T s' := by
  intro v hv sh legIn yIn yOut legOut hvs
  by_cases hvS : v ∈ s.1.2.2
  · exact h.strip_kept hs hvS hv hvs
  · rw [h.nodes_eq, List.mem_append] at hv
    rcases hv with hv | hv
    · exact absurd ((eraseAll_sublist' _ _).subset hv) hvS
    · exact hnew v hv hvS sh legIn yIn yOut legOut hvs

end RegionStep

end SymPlGH.Record.Direct
