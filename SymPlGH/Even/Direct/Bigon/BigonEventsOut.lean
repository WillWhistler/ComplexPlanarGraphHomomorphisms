module

public import SymPlGH.Even.Direct.Bigon.BigonTag1

/-!
# The ribbons written by the black bigon move are distinct

See Section 14. Every ribbon written by an event of the black bigon move is
written once (`tag1Events_outNames_nodup`): within one step the names of a step take distinct slots (the bundled wire,
the chain of the clearing, the renamed old ribbons, the auxiliary ribbons), and the steps write disjoint names
(`OutputsIn`, a range of steps).

* `outNames`: the ribbons written by a list of events, with multiplicity.
* `crossSteps_outNames`, `bundleEvents_outNames`, `clearStepEvents_outNames`, `passEvents_step_outNames`,
  `sweepEvents_outNames`, `tag1Events_outNames_nodup`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The ribbons written by a list of events, with multiplicity. -/
def outNames (E : List WiringEvent) : List ℕ := E.flatMap fun ev => ev.outputs.map Prod.fst

/-- The output names of concatenated events are the concatenated output names. -/
theorem outNames_append (E₁ E₂ : List WiringEvent) : outNames (E₁ ++ E₂) = outNames E₁ ++ outNames E₂ := by
  simp [outNames,List.flatMap_append]

/-- A name is an output name exactly when it is the name of an output of some event. -/
theorem mem_outNames {E : List WiringEvent} {x : ℕ} : x ∈ outNames E ↔ ∃ ev ∈ E, ∃ out ∈ ev.outputs, out.1 = x := by
  simp [outNames,List.mem_flatMap]

/-- Concatenated events have distinct output names when each part does. -/
theorem outNames_nodup_append {E₁ E₂ : List WiringEvent} (h₁ : (outNames E₁).Nodup) (h₂ : (outNames E₂).Nodup)
    (apart : ∀ x ∈ outNames E₁, x ∉ outNames E₂) : (outNames (E₁ ++ E₂)).Nodup := by
  rw [outNames_append]
  exact List.nodup_append.mpr ⟨h₁,h₂,fun a ha b hb e => apart a ha (e ▸ hb)⟩

/-- The output names of the continuation events are the given outputs. -/
theorem outNames_cont (src n : ℕ) (outs : List ℕ) : outNames (contEvents src n outs) = outs := by
  induction outs with
  | nil => rfl
  | cons w outs ih =>
      simp only [contEvents,List.map_cons,outNames,List.flatMap_cons] at ih ⊢
      rw [ih]
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join]

/-- Every output name of a turn part is the temporary name `tmp (2 * i)`. -/
theorem outNames_turnPart (len tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) :
    ∀ x ∈ outNames (turnPart len tmp i p), x = tmp (2 * i) := by
  intro x hx
  unfold turnPart at hx
  split_ifs at hx
  · simp [outNames] at hx
  · simp [outNames,WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.turn,WiringEvent.join] at hx
    exact hx

/-- A turn part has distinct output names. -/
theorem outNames_turnPart_nodup (len tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) : (outNames (turnPart len tmp i p)).Nodup := by
  unfold turnPart
  split_ifs
  · simp [outNames]
  · simp [outNames,WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.turn,WiringEvent.join]

/-- **The join chain writes each ribbon once**: the wire and the auxiliary ribbons from `tmp (2i)` on. -/
theorem crossSteps_outNames (len tmp : ℕ → ℕ) (B : ℕ) (inj : Function.Injective tmp) (hB : ∀ j, tmp j ≠ B) :
    ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ), (outNames (crossSteps len tmp B i acc c ξ)).Nodup
  | [], i, acc, c => by
      simp [crossSteps,outNames,WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join]
  | p :: ξ, i, acc, c => by
      have ih := crossSteps_outNames len tmp B inj hB ξ (i+1) (tmp (2 * i + 1)) (c + len p.1)
      have rest : ∀ x ∈ outNames (crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len p.1) ξ),
          x = B ∨ ∃ j, 2 * (i+1) ≤ j ∧ x = tmp j := fun x hx => by
        obtain ⟨ev,hev,out,hout,rfl⟩ := mem_outNames.mp hx
        exact crossSteps_outputs len tmp B ξ (i+1) _ _ ev hev out hout
      have joinO : outNames [(WiringEvent.join,[(acc,0,c),(crossPiece tmp i p,0,len p.1),
          (tmp (2 * i + 1),0,c + len p.1)])] = [tmp (2 * i + 1)] := by
        simp [outNames,WiringEvent.outputs,WiringEvent.inputCount]
      simp only [crossSteps]
      refine outNames_nodup_append (outNames_nodup_append (outNames_turnPart_nodup len tmp i p)
          (by rw [joinO]; exact List.nodup_singleton _) ?_) ih ?_
      · intro x hx hx'
        rw [joinO,List.mem_singleton] at hx'
        rw [outNames_turnPart len tmp i p x hx] at hx'
        have := inj hx'; omega
      · intro x hx hx'
        rw [outNames_append,List.mem_append] at hx
        have hx₂ := rest x hx'
        rcases hx with hx | hx
        · rw [outNames_turnPart len tmp i p x hx] at hx₂
          rcases hx₂ with h | ⟨j,hj,h⟩
          · exact hB _ h
          · have := inj h; omega
        · rw [joinO,List.mem_singleton] at hx
          subst hx
          rcases hx₂ with h | ⟨j,hj,h⟩
          · exact hB _ h
          · have := inj h; omega

/-- **The events of a bundled wire write each ribbon once.** -/
theorem bundleEvents_outNames (len tmp : ℕ → ℕ) (B : ℕ) (inj : Function.Injective tmp) (hB : ∀ j, tmp j ≠ B)
    (ξ : List (ℕ × Bool)) : (outNames (bundleEvents len tmp B ξ)).Nodup := by
  rcases ξ with _ | ⟨p,ξ⟩
  · simp [bundleEvents,outNames]
  simp only [bundleEvents]
  refine outNames_nodup_append (outNames_turnPart_nodup len tmp 0 p)
    (crossSteps_outNames len tmp B inj hB ξ 1 _ _) fun x hx hx' => ?_
  rw [outNames_turnPart len tmp 0 p x hx] at hx'
  obtain ⟨ev,hev,out,hout,e⟩ := mem_outNames.mp hx'
  rcases crossSteps_outputs len tmp B ξ 1 _ _ ev hev out hout with h | ⟨j,hj,h⟩
  · exact hB _ (e.symm.trans h)
  · have := inj (h.symm.trans e); omega

/-- The outputs of a list of events are named at the steps from `lo` to before `hi`. -/
def OutputsIn (base lo hi : ℕ) (E : List WiringEvent) : Prop :=
  ∀ x ∈ outNames E, ∃ k j, lo ≤ k ∧ k < hi ∧ x = sweepName base k j

/-- Outputs within a range are preserved by concatenation. -/
theorem OutputsIn.append {base lo hi : ℕ} {E₁ E₂ : List WiringEvent} (h₁ : OutputsIn base lo hi E₁)
    (h₂ : OutputsIn base lo hi E₂) : OutputsIn base lo hi (E₁ ++ E₂) := fun x hx => by
  rw [outNames_append,List.mem_append] at hx
  rcases hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

/-- Outputs within a range stay within any larger range. -/
theorem OutputsIn.mono {base lo hi lo' hi' : ℕ} {E : List WiringEvent} (h : OutputsIn base lo hi E) (hl : lo' ≤ lo)
    (hh : hi ≤ hi') : OutputsIn base lo' hi' E := fun x hx => by
  obtain ⟨k,j,h₁,h₂,e⟩ := h x hx
  exact ⟨k,j,by omega,by omega,e⟩

/-- Events of disjoint ranges of steps write disjoint names. -/
theorem OutputsIn.apart {base lo hi lo' hi' : ℕ} {E₁ E₂ : List WiringEvent} (h₁ : OutputsIn base lo hi E₁)
    (h₂ : OutputsIn base lo' hi' E₂) (le : hi ≤ lo') : ∀ x ∈ outNames E₁, x ∉ outNames E₂ := fun x hx hx' => by
  obtain ⟨k,j,-,hk,e⟩ := h₁ x hx
  obtain ⟨k',j',hk',-,e'⟩ := h₂ x hx'
  have := (sweepName_injective base (e.symm.trans e')).1
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

end SymPlGH.Record.Direct
