module

public import SymPlGH.Paper.Section14RecordPlusRunsChainLetterWalk

/-!
# Readers as the starts of the chains of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.23)

A public start found by a search is the target letter of a reader or of a selection, or a cut start: the first letter
`(o, |s|)` of the target of a transport. Every transport of `D⁺` is read at once: its output current is the source
letter `(o + 1, 0)` of a reader at the next leaf. So a cut start is replaced by that reader (`Record.bankWalk`): its
target letter `(o + 1, 1)`, the passage of the reader, and the band back to `(o, |s|)`. `Record.normStart` does this
once for any start and chain; the start is then always a letter that carries a variable (`Record.normStart_sound`), and
its label is that variable (`Record.startLabel`).

The **start of the leaf of its own of a word node** (`Record.extraWalk`): at a table, the reader of its output; at a
bend, the bounded search for its letter (`Record.letterWalk`), normalised. `Record.extraSeed` is the start and
`Record.extraSteps` the chain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

variable {Cat K r}

/-! ## Soundness -/

theorem Record.isReadAt_spec {o : ℕ} (h : Record.isReadAt Cat K r o = true) :
    ∃ a, (o, CExpr.read a) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
  unfold Record.isReadAt at h
  split at h
  · rename_i o' a he
    have hm := List.mem_of_find?_eq_some he
    have h1 : o' = o := by simpa using List.find?_some he
    subst h1
    exact ⟨a, hm⟩
  · cases h

/-- **The reader after a transport is a start with a chain to the letter.** -/
theorem Record.bankWalk_sound {o m : ℕ} {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.bankWalk Cat K r o m = some (x₀, steps)) :
    (x₀, varIndex (Record.plusD Cat K r) (o + 1)) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps (o, m) := by
  unfold Record.bankWalk at h
  split at h
  · rename_i hr
    obtain ⟨a, ha⟩ := Record.isReadAt_spec hr
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hp1 : p.1 = (o, m) := by simpa using List.find?_some hp
    have hmem := List.mem_of_find?_eq_some hp
    refine ⟨mem_varLetters_read ha, ⟨a, Or.inl ha⟩, rfl, ?_⟩
    have hl : ListedChain (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) (o + 1, 0) [p.2] (o, m) :=
      ⟨p.1, by simpa using hmem, hp1⟩
    exact startChainOK_of_listed hl
  · cases h

theorem Record.isVarLetter_spec {x : ℕ × ℕ} (h : Record.isVarLetter Cat K r x = true) :
    (x, Record.startLabel Cat K r x) ∈ varLetters (Record.plusD Cat K r) 0 0 := by
  unfold Record.isVarLetter at h
  obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp h
  have hpx' : p.1 = x := by simpa using hpx
  unfold Record.startLabel
  cases hl : (varLetters (Record.plusD Cat K r) 0 0).find? (fun p => p.1 == x) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hl p hp
      simp [hpx'] at this
  | some q =>
      simp only [Option.map_some, Option.getD_some]
      have hq := List.mem_of_find?_eq_some hl
      have hq1 : q.1 = x := by simpa using List.find?_some hl
      rw [← hq1]
      exact hq

/-- **The normalised start carries a variable, its label, with a chain to the same letter.** -/
theorem Record.normStart_sound {w : (ℕ × ℕ) × List StartStep} {target : ℕ × ℕ}
    (hw : Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) w.1 w.2 target)
    {x₀ : ℕ × ℕ} {steps : List StartStep} (h : Record.normStart Cat K r w = some (x₀, steps)) :
    (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps target := by
  unfold Record.normStart at h
  split at h
  · rename_i hv
    cases h
    exact ⟨Record.isVarLetter_spec hv, hw⟩
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨h1, h2⟩ := Record.bankWalk_sound (show Record.bankWalk Cat K r w.1.1 w.1.2 = some (b.1, b.2) from hb)
    refine ⟨?_, startChainOK_append ⟨w.1, h2, hw⟩⟩
    have hv : Record.isVarLetter Cat K r b.1 = true := by
      unfold Record.isVarLetter
      exact List.any_eq_true.mpr ⟨_, h1, by simp⟩
    exact Record.isVarLetter_spec hv

/-- **The normalised start of the ribbon of a letter node** carries a variable, its label, with a chain to the first
end of the ribbon. -/
theorem Record.startWalkN_sound {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {C : Chain} (hC : Record.chainOfF Cat K r ℓ = some C) {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.startWalkN Cat K r ℓ = some (x₀, steps)) :
    (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps
        (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) := by
  obtain ⟨w, hw, hn⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, hc⟩ := Record.startWalk_sound hℓ hlet hC hw
  exact Record.normStart_sound hc hn

/-- **What the search for the start of the leaf of its own returns** is a letter that carries a variable, its label,
with a chain to the letter of the leaf. -/
theorem Record.extraWalk_sound {e : ℕ × ℕ × CExpr P.R.signature} {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.extraWalk Cat K r e = some (x₀, steps)) :
    (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps
        (Record.extraTarget Cat K r e) := by
  obtain ⟨o, d⟩ := e.2
  unfold Record.extraWalk at h
  split at h
  · rename_i l s t hJ
    obtain ⟨h1, h2⟩ := Record.bankWalk_sound h
    have hv : Record.isVarLetter Cat K r x₀ = true := by
      unfold Record.isVarLetter
      exact List.any_eq_true.mpr ⟨_, h1, by simp⟩
    refine ⟨Record.isVarLetter_spec hv, ?_⟩
    have ht : Record.extraTarget Cat K r e = (e.2.1, (portWordAt (Record.tws Cat K r) s).length) := by
      simp [Record.extraTarget, hJ]
    rw [ht]; exact h2
  · rename_i hJ
    obtain ⟨w, hw, hn⟩ := Option.bind_eq_some_iff.mp h
    have ht : Record.extraTarget Cat K r e = (e.2.1, 0) := by
      unfold Record.extraTarget; split
      · rename_i l s t h'; exact absurd h' (hJ l s t)
      · rfl
    rw [ht]
    obtain ⟨-, hc⟩ := Record.letterWalk_sound hw
    exact Record.normStart_sound hc hn

end SymPlGH.Paper.Section14Record
