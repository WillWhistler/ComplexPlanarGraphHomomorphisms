module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorbRuns

/-!
# A rotation, a merging and an absorption act on the runs in series (Lemma 14.39 (d))

* A content rotated in its face (`Record.RotContent`) is a subdivision of the runs through the bent legs: every letter
  of the rotated diagram is placed at the letter of the old diagram that it goes back to (`Record.rotBackW`), an
  occurrence of a node lies on the run of an old occurrence of the same letter of the node
  (`Record.RotContent.leafOcc`), and the occurrences of the rotated diagram are chained to old occurrences moved
  (`Record.RotContent.block_back`); so it acts on the runs in series below every bound on the nodes of its program
  (`Record.RotContent.runSeriesBelow`).
* Two crossings merged into one (`Record.MergeItems`) and a crossing absorbed into a readout leaf
  (`Record.AbsorbItems`) are regroupings: they rename the letters (`runIso_merge`, `runIso_absorb`), the nodes that
  they write for the merged sides being new; so they act on the runs in series below every bound that the new nodes
  do not undercut (`Record.MergeItems.runSeriesBelow`, `Record.AbsorbItems.runSeriesBelow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## A content rotated in its face -/

section Rot

variable {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
include h

/-- **The letters of a rotated content placed at the letters they go back to.** -/
theorem Record.RotContent.seriesPlace (hr : PlusRunInvW Cat K s) (hOL : Record.OccLetters Cat K V) {N : ℕ}
    (hN : N ≤ s.program.length) : Record.SeriesPlace Cat K N s V := by
  refine ⟨fun x y => Record.WLetter Cat K V x ∧ y = Record.rotBackW Cat K s fi Y C x, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ ⟨hx, rfl⟩
    exact h.letter x hx
  · rintro x x' _ _ ⟨hx, rfl⟩ ⟨hx', rfl⟩
    refine ⟨h.linked_back, fun hl => ?_⟩
    obtain ⟨a, -, -, ha, -, hla, -, -⟩ := hr.arcs _ (h.letter x hx)
    have hfa := h.wend_fwd ha
    have h1 : Record.WLinked Cat K V x (Record.rotFwdW Cat s fi Y a) := by
      rw [h.linked_iff (fun _ _ _ => hx) hfa.1, hfa.2]; exact hla
    have h2 : Record.WLinked Cat K V x' (Record.rotFwdW Cat s fi Y a) := by
      rw [h.linked_iff (fun _ _ _ => hx') hfa.1, hfa.2]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hla
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro x hx
    exact .inl ⟨x, _, ⟨hx, rfl⟩, Relation.EqvGen.refl _⟩
  · rintro x _ ⟨hx, rfl⟩ h2
    exact (h.runTransfer hr).twoEnds hx (fun hf => hf) h2
  · intro q hq p x hx
    have hqs : q < s.program.length := lt_of_lt_of_le hq hN
    obtain ⟨u, hu, hul⟩ := h.leafOcc q hqs p x hx
    exact ⟨x, _, u, Relation.EqvGen.refl _, ⟨hOL q (by rw [h.prog]; exact hqs) p x hx, rfl⟩,
      Relation.EqvGen.symm _ _ hul, hu⟩

/-- **The chains of the old nodes of a rotated content**: every occurrence of the rotated diagram goes back to an old
occurrence, moved forward with the letters. -/
theorem Record.RotContent.seriesChainsOld {N : ℕ} (hN : N ≤ s.program.length) : Record.SeriesChainsOld Cat K N s V := by
  intro q hq _ hex
  have hqs : q < s.program.length := lt_of_lt_of_le hq hN
  obtain ⟨p, x, hx⟩ := hex
  obtain ⟨y, hy, -⟩ := h.leafOcc q hqs p x hx
  have hn : 0 < Record.itemLen Cat s q := by
    cases y with
    | content f u =>
      obtain ⟨hp, -⟩ := hy.2
      rw [itemLen_eq_qLen hqs]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp
    | side κ c k => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hy.1
  classical
  refine ⟨fun B => if hB : Record.WBlockAt Cat K V q B then Classical.choose (h.block_back hqs hn hB) else B,
    Record.rotFwdB Cat s fi Y, fun B hB => ?_, fun B B' hB hB' hst => h.step_fwd hqs hn hB hB' hst, fun B hB => ?_⟩
  · show Record.WBlockAt Cat K s q (if hB : Record.WBlockAt Cat K V q B then _ else B)
    simp only [hB, dite_true]; exact (Classical.choose_spec (h.block_back hqs hn hB)).1
  · show Record.WChainLinked Cat K V q B (Record.rotFwdB Cat s fi Y (if hB : Record.WBlockAt Cat K V q B then _ else B))
    simp only [hB, dite_true]; exact (Classical.choose_spec (h.block_back hqs hn hB)).2

/-- **A content rotated in its face acts on the runs in series** (Lemma 14.39 (d): a rotation is a subdivision), every
node of its program being old. -/
theorem Record.RotContent.runSeriesBelow (hr : PlusRunInvW Cat K s) (hOL : Record.OccLetters Cat K V) {N : ℕ}
    (hN : N ≤ s.program.length) : Record.RunSeriesBelow Cat K N s V :=
  Record.RunSeriesBelow.of_plusRunInvW (h.plusRunInvW hr) (h.seriesPlace hr hOL hN) (h.seriesChainsOld hN)
    (fun q _ => by rw [h.prog]) fun q hq hs p x hx =>
      (h.plusRunInvW hr).sharedNoOcc q (by rw [h.prog]; omega) ((h.shared q (lt_of_lt_of_le hq hN)).mpr hs) p x hx

/-- **The old occurrences of a rotated content go back**, every node of its program being old. -/
theorem Record.RotContent.oldOccBack {N : ℕ} (hN : N ≤ s.program.length) : Record.OldOccBack Cat K N s V :=
  ⟨fun q hq _ p x hx => by
    obtain ⟨y, hy, -⟩ := h.leafOcc q (lt_of_lt_of_le hq hN) p x hx
    exact ⟨y, hy⟩, fun q hq hs => (h.shared q (lt_of_lt_of_le hq hN)).mpr hs⟩

end Rot

/-! ## Two crossings merged, a crossing absorbed -/

section Merge

variable {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
  (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D)
include h

/-- **Two crossings merged act on the runs in series** (Lemma 14.39 (d): a regrouping), below every bound `N` that
the merged node `P` and its dual `D` do not undercut. -/
theorem Record.MergeItems.runSeriesBelow (hr : PlusRunInvW Cat K r) (hOL : Record.OccLetters Cat K r') {N : ℕ}
    (hN : N ≤ r.program.length) (hP : N ≤ P) (hD : N ≤ D) : Record.RunSeriesBelow Cat K N r r' :=
  Record.RunIso.runSeriesBelow (runIso_merge h) hr hN hOL fun q hq => ⟨by omega, by omega, by omega⟩

/-- **The old occurrences of two crossings merged go back**, below every bound `N` that `P` and `D` do not undercut. -/
theorem Record.MergeItems.oldOccBack {N : ℕ} (hN : N ≤ r.program.length) (hP : N ≤ P) (hD : N ≤ D) :
    Record.OldOccBack Cat K N r r' :=
  Record.RunIso.oldOccBack (runIso_merge h) fun q hq => ⟨by omega, by omega, by omega⟩

end Merge

section Absorb

variable {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
  (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P)
include h

/-- **A crossing absorbed into a readout leaf acts on the runs in series** (Lemma 14.39 (d): a regrouping), below
every bound `N` that the nodes `N₀`, `N₁` and `P` written for the absorbed string do not undercut. -/
theorem Record.AbsorbItems.runSeriesBelow (hr : PlusRunInvW Cat K r) (hOL : Record.OccLetters Cat K r') {N : ℕ}
    (hN : N ≤ r.program.length) (h₀ : N ≤ N₀) (h₁ : N ≤ N₁) (hP : N ≤ P) : Record.RunSeriesBelow Cat K N r r' :=
  Record.RunIso.runSeriesBelow (runIso_absorb h) hr hN hOL fun q hq => ⟨by omega, by omega, by omega, by omega⟩

/-- **The old occurrences of a crossing absorbed into a readout leaf go back**, below every bound `N` that `N₀`, `N₁`
and `P` do not undercut. -/
theorem Record.AbsorbItems.oldOccBack {N : ℕ} (hN : N ≤ r.program.length) (h₀ : N ≤ N₀) (h₁ : N ≤ N₁)
    (hP : N ≤ P) : Record.OldOccBack Cat K N r r' :=
  Record.RunIso.oldOccBack (runIso_absorb h) fun q hq => ⟨by omega, by omega, by omega, by omega⟩

end Absorb

end SymPlGH.Paper.Section14Record
