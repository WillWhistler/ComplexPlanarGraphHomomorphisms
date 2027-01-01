module

public import SymPlGH.Paper.Section14RecordPlusRunsInvW

/-!
# Two records with the same diagram (Lemma 14.40)

The runs of the diagram of a record see the record only through its program, the number of its faces, the expansions
with markers of the contents, the letters of the readings, the crossings and readout leaves of the trees with their
passages, the legs of the local tensors at the markers and the shared leaves. A record `r'` that agrees with `r` on
all of these, its shared leaves being shared leaves of `r` (`Record.SameDiagram`), has the same letters, joins, ends,
occurrences and chains, and it keeps the runs of the diagram of `r` (`Record.SameDiagram.plusRunInvW`): a leaf shared
in `r` and not in `r'` has no occurrence in either. So, for instance, appending expressions to a record, the contents
and the legs at their markers staying, keeps the runs of the diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **Two records with the same diagram** (see the head of the file). -/
structure Record.SameDiagram (r r' : Record) : Prop where
  program : r'.program = r.program
  len : r'.faces.length = r.faces.length
  tag : ∀ f, Record.nodeTagged Cat K r' (Record.faceContent r' f) = Record.nodeTagged Cat K r (Record.faceContent r f)
  slots : ∀ f, Record.readingSlots Cat r' f = Record.readingSlots Cat r f
  crossings : Record.crossingItems r' = Record.crossingItems r
  readouts : Record.readoutItems r' = Record.readoutItems r
  invs : Record.crossingInvs r' = Record.crossingInvs r
  leaf : ∀ f < r.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
    Record.markerLeaf Cat r' e = Record.markerLeaf Cat r e
  starts : ∀ f < r.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
    Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
      Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2
  aux : ∀ f < r.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
    Record.markerAux Cat K r' e = Record.markerAux Cat K r e
  shared : ∀ q, Record.SharedLeaf K r' q → Record.SharedLeaf K r q

variable {Cat K}

namespace Record.SameDiagram

variable {r r' : Record} (h : Record.SameDiagram Cat K r r')
include h

theorem itemLen : Record.itemLen Cat r' = Record.itemLen Cat r := by
  funext q; unfold Record.itemLen; rw [h.program]

theorem readoutPairs : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d off
  induction d generalizing p off with
  | zero => rfl
  | succ d ih =>
    simp only [Record.readoutPairs, h.program, h.itemLen, ih]

theorem sideDual : Record.sideDual r' = Record.sideDual r := by
  funext κ c; unfold Record.sideDual; rw [h.invs]

theorem wLetter : Record.WLetter Cat K r' = Record.WLetter Cat K r := by
  funext x; cases x <;> simp only [Record.WLetter, h.program, h.len, h.tag, h.crossings, h.readouts, h.itemLen]

theorem wJoin : Record.WJoin Cat K r' = Record.WJoin Cat K r := by
  funext x y
  cases x <;> cases y <;>
    simp only [Record.WJoin, h.program, h.len, h.tag, h.slots, h.crossings, h.readouts, h.itemLen, h.readoutPairs]

theorem wLinked : Record.WLinked Cat K r' = Record.WLinked Cat K r := by
  unfold Record.WLinked; rw [h.wJoin]

theorem wEnd : Record.WEnd Cat K r' = Record.WEnd Cat K r := by
  funext x; cases x <;> simp only [Record.WEnd, h.len, h.tag, h.readouts, h.itemLen, h.readoutPairs]

theorem wAuxEnd {f : ℕ} (hf : f < r.faces.length) (y : ℕ × ℕ) :
    Record.WAuxEnd Cat K r' f y ↔ Record.WAuxEnd Cat K r f y := by
  unfold Record.WAuxEnd
  rw [h.tag]
  constructor
  · rintro ⟨e, he, hy, ha⟩; exact ⟨e, he, hy, by rw [← h.aux f hf e he]; exact ha⟩
  · rintro ⟨e, he, hy, ha⟩; exact ⟨e, he, hy, by rw [h.aux f hf e he]; exact ha⟩

theorem wStart {f : ℕ} (hf : f < r.faces.length) (y : ℕ × ℕ) :
    Record.WStart Cat K r' f y ↔ Record.WStart Cat K r f y := by
  unfold Record.WStart
  rw [h.tag]
  constructor
  · rintro ⟨e, he, hy, ha⟩; exact ⟨e, he, hy, by rw [← h.starts f hf e he]; exact ha⟩
  · rintro ⟨e, he, hy, ha⟩; exact ⟨e, he, hy, by rw [h.starts f hf e he]; exact ha⟩

theorem wSideAux : Record.WSideAux Cat r' = Record.WSideAux Cat r := by
  funext κ k; simp only [Record.WSideAux, h.readouts, h.itemLen, h.readoutPairs, h.program]

theorem wSideStart : Record.WSideStart Cat r' = Record.WSideStart Cat r := by
  funext κ k; simp only [Record.WSideStart, h.readouts, h.itemLen, h.readoutPairs, h.program]

theorem wOcc : Record.WOcc Cat K r' = Record.WOcc Cat K r := by
  funext q p x
  cases x <;> simp only [Record.WOcc, h.program, h.len, h.tag, h.crossings, h.readouts, h.itemLen, h.sideDual]

theorem wBlockAt : Record.WBlockAt Cat K r' = Record.WBlockAt Cat K r := by
  funext q B
  cases B <;> simp only [Record.WBlockAt, h.program, h.len, h.tag, h.crossings, h.readouts, h.sideDual]

theorem wLetterB : Record.wLetter Cat r' = Record.wLetter Cat r := by
  funext q B p; cases B <;> simp only [Record.wLetter, h.program, h.itemLen]

theorem wStep : Record.WStep Cat K r' = Record.WStep Cat K r := by
  funext q B B'
  cases B <;> cases B' <;> simp only [Record.WStep, h.program, h.tag, h.itemLen, h.wJoin, h.wLetterB]

theorem wChainLinked : Record.WChainLinked Cat K r' = Record.WChainLinked Cat K r := by
  unfold Record.WChainLinked; rw [h.wBlockAt, h.wStep]

theorem markersEq (f : ℕ) : markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) =
    markers (Record.nodeTagged Cat K r (Record.faceContent r f)) := by rw [h.tag]

/-- **A record with the same diagram keeps the runs of the diagram.** -/
theorem plusRunInvW (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' := by
  obtain ⟨codes, arcs, starts, sharedNoOcc, chains, ribbons, leafWires⟩ := hr
  have noOcc : ∀ q < r.program.length, ¬ Record.SharedLeaf K r' q → Record.SharedLeaf K r q →
      ∀ p x, ¬ Record.WOcc Cat K r' q p x := by
    intro q hq _ hs p x hx
    rw [h.wOcc] at hx
    exact sharedNoOcc q hq hs p x hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' e e' he he' hf hf' hc
    rw [h.markersEq] at he he'
    rw [h.len] at hf hf'
    exact codes f f' e e' he he' hf hf' hc
  · rw [h.wLetter, h.wEnd, h.wLinked]; exact arcs
  · intro x hx hex
    rw [h.wLetter] at hx
    rw [h.wLinked] at hex ⊢
    have hex' : (∃ f y, f < r.faces.length ∧ Record.WAuxEnd Cat K r f y ∧ Record.WLinked Cat K r x (.content f y)) ∨
        (∃ κ k, Record.WSideAux Cat r κ k ∧ Record.WLinked Cat K r x (.side κ 2 k)) := by
      rcases hex with ⟨f, y, hf, ha, hl⟩ | ⟨κ, k, ha, hl⟩
      · rw [h.len] at hf
        exact .inl ⟨f, y, hf, (h.wAuxEnd hf y).mp ha, hl⟩
      · rw [h.wSideAux] at ha
        exact .inr ⟨κ, k, ha, hl⟩
    obtain ⟨a, ⟨ha, hl⟩, hu⟩ := starts x hx hex'
    have conv : ∀ b : WPos, (((∃ f y, b = .content f y ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y) ∨
        (∃ κ k, b = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) ↔
        ((∃ f y, b = .content f y ∧ f < r.faces.length ∧ Record.WStart Cat K r f y) ∨
        (∃ κ k, b = .side κ 2 k ∧ Record.WSideStart Cat r κ k))) := by
      intro b
      rw [h.wSideStart, h.len]
      constructor
      · rintro (⟨f, y, rfl, hf, hs⟩ | hs)
        · exact .inl ⟨f, y, rfl, hf, (h.wStart hf y).mp hs⟩
        · exact .inr hs
      · rintro (⟨f, y, rfl, hf, hs⟩ | hs)
        · exact .inl ⟨f, y, rfl, hf, (h.wStart hf y).mpr hs⟩
        · exact .inr hs
    exact ⟨a, ⟨(conv a).mpr ha, hl⟩, fun b ⟨hb, hbl⟩ => hu b ⟨(conv b).mp hb, hbl⟩⟩
  · intro q hq hs p x hx
    rw [h.program] at hq
    rw [h.wOcc] at hx
    exact sharedNoOcc q hq (h.shared q hs) p x hx
  · intro q hq hsh hex B B' hB hB'
    rw [h.program] at hq
    rw [h.wBlockAt] at hB hB'
    rw [h.wChainLinked]
    by_cases hs₀ : Record.SharedLeaf K r q
    · obtain ⟨p, x, hx⟩ := hex
      exact (noOcc q hq hsh hs₀ p x hx).elim
    · rw [h.wOcc] at hex
      exact chains q hq hs₀ hex B B' hB hB'
  · intro q hq hsh p x y hx hy
    rw [h.program] at hq
    by_cases hs₀ : Record.SharedLeaf K r q
    · exact (noOcc q hq hsh hs₀ p x hx).elim
    · rw [h.wOcc] at hx hy
      rw [h.wLinked]
      exact ribbons q hq hs₀ p x y hx hy
  · intro q hq q' hq' hl hl' hsh hsh' p p' x y hx hy hxy
    rw [h.program] at hq hq' hl hl'
    by_cases hs₀ : Record.SharedLeaf K r q
    · exact (noOcc q hq hsh hs₀ p x hx).elim
    by_cases hs₁ : Record.SharedLeaf K r q'
    · exact (noOcc q' hq' hsh' hs₁ p' y hy).elim
    rw [h.wOcc] at hx hy
    rw [h.wLinked] at hxy
    exact leafWires q hq q' hq' hl hl' hs₀ hs₁ p p' x y hx hy hxy

end Record.SameDiagram

end SymPlGH.Paper.Section14Record
