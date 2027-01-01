module

public import SymPlGH.Paper.Section14RecordWiringSeriesBelow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveSub

/-!
# Growing the program and re-rooting trees act on the runs in series (Lemma 14.39 (b), (d))

An operation that only appends nodes to the program (`Record.ExtOK`) leaves the diagram as it is: it is a step of the
wiring record, placing every letter at itself (`Record.ExtOK.runStep`). The conclusions are written out: a step is
`r.program <+: r'.program ∧ Record.RunSeries Cat K r r'`.

`Record.wLetter_of_wOcc`: an occurrence letter of a node of the program is a letter of the diagram, when the keys of
the items name their nodes and the nodes of the items lie in the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **An occurrence letter is a letter of the diagram**, when the keys of the items name their nodes and the nodes of
the items lie in the program. -/
theorem Record.wLetter_of_wOcc {r : Record}
    (hkn : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p = p')
    (hnodes : ∀ {κ p' : ℕ}, ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) →
      p' < r.program.length)
    {q p : ℕ} (hq : q < r.program.length) {x : WPos} (h : Record.WOcc Cat K r q p x) : Record.WLetter Cat K r x := by
  cases x with
  | content f y =>
    obtain ⟨hf, ho⟩ := h
    exact ⟨hf, runLetter_of_occ _ _ _ p y ho⟩
  | side κ c k =>
    obtain ⟨hp, h1, p', h2, kd, hkd, rfl⟩ := h
    have hb := portOccs_bound (Cat.plusProgram r.program) (Cat.flatAddr r.program q) _ kd hkd
    have hp'l := hnodes h2
    rw [length_portWordAt_flatAddr hp'l] at hb
    have hQ : ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length = Record.itemLen Cat r q := by
      have := length_portWordAt_flatAddr (Cat := Cat) hq false
      simpa [portWordAt, Record.itemLen] using this
    rw [hQ] at hb
    have hk : (if kd.2 then kd.1 + Record.itemLen Cat r q - 1 - p else kd.1 + p) < Record.itemLen Cat r p' := by
      unfold Record.itemLen at hb hp ⊢
      split <;> omega
    rcases h1 with ⟨p'', hc, hc2⟩ | ⟨p'', d, hd, hc2⟩
    · have e := hkn (.inl hc) h2
      subst e
      exact .inl ⟨p'', hc, hc2, hk⟩
    · have e := hkn (.inr ⟨d, hd⟩) h2
      subst e
      exact .inr ⟨p'', d, hd, hc2, hk⟩

/-! ## A grown program -/

section Ext

variable {r r' : Record} (E : Record.ExtOK Cat K r r')
include E

theorem Record.ExtOK.twoEnds {x : WPos} (h : Record.TwoEnds Cat K r x) : Record.TwoEnds Cat K r' x := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := h
  exact ⟨a, b, hab, (E.wend a).mpr ha, (E.wend b).mpr hb, (E.linked x a).mpr hla, (E.linked x b).mpr hlb,
    fun c hc hlc => honly c ((E.wend c).mp hc) ((E.linked x c).mp hlc)⟩

theorem Record.ExtOK.prefix : r.program <+: r'.program := by
  obtain ⟨more, hm⟩ := E.grow.more
  exact ⟨more, hm.symm⟩

/-- **Appending nodes to the program places every letter at itself** (Lemma 14.39 (d)). -/
theorem Record.ExtOK.seriesPlace
    (hkn : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p = p')
    {N : ℕ} (hN : N ≤ r.program.length) : Record.SeriesPlace Cat K N r r' := by
  have hnodes : ∀ {κ p' : ℕ}, ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) →
      p' < r.program.length := by
    intro κ p' h
    rcases h with h | ⟨e, h⟩
    · exact Record.ProgGrow.crossNode E.inv E.grow h
    · exact Record.ProgGrow.readNode E.inv E.grow h
  refine ⟨fun x y => y = x ∧ Record.WLetter Cat K r x, fun x y h => h.1 ▸ h.2, ?_, ?_, ?_, ?_⟩
  · rintro x x' y y' ⟨rfl, -⟩ ⟨rfl, -⟩
    exact E.linked _ _
  · intro x hx
    exact .inl ⟨x, x, ⟨rfl, (E.letter x).mp hx⟩, Relation.EqvGen.refl _⟩
  · rintro x y ⟨rfl, -⟩ h2
    exact E.twoEnds h2
  · intro q hq p x hx
    have hq' : q < r.program.length := by omega
    have hx' := (E.occ hq' p x).mp hx
    exact ⟨x, x, x, Relation.EqvGen.refl _, ⟨rfl, Record.wLetter_of_wOcc hkn hnodes hq' hx'⟩,
      Relation.EqvGen.refl _, hx'⟩

/-- **Appending nodes to the program carries the chains of the old nodes** (Lemma 14.39 (b)). -/
theorem Record.ExtOK.seriesChainsOld {N : ℕ} (hN : N ≤ r.program.length) : Record.SeriesChainsOld Cat K N r r' := by
  intro q hq _ _
  have hq' : q < r.program.length := by omega
  exact ⟨id, id, fun B hB => (E.block hq' B).mp hB,
    fun B B' hB hB' hs => (E.chainLinked hq' B B').mpr (Relation.EqvGen.rel _ _ ⟨hB, hB', hs⟩),
    fun B _ => Relation.EqvGen.refl _⟩

/-- **Appending nodes to the program acts on the runs in series** (Lemma 14.39 (b), (d)), below any bound up to the
length of the program. -/
theorem Record.ExtOK.seriesBelow
    (hkn : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p = p')
    (hr : PlusRunInvW Cat K r) {N : ℕ} (hN : N ≤ r.program.length) : Record.RunSeriesBelow Cat K N r r' := by
  obtain ⟨more, hm⟩ := E.grow.more
  refine Record.RunSeriesBelow.of_plusRunInvW (plusRunInvW_extend Cat K E hr) (E.seriesPlace hkn hN)
    (E.seriesChainsOld hN) (fun q hq => ?_)
    (fun q hq h p x hx => (plusRunInvW_extend Cat K E hr).sharedNoOcc q (by have := E.prefix.length_le; omega)
      ((E.shared (by omega)).mpr h) p x hx)
  have hq' : q < r.program.length := by omega
  unfold IsProgLeaf
  rw [hm, getD_prefix hq']
  simp only [List.length_append]
  constructor
  · rintro ⟨-, h⟩; exact ⟨hq', h⟩
  · rintro ⟨-, h⟩; exact ⟨by omega, h⟩

/-- **Appending nodes to the program is a step of the wiring record** (Lemma 14.39 (b), (d)): the program of `r'` is
written after that of `r`, and the operation acts on the runs in series below the length of the program of `r`
(`Record.RunStep`). -/
theorem Record.ExtOK.runStep
    (hkn : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p = p')
    (hr : PlusRunInvW Cat K r) :
    r.program <+: r'.program ∧ Record.RunSeriesBelow Cat K r.program.length r r' :=
  ⟨E.prefix, E.seriesBelow hkn hr le_rfl⟩

end Ext

/-! ## A subdivision of runs -/

section Sub

variable {r r' : Record} {back fwd : WPos → WPos} {bBack bFwd : ℕ → WBlock → WBlock} {Old : ℕ → Prop}
  (h : Record.RunSub Cat K r r' back fwd bBack bFwd Old)
include h

/-- **A subdivision places its letters over those of the record before it** (Lemma 14.39 (d)): every letter `x` of
`r'` stands where `back x` stood; two letters lie on one run exactly when their places do; a run with two ends comes
from a run with two ends; an occurrence of an old node lies on the run of a letter placed at an occurrence of the same
letter of the node. -/
theorem Record.RunSub.seriesCore
    (hkn : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r' ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r') →
      ((κ, p') ∈ Record.crossingItems r' ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r') → p = p')
    (hnodes : ∀ {κ p' : ℕ}, ((κ, p') ∈ Record.crossingItems r' ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r') →
      p' < r'.program.length) :
    ∃ place : WPos → Option WPos,
      (∀ x y, place x = some y → Record.WLetter Cat K r y) ∧
      (∀ x x' y y', place x = some y → place x' = some y' →
        (Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r y y')) ∧
      (∀ x, Record.WLetter Cat K r' x → (∃ x' y, place x' = some y ∧ Record.WLinked Cat K r' x x') ∨
        (Record.TwoEnds Cat K r' x ∧ ∀ x', Record.WLinked Cat K r' x x' → place x' = none)) ∧
      (∀ x y, place x = some y → Record.TwoEnds Cat K r y → Record.TwoEnds Cat K r' x) ∧
      (∀ q < r'.program.length, Old q → ∀ p x, Record.WOcc Cat K r' q p x →
        ∃ x' y, Record.WLinked Cat K r' x x' ∧ place x' = some y ∧ Record.WOcc Cat K r q p y) := by
  classical
  let place : WPos → Option WPos := fun x => if Record.WLetter Cat K r' x then some (back x) else none
  have hplace : ∀ x y, place x = some y → y = back x ∧ Record.WLetter Cat K r' x := by
    intro x y hxy
    by_cases hx : Record.WLetter Cat K r' x
    · simp only [place, if_pos hx, Option.some.injEq] at hxy
      exact ⟨hxy.symm, hx⟩
    · simp only [place, if_neg hx] at hxy
      exact absurd hxy (by simp)
  have hplace' : ∀ x, Record.WLetter Cat K r' x → place x = some (back x) := fun x hx => by
    simp only [place, if_pos hx]
  refine ⟨place, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨e, hx⟩ := hplace x y hxy
    rw [e]; exact h.letter x hx
  · intro x x' y y' hxy hxy'
    obtain ⟨e1, -⟩ := hplace x y hxy
    obtain ⟨e2, -⟩ := hplace x' y' hxy'
    rw [e1, e2]; exact h.linked x x'
  · intro x hx
    exact .inl ⟨x, back x, hplace' x hx, Relation.EqvGen.refl _⟩
  · intro x y hxy h2
    obtain ⟨e, -⟩ := hplace x y hxy
    rw [e] at h2; exact h.twoEnds h2
  · intro q hq ho p x hx
    obtain ⟨x', hxx', hx'⟩ := h.occ' q ho p x hx
    have hf := h.occ q ho p _ hx'
    have hfl := Record.wLetter_of_wOcc hkn hnodes hq hf
    refine ⟨fwd (back x'), back x', Relation.EqvGen.trans _ _ _ hxx' (h.bf x'), ?_, hx'⟩
    rw [hplace' _ hfl, h.fbOcc q ho p _ hx']

/-- **A subdivision maps the chains of an old node with a nonempty string** (Lemma 14.39 (b)). -/
theorem Record.RunSub.chainsCore {q : ℕ} (ho : Old q) (hpos : 0 < Record.itemLen Cat r q) :
    ∃ back' fwd' : WBlock → WBlock,
      (∀ B, Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r q (back' B)) ∧
      (∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' → Record.WStep Cat K r q B B' →
        Record.WChainLinked Cat K r' q (fwd' B) (fwd' B')) ∧
      (∀ B, Record.WBlockAt Cat K r' q B → Record.WChainLinked Cat K r' q B (fwd' (back' B))) :=
  ⟨bBack q, bFwd q, h.block' q ho hpos, h.step q ho hpos, h.backFwd q ho hpos⟩

/-- **A subdivision acts on the runs in series** (Lemma 14.39 (b), (d)), below a bound `N` on old nodes, up to the
lengths of both programs. -/
theorem Record.RunSub.seriesBelow
    (hkn : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r' ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r') →
      ((κ, p') ∈ Record.crossingItems r' ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r') → p = p')
    (hnodes : ∀ {κ p' : ℕ}, ((κ, p') ∈ Record.crossingItems r' ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r') →
      p' < r'.program.length)
    (hr' : PlusRunInvW Cat K r') {N : ℕ} (hold : ∀ q < N, Old q) (hN : N ≤ r.program.length)
    (hN' : N ≤ r'.program.length) : Record.RunSeriesBelow Cat K N r r' := by
  obtain ⟨place, h1, h2, h3, h4, h5⟩ := h.seriesCore hkn hnodes
  refine Record.RunSeriesBelow.of_plusRunInvW hr'
    ⟨fun x y => place x = some y, h1, h2, fun x hx => ?_, h4, fun q hq p x hx => ?_⟩ ?_ ?_ ?_
  · rcases h3 x hx with ⟨x', y, hp, hxx⟩ | ⟨h2', hn⟩
    · exact .inl ⟨x', y, hp, hxx⟩
    · exact .inr ⟨h2', fun x' hx' y (hy : place x' = some y) => by rw [hn x' hx'] at hy; simp at hy⟩
  · obtain ⟨x', y, hxx, hp, hy⟩ := h5 q (by omega) (hold q hq) p x hx
    exact ⟨x', y, y, hxx, hp, Relation.EqvGen.refl _, hy⟩
  · intro q hq _ hex
    obtain ⟨p, x, hx⟩ := hex
    obtain ⟨x', -, hx'⟩ := h.occ' q (hold q hq) p x hx
    have hpos : 0 < Record.itemLen Cat r q :=
      Nat.lt_of_le_of_lt (Nat.zero_le p) (wOcc_itemLen Cat K (by omega) hx')
    exact h.chainsCore (hold q hq) hpos
  · intro q hq
    unfold IsProgLeaf
    rw [h.oldNode q (hold q hq)]
    constructor
    · rintro ⟨-, hl⟩; exact ⟨by omega, hl⟩
    · rintro ⟨-, hl⟩; exact ⟨by omega, hl⟩
  · intro q hq hs
    exact fun p x hx => hr'.sharedNoOcc q (by omega) ((h.shared q (hold q hq)).mpr hs) p x hx

end Sub

end SymPlGH.Paper.Section14Record
