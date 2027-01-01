module

public import SymPlGH.Paper.Section14RecordPlusRunsSeries
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# An operation that subdivides runs (Lemma 14.39(d): a subdivision)

A subdivision inserts letters into runs: a crossing by a node `Y`, a cup of `Y`, the identities that carry the other
letters past the cup. It is given by a map `back` of the letters of the new diagram to those of the old one (a new
letter goes to the old letter of the run that it prolongs) and a map `fwd` of the old letters to the new ones
(`Record.RunSub`): every join of either diagram goes into a run of the other, every new letter lies on the run of the
image of its image, and the two maps are inverse bijections between the ends, which keep their kinds. The occurrences
of the old nodes in the new diagram lie on runs of images of old occurrences, and the steps of their chains go into
chains; the nodes that the operation writes are no leaves, and their occurrences lie on one run for each letter and
are chained. Then the operation keeps the runs of the diagram (`plusRunInvW_of_runSub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **An auxiliary end of the diagram**: a marker of an auxiliary leg, or an auxiliary letter of a listed readout. -/
def Record.AuxAt (r : Record) (a : WPos) : Prop :=
  (∃ f y, a = .content f y ∧ f < r.faces.length ∧ Record.WAuxEnd Cat K r f y) ∨
    (∃ κ k, a = .side κ 2 k ∧ Record.WSideAux Cat r κ k)

/-- **A start of the diagram**: a marker of a leg where its run starts, or a start at a listed readout. -/
def Record.StartAt (r : Record) (a : WPos) : Prop :=
  (∃ f y, a = .content f y ∧ f < r.faces.length ∧ Record.WStart Cat K r f y) ∨
    (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r κ k)

/-- An occurrence letter of the letter `p` of a node of the program: `p` is a letter of its string. -/
theorem wOcc_itemLen {r : Record} {q p : ℕ} {z : WPos} (hq : q < r.program.length) (h : Record.WOcc Cat K r q p z) :
    p < Record.itemLen Cat r q := by
  cases z with
  | content f y =>
    have := h.2.1
    rw [Cat.word_flatAddr _ _ hq] at this
    exact this
  | side κ c k => exact h.1

/-- **An operation that subdivides runs**, from `r` to `r'` (see the head of the file). -/
structure Record.RunSub (r r' : Record) (back fwd : WPos → WPos) (bBack bFwd : ℕ → WBlock → WBlock)
    (Old : ℕ → Prop) : Prop where
  letter : ∀ x, Record.WLetter Cat K r' x → Record.WLetter Cat K r (back x)
  join : ∀ a b, Record.WJoin Cat K r a b → Record.WLinked Cat K r' (fwd a) (fwd b)
  join' : ∀ a b, Record.WJoin Cat K r' a b → Record.WLinked Cat K r (back a) (back b)
  bf : ∀ x, Record.WLinked Cat K r' x (fwd (back x))
  wend : ∀ x, Record.WEnd Cat K r x → Record.WEnd Cat K r' (fwd x)
  wend' : ∀ x, Record.WEnd Cat K r' x → Record.WEnd Cat K r (back x)
  fbEnd : ∀ a, Record.WEnd Cat K r a → back (fwd a) = a
  bfEnd : ∀ a, Record.WEnd Cat K r' a → fwd (back a) = a
  aux : ∀ a, Record.WEnd Cat K r' a → (Record.AuxAt Cat K r' a ↔ Record.AuxAt Cat K r (back a))
  start : ∀ a, Record.WEnd Cat K r' a → (Record.StartAt Cat K r' a ↔ Record.StartAt Cat K r (back a))
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
    f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  marker : ∀ f e, f < r'.faces.length → e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    f < r.faces.length ∧ ∃ e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)), e₀.1 = e.1 ∧ e₀.2.1 = e.2.1
  backMarker : ∀ f y, Record.WEnd Cat K r' (.content f y) → back (.content f y) = .content f y
  markerLeaf : ∀ e, Record.markerLeaf Cat r' e = Record.markerLeaf Cat r e
  runStarts : Record.runStarts Cat K r' = Record.runStarts Cat K r
  oldLeaf : ∀ q, (∃ c o, r'.program.getD q .empty = .letter c o) → Old q
  oldLt : ∀ q, Old q → q < r'.program.length → q < r.program.length
  oldNode : ∀ q, Old q → r'.program.getD q .empty = r.program.getD q .empty
  shared : ∀ q, Old q → (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
  occ : ∀ q, Old q → ∀ p y, Record.WOcc Cat K r q p y → Record.WOcc Cat K r' q p (fwd y)
  fbOcc : ∀ q, Old q → ∀ p y, Record.WOcc Cat K r q p y → back (fwd y) = y
  occ' : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x →
    ∃ x', Record.WLinked Cat K r' x x' ∧ Record.WOcc Cat K r q p (back x')
  block' : ∀ q, Old q → 0 < Record.itemLen Cat r q → ∀ B, Record.WBlockAt Cat K r' q B →
    Record.WBlockAt Cat K r q (bBack q B)
  step : ∀ q, Old q → 0 < Record.itemLen Cat r q → ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' →
    Record.WStep Cat K r q B B' → Record.WChainLinked Cat K r' q (bFwd q B) (bFwd q B')
  backFwd : ∀ q, Old q → 0 < Record.itemLen Cat r q → ∀ B, Record.WBlockAt Cat K r' q B →
    Record.WChainLinked Cat K r' q B (bFwd q (bBack q B))
  newRibbons : ∀ q < r'.program.length, ¬ Old q → ∀ p x y, Record.WOcc Cat K r' q p x →
    Record.WOcc Cat K r' q p y → Record.WLinked Cat K r' x y
  newChains : ∀ q < r'.program.length, ¬ Old q → ∀ B B', Record.WBlockAt Cat K r' q B →
    Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B'

theorem Record.AuxAt.wend {r : Record} {a : WPos} (h : Record.AuxAt Cat K r a) : Record.WEnd Cat K r a := by
  rcases h with ⟨f, y, rfl, hf, e, he, rfl, -⟩ | ⟨κ, k, rfl, p, d, hp, hk, hpr, -⟩
  · exact ⟨hf, e, he, rfl⟩
  · exact ⟨p, d, hp, rfl, hk, hpr⟩

theorem Record.StartAt.wend {r : Record} {a : WPos} (h : Record.StartAt Cat K r a) : Record.WEnd Cat K r a := by
  rcases h with ⟨f, y, rfl, hf, e, he, rfl, -⟩ | ⟨κ, k, rfl, p, d, hp, hk, hpr, -⟩
  · exact ⟨hf, e, he, rfl⟩
  · exact ⟨p, d, hp, rfl, hk, hpr⟩

theorem Record.AuxAt.split {r₀ : Record} {x a : WPos} (ha : Record.AuxAt Cat K r₀ a)
    (hl : Record.WLinked Cat K r₀ x a) :
    (∃ f y, f < r₀.faces.length ∧ Record.WAuxEnd Cat K r₀ f y ∧ Record.WLinked Cat K r₀ x (.content f y)) ∨
      (∃ κ k, Record.WSideAux Cat r₀ κ k ∧ Record.WLinked Cat K r₀ x (.side κ 2 k)) := by
  rcases ha with ⟨f, y, rfl, hf, hy⟩ | ⟨κ, k, rfl, hy⟩
  · exact Or.inl ⟨f, y, hf, hy, hl⟩
  · exact Or.inr ⟨κ, k, hy, hl⟩

section Sub

variable {Cat K} {r r' : Record} {back fwd : WPos → WPos} {bBack bFwd : ℕ → WBlock → WBlock} {Old : ℕ → Prop}
  (h : Record.RunSub Cat K r r' back fwd bBack bFwd Old)
include h

theorem Record.RunSub.linked (x x' : WPos) : Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r (back x) (back x') :=
  wLinked_iff_of_maps Cat K back fwd h.join' h.join h.bf x x'

theorem Record.RunSub.twoEnds {x : WPos} (hx : Record.TwoEnds Cat K r (back x)) : Record.TwoEnds Cat K r' x :=
  twoEnds_of_maps Cat K back fwd h.linked h.wend h.wend' h.fbEnd h.bfEnd hx

omit h in
theorem Record.RunSub.auxOf {x : WPos}
    (hx : (∃ f y, f < r'.faces.length ∧ Record.WAuxEnd Cat K r' f y ∧ Record.WLinked Cat K r' x (.content f y)) ∨
      (∃ κ k, Record.WSideAux Cat r' κ k ∧ Record.WLinked Cat K r' x (.side κ 2 k))) :
    ∃ a, Record.AuxAt Cat K r' a ∧ Record.WLinked Cat K r' x a := by
  rcases hx with ⟨f, y, hf, hy, hl⟩ | ⟨κ, k, hy, hl⟩
  · exact ⟨_, Or.inl ⟨f, y, rfl, hf, hy⟩, hl⟩
  · exact ⟨_, Or.inr ⟨κ, k, rfl, hy⟩, hl⟩

/-- **A subdivision keeps the runs of the diagram.** -/
theorem plusRunInvW_of_runSub (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' := by
  refine ⟨h.codes, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact h.twoEnds (hr.arcs (back x) (h.letter x hx))
  · intro x hx haux
    obtain ⟨a, ha, hl⟩ := Record.RunSub.auxOf haux
    have hae := Record.AuxAt.wend Cat K ha
    have ha' := (h.aux a hae).mp ha
    rw [h.linked] at hl
    obtain ⟨s, ⟨hs, hls⟩, huniq⟩ := hr.starts (back x) (h.letter x hx) (Record.AuxAt.split Cat K ha' hl)
    have hse : Record.WEnd Cat K r s := Record.StartAt.wend Cat K hs
    have hfs : Record.StartAt Cat K r' (fwd s) := by
      rw [h.start _ (h.wend s hse), h.fbEnd s hse]; exact hs
    refine ⟨fwd s, ⟨hfs, by rw [h.linked, h.fbEnd s hse]; exact hls⟩, ?_⟩
    rintro a' ⟨ha's, hla'⟩
    have ha'e := Record.StartAt.wend Cat K ha's
    have h1 := (h.start a' ha'e).mp ha's
    rw [h.linked] at hla'
    have := huniq (back a') ⟨h1, hla'⟩
    rw [← h.bfEnd a' ha'e, this]
  · intro q hq hsh p x hx
    have ho := h.oldLeaf q (by obtain ⟨⟨c, o, e, -⟩, -⟩ := hsh; exact ⟨c, o, e⟩)
    have hq₀ := h.oldLt q ho hq
    rw [h.shared q ho] at hsh
    obtain ⟨x', -, hx'⟩ := h.occ' q ho p x hx
    exact hr.sharedNoOcc q hq₀ hsh p _ hx'
  · intro q hq hsh hex B₁ B₂ h₁ h₂
    by_cases ho : Old q
    · have hq₀ := h.oldLt q ho hq
      rw [h.shared q ho] at hsh
      obtain ⟨p, x, hx⟩ := hex
      obtain ⟨x', -, hx'⟩ := h.occ' q ho p x hx
      have hpos : 0 < Record.itemLen Cat r q := Nat.lt_of_le_of_lt (Nat.zero_le p) (wOcc_itemLen Cat K hq₀ hx')
      exact wChainLinked_of_maps Cat K (bBack q) (bFwd q) (h.step q ho hpos) (h.backFwd q ho hpos)
        h₁ h₂ (hr.chains q hq₀ hsh ⟨p, _, hx'⟩ _ _ (h.block' q ho hpos B₁ h₁) (h.block' q ho hpos B₂ h₂))
    · exact h.newChains q hq ho B₁ B₂ h₁ h₂
  · intro q hq hsh p x y hx hy
    by_cases ho : Old q
    · have hq₀ := h.oldLt q ho hq
      rw [h.shared q ho] at hsh
      obtain ⟨x', hxx', hx'⟩ := h.occ' q ho p x hx
      obtain ⟨y', hyy', hy'⟩ := h.occ' q ho p y hy
      have := (h.linked x' y').mpr (hr.ribbons q hq₀ hsh p _ _ hx' hy')
      exact Relation.EqvGen.trans _ _ _ hxx' (Relation.EqvGen.trans _ _ _ this (Relation.EqvGen.symm _ _ hyy'))
    · exact h.newRibbons q hq ho p x y hx hy
  · intro q hq q' hq' hl hl' hsh hsh' p p' x y hx hy hxy
    have ho := h.oldLeaf q hl
    have ho' := h.oldLeaf q' hl'
    have hq₀ := h.oldLt q ho hq
    have hq₀' := h.oldLt q' ho' hq'
    rw [h.oldNode q ho] at hl
    rw [h.oldNode q' ho'] at hl'
    rw [h.shared q ho] at hsh
    rw [h.shared q' ho'] at hsh'
    obtain ⟨x', hxx', hx'⟩ := h.occ' q ho p x hx
    obtain ⟨y', hyy', hy'⟩ := h.occ' q' ho' p' y hy
    have hl2 : Record.WLinked Cat K r' x' y' :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxx') (Relation.EqvGen.trans _ _ _ hxy hyy')
    rw [h.linked] at hl2
    exact hr.leafWires q hq₀ q' hq₀' hl hl' hsh hsh' p p' _ _ hx' hy' hl2

end Sub

end SymPlGH.Paper.Section14Record
