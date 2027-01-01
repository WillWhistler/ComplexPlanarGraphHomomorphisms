module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveChainRibbons

/-!
# An operation that transfers runs (Lemma 14.39(d): face merges, retirements, rotations)

A move that merges faces, retires letters or rotates a content need not keep the old occurrences, the face numbers of
the markers or the leaf numbers. It transfers the runs (`Record.RunTransfer`) when:

* a map `back` takes the letters of the new diagram to those of the old one, the joins of the new diagram into runs
  of the old one, and a map `fwd` takes the old ends to new ends, the two being inverse bijections between the ends
  away from the runs that the operation creates (`New`, closed along the runs); a letter away from them lies on the
  run of a new end when its image lies on the run of the image of the end; the created runs have two ends and their
  starts directly;
* no occurrence of an old leaf lies on a created run;
* every occurrence of the letter `p` of an old leaf `q` in the new diagram has an old occurrence of `(q, p)` on the
  run of its image;
* the chains of the new diagram are given.

Then the operation keeps the runs of the diagram (`plusRunInvW_of_runTransfer`); the ribbons follow from the chains
(`ribbons_of_chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **An operation that transfers runs**, from `r` to `r'` (see the head of the file). -/
structure Record.RunTransfer (r r' : Record) (back fwd : WPos → WPos) (New : WPos → Prop) (Old : ℕ → Prop) :
    Prop where
  newClosed : ∀ a b, Record.WLinked Cat K r' a b → New a → New b
  newArcs : ∀ x, Record.WLetter Cat K r' x → New x → Record.TwoEnds Cat K r' x
  newStarts : ∀ x, Record.WLetter Cat K r' x → New x →
    ((∃ f y, f < r'.faces.length ∧ Record.WAuxEnd Cat K r' f y ∧ Record.WLinked Cat K r' x (.content f y)) ∨
     (∃ κ k, Record.WSideAux Cat r' κ k ∧ Record.WLinked Cat K r' x (.side κ 2 k))) →
    ∃! a, ((∃ f y, a = .content f y ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) ∧ Record.WLinked Cat K r' x a
  letter : ∀ x, Record.WLetter Cat K r' x → ¬ New x → Record.WLetter Cat K r (back x)
  linkBack : ∀ x y, Record.WLinked Cat K r' x y → Record.WLinked Cat K r (back x) (back y)
  linkEnd : ∀ x a, Record.WLetter Cat K r' x → ¬ New x → Record.WEnd Cat K r' a → ¬ New a →
    Record.WLinked Cat K r (back x) (back a) → Record.WLinked Cat K r' x a
  wend : ∀ a, Record.WEnd Cat K r a → Record.WEnd Cat K r' (fwd a) ∧ ¬ New (fwd a)
  wend' : ∀ a, Record.WEnd Cat K r' a → ¬ New a → Record.WEnd Cat K r (back a)
  fbEnd : ∀ a, Record.WEnd Cat K r a → back (fwd a) = a
  bfEnd : ∀ a, Record.WEnd Cat K r' a → ¬ New a → fwd (back a) = a
  aux : ∀ a, Record.WEnd Cat K r' a → ¬ New a → (Record.AuxAt Cat K r' a ↔ Record.AuxAt Cat K r (back a))
  start : ∀ a, Record.WEnd Cat K r' a → ¬ New a → (Record.StartAt Cat K r' a ↔ Record.StartAt Cat K r (back a))
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
    f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  chains : Record.WRibbonsChain Cat K r'
  oldLeaf : ∀ q, (∃ c o, r'.program.getD q .empty = .letter c o) → Old q
  oldLt : ∀ q, Old q → q < r'.program.length → q < r.program.length
  oldNode : ∀ q, Old q → r'.program.getD q .empty = r.program.getD q .empty
  shared : ∀ q, Old q → (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
  leafOcc : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x →
    ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (back x)
  newOcc : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x → ¬ New x

section Transfer

variable {Cat K} {r r' : Record} {back fwd : WPos → WPos} {New : WPos → Prop} {Old : ℕ → Prop}
  (h : Record.RunTransfer Cat K r r' back fwd New Old)
include h

theorem Record.RunTransfer.notNew {x a : WPos} (hx : ¬ New x) (hl : Record.WLinked Cat K r' x a) : ¬ New a :=
  fun ha => hx (h.newClosed a x (Relation.EqvGen.symm _ _ hl) ha)

/-- Away from the created runs, a letter lies on the run of a new end exactly when its image lies on the run of the
image of the end. -/
theorem Record.RunTransfer.linkedEnd {x a : WPos} (hx : Record.WLetter Cat K r' x) (hxn : ¬ New x)
    (ha : Record.WEnd Cat K r' a) :
    Record.WLinked Cat K r' x a ↔ ¬ New a ∧ Record.WLinked Cat K r (back x) (back a) := by
  constructor
  · intro hl
    exact ⟨h.notNew hxn hl, h.linkBack x a hl⟩
  · rintro ⟨han, hl⟩
    exact h.linkEnd x a hx hxn ha han hl

theorem Record.RunTransfer.twoEnds {x : WPos} (hx : Record.WLetter Cat K r' x) (hxn : ¬ New x)
    (h2 : Record.TwoEnds Cat K r (back x)) : Record.TwoEnds Cat K r' x := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := h2
  obtain ⟨ha', han⟩ := h.wend a ha
  obtain ⟨hb', hbn⟩ := h.wend b hb
  refine ⟨fwd a, fwd b, fun he => hab (by rw [← h.fbEnd a ha, he, h.fbEnd b hb]), ha', hb', ?_, ?_,
    fun c hc hlc => ?_⟩
  · exact h.linkEnd x _ hx hxn ha' han (by rw [h.fbEnd a ha]; exact hla)
  · exact h.linkEnd x _ hx hxn hb' hbn (by rw [h.fbEnd b hb]; exact hlb)
  · have hcn := h.notNew hxn hlc
    rcases honly (back c) (h.wend' c hc hcn) (h.linkBack x c hlc) with he | he
    · left; rw [← h.bfEnd c hc hcn, he]
    · right; rw [← h.bfEnd c hc hcn, he]

/-- **An operation that transfers runs keeps the runs of the diagram.** -/
theorem plusRunInvW_of_runTransfer (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' := by
  have hsymm : ∀ {a b : WPos}, Record.WLinked Cat K r a b → Record.WLinked Cat K r b a :=
    fun hab => Relation.EqvGen.symm _ _ hab
  have htrans : ∀ {a b c : WPos}, Record.WLinked Cat K r a b → Record.WLinked Cat K r b c →
      Record.WLinked Cat K r a c := fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc
  refine ⟨h.codes, ?_, ?_, ?_, h.chains, ?_, ?_⟩
  · intro x hx
    by_cases hxn : New x
    · exact h.newArcs x hx hxn
    · exact h.twoEnds hx hxn (hr.arcs (back x) (h.letter x hx hxn))
  · intro x hx haux
    by_cases hxn : New x
    · exact h.newStarts x hx hxn haux
    obtain ⟨a, ha, hl⟩ := Record.RunSub.auxOf haux
    have hae := Record.AuxAt.wend Cat K ha
    have han := h.notNew hxn hl
    have ha' := (h.aux a hae han).mp ha
    obtain ⟨s, ⟨hs, hls⟩, huniq⟩ :=
      hr.starts (back x) (h.letter x hx hxn) (Record.AuxAt.split Cat K ha' (h.linkBack x a hl))
    have hse : Record.WEnd Cat K r s := Record.StartAt.wend Cat K hs
    obtain ⟨hse', hsn⟩ := h.wend s hse
    have hfs : Record.StartAt Cat K r' (fwd s) := by
      rw [h.start _ hse' hsn, h.fbEnd s hse]; exact hs
    refine ⟨fwd s, ⟨hfs, h.linkEnd x _ hx hxn hse' hsn (by rw [h.fbEnd s hse]; exact hls)⟩, ?_⟩
    rintro a' ⟨ha's, hla'⟩
    have ha'e := Record.StartAt.wend Cat K ha's
    have ha'n := h.notNew hxn hla'
    have h1 := (h.start a' ha'e ha'n).mp ha's
    have := huniq (back a') ⟨h1, h.linkBack x a' hla'⟩
    rw [← h.bfEnd a' ha'e ha'n, this]
  · intro q hq hsh p x hx
    have ho := h.oldLeaf q (by obtain ⟨⟨c, o, e, -⟩, -⟩ := hsh; exact ⟨c, o, e⟩)
    have hq₀ := h.oldLt q ho hq
    rw [h.shared q ho] at hsh
    obtain ⟨y, hy, -⟩ := h.leafOcc q ho p x hx
    exact hr.sharedNoOcc q hq₀ hsh p y hy
  · intro q hq hsh p x y hx hy
    exact ribbons_of_chains Cat K hq (h.chains q hq hsh ⟨p, x, hx⟩) p hx hy
  · intro q hq q' hq' hl hl' hsh hsh' p p' x y hx hy hxy
    have ho := h.oldLeaf q hl
    have ho' := h.oldLeaf q' hl'
    have hq₀ := h.oldLt q ho hq
    have hq₀' := h.oldLt q' ho' hq'
    rw [h.oldNode q ho] at hl
    rw [h.oldNode q' ho'] at hl'
    rw [h.shared q ho] at hsh
    rw [h.shared q' ho'] at hsh'
    obtain ⟨x₀, hx₀, hxx⟩ := h.leafOcc q ho p x hx
    obtain ⟨y₀, hy₀, hyy⟩ := h.leafOcc q' ho' p' y hy
    exact hr.leafWires q hq₀ q' hq₀' hl hl' hsh hsh' p p' x₀ y₀ hx₀ hy₀
      (htrans hxx (htrans (h.linkBack x y hxy) (hsymm hyy)))

end Transfer

end SymPlGH.Paper.Section14Record
