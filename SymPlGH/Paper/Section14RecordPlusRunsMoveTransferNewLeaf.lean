module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransferOcc

/-!
# An operation that transfers runs, with new leaves on created runs (Lemma 14.39(d): an addition)

As `Record.RunTransferO`, but a letter node of the program may also be a **new leaf** (`NewLeaf`): a leaf that is
not shared, whose occurrences in the new diagram all lie on created runs, and two of which have linked occurrences only when they are the same letter of the same leaf
(`Record.RunTransferN`). This is the leaf of the wire of an addition, written for the base vector. Such an operation
keeps the runs of the diagram (`plusRunInvW_of_runTransferN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **An operation that transfers runs and removes some, with new leaves on created runs**, from `r` to `r'`. -/
structure Record.RunTransferN (r r' : Record) (back fwd : WPos → WPos) (New Gone : WPos → Prop)
    (Old NewLeaf : ℕ → Prop) : Prop where
  newClosed : ∀ a b, Record.WLinked Cat K r' a b → New a → New b
  newArcs : ∀ x, Record.WLetter Cat K r' x → New x → Record.TwoEnds Cat K r' x
  newStarts : ∀ x, Record.WLetter Cat K r' x → New x →
    ((∃ f y, f < r'.faces.length ∧ Record.WAuxEnd Cat K r' f y ∧ Record.WLinked Cat K r' x (.content f y)) ∨
     (∃ κ k, Record.WSideAux Cat r' κ k ∧ Record.WLinked Cat K r' x (.side κ 2 k))) →
    ∃! a, ((∃ f y, a = .content f y ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) ∧ Record.WLinked Cat K r' x a
  goneClosed : ∀ a b, Record.WLinked Cat K r a b → Gone a → Gone b
  letter : ∀ x, Record.WLetter Cat K r' x → ¬ New x → Record.WLetter Cat K r (back x) ∧ ¬ Gone (back x)
  linkBack : ∀ x y, Record.WLinked Cat K r' x y → Record.WLinked Cat K r (back x) (back y)
  linkEnd : ∀ x a, Record.WLetter Cat K r' x → ¬ New x → Record.WEnd Cat K r' a → ¬ New a →
    Record.WLinked Cat K r (back x) (back a) → Record.WLinked Cat K r' x a
  wend : ∀ a, Record.WEnd Cat K r a → ¬ Gone a → Record.WEnd Cat K r' (fwd a) ∧ ¬ New (fwd a)
  wend' : ∀ a, Record.WEnd Cat K r' a → ¬ New a → Record.WEnd Cat K r (back a)
  fbEnd : ∀ a, Record.WEnd Cat K r a → ¬ Gone a → back (fwd a) = a
  bfEnd : ∀ a, Record.WEnd Cat K r' a → ¬ New a → fwd (back a) = a
  aux : ∀ a, Record.WEnd Cat K r' a → ¬ New a → (Record.AuxAt Cat K r' a ↔ Record.AuxAt Cat K r (back a))
  start : ∀ a, Record.WEnd Cat K r' a → ¬ New a → (Record.StartAt Cat K r' a ↔ Record.StartAt Cat K r (back a))
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
    f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  chains : Record.WRibbonsChain Cat K r'
  oldLeaf : ∀ q, (∃ c o, r'.program.getD q .empty = .letter c o) → Old q ∨
    (r.program.length ≤ q ∧ Record.SharedLeaf K r' q) ∨ (∀ p x, ¬ Record.WOcc Cat K r' q p x) ∨ NewLeaf q
  newNoOcc : ∀ q, r.program.length ≤ q → Record.SharedLeaf K r' q → ∀ p x, ¬ Record.WOcc Cat K r' q p x
  oldLt : ∀ q, Old q → q < r'.program.length → q < r.program.length
  oldNode : ∀ q, Old q → r'.program.getD q .empty = r.program.getD q .empty
  shared : ∀ q, Old q → (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
  leafOcc : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x →
    ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (back x)
  newOcc : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x → ¬ New x
  newLeafOcc : ∀ q, NewLeaf q → ∀ p x, Record.WOcc Cat K r' q p x → New x
  newLeafNot : ∀ q, NewLeaf q → ¬ Old q ∧ ¬ Record.SharedLeaf K r' q
  newLeafWires : ∀ q q', NewLeaf q → NewLeaf q' → ∀ p p' x y, Record.WOcc Cat K r' q p x →
    Record.WOcc Cat K r' q' p' y → Record.WLinked Cat K r' x y → q = q' ∧ p = p'

section Transfer

variable {Cat K} {r r' : Record} {back fwd : WPos → WPos} {New Gone : WPos → Prop} {Old NewLeaf : ℕ → Prop}
  (h : Record.RunTransferN Cat K r r' back fwd New Gone Old NewLeaf)
include h

theorem Record.RunTransferN.notNewG {x a : WPos} (hx : ¬ New x) (hl : Record.WLinked Cat K r' x a) : ¬ New a :=
  fun ha => hx (h.newClosed a x (Relation.EqvGen.symm _ _ hl) ha)

/-- Away from the created runs, a letter lies on the run of a new end exactly when its image lies on the run of the
image of the end. -/
theorem Record.RunTransferN.linkedEndG {x a : WPos} (hx : Record.WLetter Cat K r' x) (hxn : ¬ New x)
    (ha : Record.WEnd Cat K r' a) :
    Record.WLinked Cat K r' x a ↔ ¬ New a ∧ Record.WLinked Cat K r (back x) (back a) := by
  constructor
  · intro hl
    exact ⟨h.notNewG hxn hl, h.linkBack x a hl⟩
  · rintro ⟨han, hl⟩
    exact h.linkEnd x a hx hxn ha han hl

theorem Record.RunTransferN.notGone {y a : WPos} (hy : ¬ Gone y) (hl : Record.WLinked Cat K r y a) : ¬ Gone a :=
  fun ha => hy (h.goneClosed a y (Relation.EqvGen.symm _ _ hl) ha)

theorem Record.RunTransferN.twoEndsG {x : WPos} (hx : Record.WLetter Cat K r' x) (hxn : ¬ New x)
    (h2 : Record.TwoEnds Cat K r (back x)) : Record.TwoEnds Cat K r' x := by
  have hxg := (h.letter x hx hxn).2
  obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := h2
  have hag := h.notGone hxg hla
  have hbg := h.notGone hxg hlb
  obtain ⟨ha', han⟩ := h.wend a ha hag
  obtain ⟨hb', hbn⟩ := h.wend b hb hbg
  refine ⟨fwd a, fwd b, fun he => hab (by rw [← h.fbEnd a ha hag, he, h.fbEnd b hb hbg]), ha', hb', ?_, ?_,
    fun c hc hlc => ?_⟩
  · exact h.linkEnd x _ hx hxn ha' han (by rw [h.fbEnd a ha hag]; exact hla)
  · exact h.linkEnd x _ hx hxn hb' hbn (by rw [h.fbEnd b hb hbg]; exact hlb)
  · have hcn := h.notNewG hxn hlc
    rcases honly (back c) (h.wend' c hc hcn) (h.linkBack x c hlc) with he | he
    · left; rw [← h.bfEnd c hc hcn, he]
    · right; rw [← h.bfEnd c hc hcn, he]

/-- **An operation that transfers runs and removes some keeps the runs of the diagram.** -/
theorem plusRunInvW_of_runTransferN (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' := by
  have hsymm : ∀ {a b : WPos}, Record.WLinked Cat K r a b → Record.WLinked Cat K r b a :=
    fun hab => Relation.EqvGen.symm _ _ hab
  have htrans : ∀ {a b c : WPos}, Record.WLinked Cat K r a b → Record.WLinked Cat K r b c →
      Record.WLinked Cat K r a c := fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc
  refine ⟨h.codes, ?_, ?_, ?_, h.chains, ?_, ?_⟩
  · intro x hx
    by_cases hxn : New x
    · exact h.newArcs x hx hxn
    · exact h.twoEndsG hx hxn (hr.arcs (back x) (h.letter x hx hxn).1)
  · intro x hx haux
    by_cases hxn : New x
    · exact h.newStarts x hx hxn haux
    obtain ⟨a, ha, hl⟩ := Record.RunSub.auxOf haux
    have hae := Record.AuxAt.wend Cat K ha
    have han := h.notNewG hxn hl
    have ha' := (h.aux a hae han).mp ha
    obtain ⟨s, ⟨hs, hls⟩, huniq⟩ :=
      hr.starts (back x) (h.letter x hx hxn).1 (Record.AuxAt.split Cat K ha' (h.linkBack x a hl))
    have hse : Record.WEnd Cat K r s := Record.StartAt.wend Cat K hs
    have hsg := h.notGone (h.letter x hx hxn).2 hls
    obtain ⟨hse', hsn⟩ := h.wend s hse hsg
    have hfs : Record.StartAt Cat K r' (fwd s) := by
      rw [h.start _ hse' hsn, h.fbEnd s hse hsg]; exact hs
    refine ⟨fwd s, ⟨hfs, h.linkEnd x _ hx hxn hse' hsn (by rw [h.fbEnd s hse hsg]; exact hls)⟩, ?_⟩
    rintro a' ⟨ha's, hla'⟩
    have ha'e := Record.StartAt.wend Cat K ha's
    have ha'n := h.notNewG hxn hla'
    have h1 := (h.start a' ha'e ha'n).mp ha's
    have := huniq (back a') ⟨h1, h.linkBack x a' hla'⟩
    rw [← h.bfEnd a' ha'e ha'n, this]
  · intro q hq hsh p x hx
    rcases h.oldLeaf q (by obtain ⟨⟨c, o, e, -⟩, -⟩ := hsh; exact ⟨c, o, e⟩) with ho | ⟨hnq, -⟩ | hno | hnl
    rotate_left
    · exact h.newNoOcc q hnq hsh p x hx
    · exact hno p x hx
    · exact absurd hsh (h.newLeafNot q hnl).2
    have hq₀ := h.oldLt q ho hq
    rw [h.shared q ho] at hsh
    obtain ⟨y, hy, -⟩ := h.leafOcc q ho p x hx
    exact hr.sharedNoOcc q hq₀ hsh p y hy
  · intro q hq hsh p x y hx hy
    exact ribbons_of_chains Cat K hq (h.chains q hq hsh ⟨p, x, hx⟩) p hx hy
  · intro q hq q' hq' hl hl' hsh hsh' p p' x y hx hy hxy
    by_cases hn : NewLeaf q
    · have hyN := h.newClosed _ _ hxy (h.newLeafOcc q hn p x hx)
      rcases h.oldLeaf q' hl' with ho' | h' | hno | hnl'
      · exact absurd hyN (h.newOcc q' ho' p' y hy)
      · exact absurd h'.2 hsh'
      · exact absurd hy (hno p' y)
      · exact h.newLeafWires q q' hn hnl' p p' x y hx hy hxy
    have ho : Old q := by
      rcases h.oldLeaf q hl with ho | h' | hno | hnl
      · exact ho
      · exact absurd h'.2 hsh
      · exact absurd hx (hno p x)
      · exact absurd hnl hn
    have ho' : Old q' := by
      rcases h.oldLeaf q' hl' with ho' | h' | hno | hnl'
      · exact ho'
      · exact absurd h'.2 hsh'
      · exact absurd hy (hno p' y)
      · exact absurd (h.newClosed _ _ (Relation.EqvGen.symm _ _ hxy) (h.newLeafOcc q' hnl' p' y hy))
          (h.newOcc q ho p x hx)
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
