module

public import SymPlGH.Paper.Section14RecordPlusRunsInvW

/-!
# An operation in series with the runs (Lemma 14.39(d)), and the invariant along it

An operation of the moves takes a record `r` to a record `r'`. It acts on the runs in series
(`Record.RunSeries Cat K r r'`) when its letters are placed over those of `r` (`place x = some y`: the letter `x` of
`r'` stands where the letter `y` of `r` stood; `none` for a letter that the operation creates), and:

* `linked`: two placed letters lie on one run of `r'` exactly when their places lie on one run of `r` (no operation
  joins two runs or cuts one: a subdivision prolongs a run, a removal shortens it, a regrouping changes none);
* `cover`: every letter of `r'` lies on the run of a placed letter, or on a run that the operation adds, with exactly
  two ends and no placed letter (an addition);
* `ends`: the run of a placed letter has exactly two ends when the run of its place has;
* `codes`: no leg of `r'` carries two markers;
* `occOld` (in `series`), `occNew`: an occurrence of a node of the program of `r` lies on the run of a placed letter whose place is
  an occurrence of the same letter of the node in `r`; the occurrences of a node that the operation writes lie on one
  run for each letter;
* `leafNew`: a run carries the letters of at most one letter of one leaf when one of the leaves is new (for the old
  leaves this follows from `occOld` and `linked`); `progLeaf`: the old nodes keep being leaves or not.

`plusRunInvW_of_series`: such an operation keeps `PlusRunInvW`; `plusRunInvW_of_chain`: so does a sequence of them.
`wLinked_iff_of_maps` and `twoEnds_of_maps` give the fields `linked` and `ends` from maps of the letters checked on the
joins and the ends alone. A move is a sequence of such operations, so a move
lane proves `Record.RunSeries` for each operation, from the local change of the diagram that it makes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The run of a letter of the diagram has exactly two ends.** -/
def Record.TwoEnds (r : Record) (x : WPos) : Prop :=
  ∃ a b, a ≠ b ∧ Record.WEnd Cat K r a ∧ Record.WEnd Cat K r b ∧ Record.WLinked Cat K r x a ∧
    Record.WLinked Cat K r x b ∧ ∀ c, Record.WEnd Cat K r c → Record.WLinked Cat K r x c → c = a ∨ c = b

/-- A leaf of a program. -/
def IsProgLeaf (ws : WordProgram) (q : ℕ) : Prop := q < ws.length ∧ ∃ c o, ws.getD q .empty = .letter c o

/-- **An operation in series with the runs** (Lemma 14.39(d)), from `r` to `r'`. -/
structure Record.RunSeries (r r' : Record) : Prop where
  series : ∃ place : WPos → Option WPos,
    (∀ x y, place x = some y → Record.WLetter Cat K r y) ∧
    (∀ x x' y y', place x = some y → place x' = some y' →
      (Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r y y')) ∧
    (∀ x, Record.WLetter Cat K r' x → (∃ x' y, place x' = some y ∧ Record.WLinked Cat K r' x x') ∨
      (Record.TwoEnds Cat K r' x ∧ ∀ x', Record.WLinked Cat K r' x x' → place x' = none)) ∧
    (∀ x y, place x = some y → Record.TwoEnds Cat K r y → Record.TwoEnds Cat K r' x) ∧
    (∀ q < r.program.length, ∀ p x, Record.WOcc Cat K r' q p x →
      ∃ x' y, Record.WLinked Cat K r' x x' ∧ place x' = some y ∧ Record.WOcc Cat K r q p y)
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
    f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  starts : ∀ x, Record.WLetter Cat K r' x →
    ((∃ f y, f < r'.faces.length ∧ Record.WAuxEnd Cat K r' f y ∧ Record.WLinked Cat K r' x (.content f y)) ∨
     (∃ κ k, Record.WSideAux Cat r' κ k ∧ Record.WLinked Cat K r' x (.side κ 2 k))) →
    ∃! a, ((∃ f y, a = .content f y ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) ∧ Record.WLinked Cat K r' x a
  sharedNoOcc : ∀ q < r'.program.length, Record.SharedLeaf K r' q → ∀ p x, ¬ Record.WOcc Cat K r' q p x
  occNew : ∀ q < r'.program.length, r.program.length ≤ q → ¬ Record.SharedLeaf K r' q → ∀ p x y, Record.WOcc Cat K r' q p x →
    Record.WOcc Cat K r' q p y → Record.WLinked Cat K r' x y
  leafNew : ∀ q, IsProgLeaf r'.program q → ∀ q', IsProgLeaf r'.program q' →
    (r.program.length ≤ q ∨ r.program.length ≤ q') → ¬ Record.SharedLeaf K r' q → ¬ Record.SharedLeaf K r' q' →
      ∀ p p' x y, Record.WOcc Cat K r' q p x →
      Record.WOcc Cat K r' q' p' y → Record.WLinked Cat K r' x y → q = q' ∧ p = p'
  chainsNew : ∀ q < r'.program.length, r.program.length ≤ q → ¬ Record.SharedLeaf K r' q →
    (∃ p x, Record.WOcc Cat K r' q p x) → ∀ B B',
    Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B'
  chainsOld : ∀ q < r.program.length, ¬ Record.SharedLeaf K r' q → (∃ p x, Record.WOcc Cat K r' q p x) →
    ∃ back fwd : WBlock → WBlock,
    (∀ B, Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r q (back B)) ∧
    (∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' → Record.WStep Cat K r q B B' →
      Record.WChainLinked Cat K r' q (fwd B) (fwd B')) ∧
    (∀ B, Record.WBlockAt Cat K r' q B → Record.WChainLinked Cat K r' q B (fwd (back B)))
  progLeaf : ∀ q < r.program.length, (IsProgLeaf r'.program q ↔ IsProgLeaf r.program q)
  sharedOld : ∀ q < r.program.length, Record.SharedLeaf K r q → Record.SharedLeaf K r' q

theorem twoEnds_of_linked {r : Record} {x x' : WPos} (h : Record.WLinked Cat K r x x')
    (h' : Record.TwoEnds Cat K r x') : Record.TwoEnds Cat K r x := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := h'
  exact ⟨a, b, hab, ha, hb, Relation.EqvGen.trans _ _ _ h hla, Relation.EqvGen.trans _ _ _ h hlb,
    fun c hc hlc => honly c hc (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hlc)⟩

/-- **An operation in series with the runs keeps the runs of the diagram** (Lemma 14.40: "(R1) holds after every
operation, and (R2), (R3) have been verified in each of the four cases"). -/
theorem plusRunInvW_of_series {r r' : Record} (h : PlusRunInvW Cat K r) (hs : Record.RunSeries Cat K r r') :
    PlusRunInvW Cat K r' := by
  obtain ⟨⟨place, hlet, hlink, hcover, hends, hocc⟩, hcodes, hstarts, hshno, hnew, hleafNew, hchN, hchO, hprog,
    hshared⟩ := hs
  have hsymm : ∀ {a b : WPos}, Record.WLinked Cat K r' a b → Record.WLinked Cat K r' b a :=
    fun hab => Relation.EqvGen.symm _ _ hab
  have htrans : ∀ {a b c : WPos}, Record.WLinked Cat K r' a b → Record.WLinked Cat K r' b c →
      Record.WLinked Cat K r' a c := fun hab hbc => Relation.EqvGen.trans _ _ _ hab hbc
  have hchains : Record.WRibbonsChain Cat K r' := by
    intro q hq hsh hex B B' hB hB'
    by_cases hold : q < r.program.length
    · obtain ⟨back, fwd, hback, hf, hbf⟩ := hchO q hold hsh hex
      obtain ⟨p, x, hx⟩ := hex
      obtain ⟨-, y₀, -, -, hy₀⟩ := hocc q hold p x hx
      exact wChainLinked_of_maps Cat K back fwd hf hbf hB hB'
        (h.chains q hold (fun h' => hsh (hshared q hold h')) ⟨p, y₀, hy₀⟩ _ _ (hback B hB) (hback B' hB'))
    · exact hchN q hq (by omega) hsh hex B B' hB hB'
  refine ⟨hcodes, fun x hx => ?_, hstarts, hshno, hchains, fun q hq hsh p x y hx hy => ?_,
    fun q hq q' hq' hl hl' hs hs' p p' x y hx hy hxy => ?_⟩
  · rcases hcover x hx with ⟨x', y, hp, hxx⟩ | ⟨h2, -⟩
    · exact twoEnds_of_linked Cat K hxx (hends x' y hp (h.arcs y (hlet x' y hp)))
    · exact h2
  · by_cases hold : q < r.program.length
    · obtain ⟨x₁, y₁, hx₁, hp₁, ho₁⟩ := hocc q hold p x hx
      obtain ⟨x₂, y₂, hx₂, hp₂, ho₂⟩ := hocc q hold p y hy
      have h12 := (hlink x₁ x₂ y₁ y₂ hp₁ hp₂).mpr
        (h.ribbons q hold (fun h' => hsh (hshared q hold h')) p y₁ y₂ ho₁ ho₂)
      exact htrans hx₁ (htrans h12 (hsymm hx₂))
    · exact hnew q hq (by omega) hsh p x y hx hy
  · by_cases hold : q < r.program.length ∧ q' < r.program.length
    · obtain ⟨hqo, hqo'⟩ := hold
      obtain ⟨x₁, y₁, hx₁, hp₁, ho₁⟩ := hocc q hqo p x hx
      obtain ⟨x₂, y₂, hx₂, hp₂, ho₂⟩ := hocc q' hqo' p' y hy
      have h12 := (hlink x₁ x₂ y₁ y₂ hp₁ hp₂).mp (htrans (hsymm hx₁) (htrans hxy hx₂))
      have hlq := (hprog q hqo).mp ⟨hq, hl⟩
      have hlq' := (hprog q' hqo').mp ⟨hq', hl'⟩
      exact h.leafWires q hqo q' hqo' hlq.2 hlq'.2 (fun h' => hs (hshared q hqo h'))
        (fun h' => hs' (hshared q' hqo' h')) p p'
        y₁ y₂ ho₁ ho₂ h12
    · exact hleafNew q ⟨hq, hl⟩ q' ⟨hq', hl'⟩ (by omega) hs hs' p p' x y hx hy hxy

/-! ## Helpers for the operations of a move -/

/-- **The runs of two diagrams from the local change**: given a map `back` of the letters of `r'` to those of `r`
that takes every join of `r'` into a run of `r`, and a map `fwd` back that takes every join of `r` into a run of `r'`,
every letter of `r'` lying on the run of the image of its image, two letters of `r'` lie on one run exactly when
their images do. -/
theorem wLinked_iff_of_maps {r r' : Record} (back fwd : WPos → WPos)
    (hb : ∀ a b, Record.WJoin Cat K r' a b → Record.WLinked Cat K r (back a) (back b))
    (hf : ∀ a b, Record.WJoin Cat K r a b → Record.WLinked Cat K r' (fwd a) (fwd b))
    (hbf : ∀ x, Record.WLinked Cat K r' x (fwd (back x))) (x x' : WPos) :
    Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r (back x) (back x') := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact hb a b hab
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    have hgen : ∀ y y', Record.WLinked Cat K r y y' → Record.WLinked Cat K r' (fwd y) (fwd y') := by
      intro y y' hyy
      induction hyy with
      | rel a b hab => exact hf a b hab
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    have h' := hgen _ _ h
    exact Relation.EqvGen.trans _ _ _ (hbf x)
      (Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ (hbf x')))

/-- **The ends of two diagrams from the local change**: when `fwd` and `back` are inverse bijections between the ends
of `r` and those of `r'`, and two letters lie on one run of `r'` exactly when their images by `back` lie on one run
of `r`, a run of `r'` has exactly two ends when the run of the image of one of its letters has. -/
theorem twoEnds_of_maps {r r' : Record} (back fwd : WPos → WPos)
    (hlink : ∀ x x', Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r (back x) (back x'))
    (hfe : ∀ a, Record.WEnd Cat K r a → Record.WEnd Cat K r' (fwd a))
    (hbe : ∀ a, Record.WEnd Cat K r' a → Record.WEnd Cat K r (back a))
    (hbfe : ∀ a, Record.WEnd Cat K r a → back (fwd a) = a) (hfbe : ∀ a, Record.WEnd Cat K r' a → fwd (back a) = a)
    {x : WPos} (h : Record.TwoEnds Cat K r (back x)) : Record.TwoEnds Cat K r' x := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := h
  refine ⟨fwd a, fwd b, fun h => hab (by rw [← hbfe a ha, h, hbfe b hb]), hfe a ha, hfe b hb, ?_, ?_, fun c hc hlc => ?_⟩
  · rw [hlink, hbfe a ha]; exact hla
  · rw [hlink, hbfe b hb]; exact hlb
  · rcases honly (back c) (hbe c hc) ((hlink x c).mp hlc) with h | h
    · left; rw [← hfbe c hc, h]
    · right; rw [← hfbe c hc, h]

/-- **The operations of a move in series**: consecutive records of the list are in series. -/
def Record.SeriesChain : Record → List Record → Prop
  | _, [] => True
  | r, r' :: rest => Record.RunSeries Cat K r r' ∧ Record.SeriesChain r' rest

/-- **A sequence of operations in series keeps the runs of the diagram.** -/
theorem plusRunInvW_of_chain : ∀ {r : Record} (rs : List Record), PlusRunInvW Cat K r →
    Record.SeriesChain Cat K r rs → PlusRunInvW Cat K (rs.getLastD r)
  | _, [], h, _ => h
  | _, r' :: rest, h, ⟨hs, hc⟩ => by
      have h' := plusRunInvW_of_series Cat K h hs
      have := plusRunInvW_of_chain rest h' hc
      cases rest with
      | nil => exact h'
      | cons r'' rest' => simpa [List.getLastD] using this

end SymPlGH.Paper.Section14Record
