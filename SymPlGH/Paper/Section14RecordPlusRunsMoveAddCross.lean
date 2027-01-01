module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransferNewLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveLocalAdd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotFormsLift

/-!
# A crossing added with a wire between two contents (Lemma 14.39(d): an addition)

`Record.AddCross r R fD fB kM pM …`: the record `R` has the program and the expressions of `r`; its faces are those of
`r`, with the same contents and readings away from the faces `fD` and `fB`; it has one more crossing `kM`, by the
node `pM` of one letter, whose near side is read last in `fD` and whose far side is read last in `fB`; every other key
keeps its crossings and readout leaves. The new content of each of the two faces corresponds to the old one
(`LocalAdd`): its letters away from new letters go back to letters of the old content away from removed letters, the
joins of either go into runs of the other, the old targets stand at the old places, and the new content has one more
target, a new letter, at the end; the markers away from new and removed letters correspond, with the same legs.
The new letters, the letters of the new crossing and the removed letters are the created and removed runs. Then `R`
transfers the runs of `r` (`Record.AddCross.runTransferN`), given the facts of the created runs (their ends and starts,
the chains, the new leaves and the codes of their markers).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)


/-! ## The created and removed letters, and the maps of the letters -/

/-- **The created letters**: the new letters of the two contents and the letters of the sides of `kM`. -/
def Record.addNew (fD fB kM : ℕ) (ND NB : ℕ × ℕ → Prop) : WPos → Prop
  | .content f x => (f = fD ∧ ND x) ∨ (f = fB ∧ NB x)
  | .side κ _ _ => κ = kM

/-- **The removed letters**: the removed letters of the two old contents. -/
def Record.addGone (fD fB : ℕ) (GD GB : ℕ × ℕ → Prop) : WPos → Prop
  | .content f y => (f = fD ∧ GD y) ∨ (f = fB ∧ GB y)
  | .side _ _ _ => False

/-- The letters of the new record back, away from the created ones. -/
def Record.addBack0 (fD fB : ℕ) (βD βB : ℕ × ℕ → ℕ × ℕ) : WPos → WPos
  | .content f u => if f = fD then .content fD (βD u) else if f = fB then .content fB (βB u) else .content f u
  | .side κ c k => .side κ c k

open Classical in
/-- **The letters of the new record back**: the created letters to one fixed letter. -/
def Record.addBack (fD fB kM : ℕ) (βD βB : ℕ × ℕ → ℕ × ℕ) (ND NB : ℕ × ℕ → Prop) (x : WPos) : WPos :=
  if Record.addNew fD fB kM ND NB x then .side kM 0 0 else Record.addBack0 fD fB βD βB x

/-- **The old letters forward.** -/
def Record.addFwd (fD fB : ℕ) (φD φB : ℕ × ℕ → ℕ × ℕ) : WPos → WPos
  | .content f y => if f = fD then .content fD (φD y) else if f = fB then .content fB (φB y) else .content f y
  | .side κ c k => .side κ c k

/-- **A crossing added with a wire between two contents** (see the head of the file). -/
structure Record.AddCross (r R : Record) (fD fB kM pM : ℕ) (βD φD βB φB : ℕ × ℕ → ℕ × ℕ)
    (ND GD NB GB : ℕ × ℕ → Prop) (uD uB : ℕ × ℕ) (CED CEB : ℕ → ℕ → Prop) (NewLeaf : ℕ → Prop) : Prop where
  prog : R.program = r.program
  exprs : R.exprs = r.exprs
  len : R.faces.length = r.faces.length
  fD_lt : fD < r.faces.length
  fB_lt : fB < r.faces.length
  ne : fD ≠ fB
  tag : ∀ f, f ≠ fD → f ≠ fB → Record.nodeTagged Cat K R (Record.faceContent R f) =
    Record.nodeTagged Cat K r (Record.faceContent r f)
  slots : ∀ f, f ≠ fD → f ≠ fB → Record.readingSlots Cat R f = Record.readingSlots Cat r f
  slotsD : Record.readingSlots Cat R fD = Record.readingSlots Cat r fD ++ [(kM, 0, 0)]
  slotsB : Record.readingSlots Cat R fB = Record.readingSlots Cat r fB ++ [(kM, 1, 0)]
  tgtSlots : ∀ f < r.faces.length, (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).length =
    (Record.readingSlots Cat r f).length
  locD : LocalAdd (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD))
    (Record.nodeTagged Cat K R (Record.faceContent R fD)) βD φD ND GD uD CED
  locB : LocalAdd (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB))
    (Record.nodeTagged Cat K R (Record.faceContent R fB)) βB φB NB GB uB CEB
  ceLegs : ∀ c c', (CED c c' ∨ CEB c c') →
    Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2 =
      Record.runStarts Cat K r (legOfCode c').1 (legOfCode c').2.1 (legOfCode c').2.2 ∧
    Record.legAux Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2 =
      Record.legAux Cat K r (legOfCode c').1 (legOfCode c').2.1 (legOfCode c').2.2 ∧
    Record.legLeaf Cat r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2 =
      Record.legLeaf Cat r (legOfCode c').1 (legOfCode c').2.1 (legOfCode c').2.2
  kept : ∀ κ, κ ≠ kM → Record.SideAgree r R κ
  crossM : ∀ p, (kM, p) ∈ Record.crossingItems R ↔ p = pM
  freshC : ∀ p, (kM, p) ∉ Record.crossingItems r
  freshR : ∀ p d, (kM, p, d) ∉ Record.readoutItems R
  freshR' : ∀ p d, (kM, p, d) ∉ Record.readoutItems r
  slotFresh : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ kM
  lenM : Record.itemLen Cat R pM = 1
  occD : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ NewLeaf q → ∀ p x,
    OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fD)) (Cat.flatAddr r.program q) p x →
    ¬ ND x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD))
      (Cat.flatAddr r.program q) p y ∧ LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0 y (βD x)
  occB : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ NewLeaf q → ∀ p x,
    OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fB)) (Cat.flatAddr r.program q) p x →
    ¬ NB x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB))
      (Cat.flatAddr r.program q) p y ∧ LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0 y (βB x)
  occM : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ NewLeaf q → ∀ p c k, ¬ Record.WOcc Cat K R q p (.side kM c k)
  sharedEq : ∀ q, ¬ NewLeaf q → (Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q)
  -- the facts of the created runs
  newArcs : ∀ x, Record.WLetter Cat K R x → Record.addNew fD fB kM ND NB x → Record.TwoEnds Cat K R x
  newStarts : ∀ x, Record.WLetter Cat K R x → Record.addNew fD fB kM ND NB x →
    ((∃ f y, f < R.faces.length ∧ Record.WAuxEnd Cat K R f y ∧ Record.WLinked Cat K R x (.content f y)) ∨
     (∃ κ k, Record.WSideAux Cat R κ k ∧ Record.WLinked Cat K R x (.side κ 2 k))) →
    ∃! a, ((∃ f y, a = .content f y ∧ f < R.faces.length ∧ Record.WStart Cat K R f y) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat R κ k)) ∧ Record.WLinked Cat K R x a
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)) →
    e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f')) → f < R.faces.length →
    f' < R.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  chains : Record.WRibbonsChain Cat K R
  newLeafOcc : ∀ q, NewLeaf q → ∀ p x, Record.WOcc Cat K R q p x → Record.addNew fD fB kM ND NB x
  newLeafShared : ∀ q, NewLeaf q → ¬ Record.SharedLeaf K R q
  newLeafWires : ∀ q q', NewLeaf q → NewLeaf q' → ∀ p p' x y, Record.WOcc Cat K R q p x →
    Record.WOcc Cat K R q' p' y → Record.WLinked Cat K R x y → q = q' ∧ p = p'

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}


/-! ## The transfer -/

section Transfer

variable {r R : Record} {fD fB kM pM : ℕ} {βD φD βB φB : ℕ × ℕ → ℕ × ℕ} {ND GD NB GB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop} {NewLeaf : ℕ → Prop}
  (h : Record.AddCross Cat K r R fD fB kM pM βD φD βB φB ND GD NB GB uD uB CED CEB NewLeaf)
include h

theorem Record.AddCross.plusW : Cat.plusProgram R.program = Cat.plusProgram r.program := by rw [h.prog]

theorem Record.AddCross.lenIff (f : ℕ) : f < R.faces.length ↔ f < r.faces.length := by rw [h.len]

theorem Record.AddCross.slotFreshD : ∀ t ∈ Record.readingSlots Cat r fD, t.1 ≠ (kM, 0, 0).1 :=
  h.slotFresh fD h.fD_lt

theorem Record.AddCross.slotFreshB : ∀ t ∈ Record.readingSlots Cat r fB, t.1 ≠ (kM, 1, 0).1 :=
  h.slotFresh fB h.fB_lt

/-- **A join of the new diagram joins two created letters or two letters that are not created.** -/
theorem Record.AddCross.new_join (a b : WPos) (hab : Record.WJoin Cat K R a b) :
    Record.addNew fD fB kM ND NB a ↔ Record.addNew fD fB kM ND NB b := by
  have hne := h.ne
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hf, φ', hj⟩ := hab
      rw [h.plusW] at hj
      simp only [Record.addNew]
      by_cases hD : f = fD
      · have hj' : JoinsAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fD)) 0 x y :=
          hD ▸ ⟨φ', hj⟩
        have := h.locD.newJoin x y hj'
        simp only [hD, hne, true_and, false_and, or_false, this]
      · by_cases hB : f = fB
        · have hj' : JoinsAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fB)) 0 x y :=
            hB ▸ ⟨φ', hj⟩
          have := h.locB.newJoin x y hj'
          simp only [hB, Ne.symm hne, true_and, false_and, false_or, this]
        · simp [hD, hB]
    | side κ c k =>
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      rw [h.plusW] at hj
      simp only [Record.addNew]
      by_cases hD : f = fD
      · subst hD
        rcases h.locD.tgt_slot h.slotsD (h.tgtSlots _ h.fD_lt) h.slotFreshD hj hs with ⟨e, rfl⟩ | ⟨-, hk, -, hn, -⟩
        · simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -, -⟩ := e
          exact ⟨fun _ => rfl, fun _ => .inl ⟨rfl, h.locD.newU⟩⟩
        · constructor
          · rintro (⟨-, hx⟩ | ⟨hfb, -⟩)
            · exact absurd hx hn
            · exact absurd hfb hne
          · intro e; exact absurd e hk
      · by_cases hB : f = fB
        · subst hB
          rcases h.locB.tgt_slot h.slotsB (h.tgtSlots _ h.fB_lt) h.slotFreshB hj hs with ⟨e, rfl⟩ | ⟨-, hk, -, hn, -⟩
          · simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, -, -⟩ := e
            exact ⟨fun _ => rfl, fun _ => .inr ⟨rfl, h.locB.newU⟩⟩
          · constructor
            · rintro (⟨hfd, -⟩ | ⟨-, hx⟩)
              · exact absurd hfd hD
              · exact absurd hx hn
            · intro e; exact absurd e hk
        · rw [h.slots f hD hB] at hs
          have hk := h.slotFresh f ((h.lenIff f).mp hf) _ (List.mem_of_getElem? hs)
          constructor
          · rintro (⟨hfd, -⟩ | ⟨hfb, -⟩)
            · exact absurd hfd hD
            · exact absurd hfb hB
          · intro e; exact absurd e hk
  | side κ c k =>
    cases b with
    | content f y => exact hab.elim
    | side κ' c' k' =>
      obtain ⟨rfl, -⟩ := hab
      exact Iff.rfl

theorem Record.AddCross.back0_D (x : ℕ × ℕ) :
    Record.addBack0 fD fB βD βB (.content fD x) = .content fD (βD x) := by simp [Record.addBack0]

theorem Record.AddCross.back0_B (x : ℕ × ℕ) :
    Record.addBack0 fD fB βD βB (.content fB x) = .content fB (βB x) := by
  simp [Record.addBack0, Ne.symm h.ne]

theorem Record.AddCross.back0_other {f : ℕ} (hD : f ≠ fD) (hB : f ≠ fB) (x : ℕ × ℕ) :
    Record.addBack0 fD fB βD βB (.content f x) = .content f x := by simp [Record.addBack0, hD, hB]

theorem Record.AddCross.fwd_D (y : ℕ × ℕ) : Record.addFwd fD fB φD φB (.content fD y) = .content fD (φD y) := by
  simp [Record.addFwd]

theorem Record.AddCross.fwd_B (y : ℕ × ℕ) : Record.addFwd fD fB φD φB (.content fB y) = .content fB (φB y) := by
  simp [Record.addFwd, Ne.symm h.ne]

theorem Record.AddCross.fwd_other {f : ℕ} (hD : f ≠ fD) (hB : f ≠ fB) (y : ℕ × ℕ) :
    Record.addFwd fD fB φD φB (.content f y) = .content f y := by simp [Record.addFwd, hD, hB]

theorem Record.AddCross.notNewD {x : ℕ × ℕ} (hx : ¬ Record.addNew fD fB kM ND NB (.content fD x)) : ¬ ND x :=
  fun h' => hx (.inl ⟨rfl, h'⟩)

theorem Record.AddCross.notNewB {x : ℕ × ℕ} (hx : ¬ Record.addNew fD fB kM ND NB (.content fB x)) : ¬ NB x :=
  fun h' => hx (.inr ⟨rfl, h'⟩)

theorem Record.AddCross.faceLinkedR {f : ℕ} (hf : f < r.faces.length) {u v : ℕ × ℕ}
    (hl : LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0 u v) :
    Record.WLinked Cat K R (.content f u) (.content f v) := by
  refine wLinked_of_faceLinked Cat K (by rw [h.len]; exact hf) ?_
  rw [h.plusW]; exact hl

/-- **A join of the new diagram away from the created letters goes into a run of the old one.** -/
theorem Record.AddCross.join_back (a b : WPos) (hab : Record.WJoin Cat K R a b)
    (ha : ¬ Record.addNew fD fB kM ND NB a) :
    Record.WLinked Cat K r (Record.addBack0 fD fB βD βB a) (Record.addBack0 fD fB βD βB b) := by
  have hne := h.ne
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hf, φ', hj⟩ := hab
      rw [h.plusW] at hj
      have hf' := (h.lenIff f).mp hf
      by_cases hD : f = fD
      · subst hD
        rw [h.back0_D, h.back0_D]
        exact wLinked_of_faceLinked Cat K hf' (h.locD.joinBack x y ⟨φ', hj⟩ (h.notNewD ha))
      · by_cases hB : f = fB
        · subst hB
          rw [h.back0_B, h.back0_B]
          exact wLinked_of_faceLinked Cat K hf' (h.locB.joinBack x y ⟨φ', hj⟩ (h.notNewB ha))
        · rw [h.back0_other hD hB, h.back0_other hD hB]
          refine Relation.EqvGen.rel _ _ ⟨rfl, hf', φ', ?_⟩
          rw [← h.tag f hD hB]; exact hj
    | side κ c k =>
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      rw [h.plusW] at hj
      have hf' := (h.lenIff f).mp hf
      show Record.WLinked Cat K r (Record.addBack0 fD fB βD βB (.content f x)) (.side κ c k)
      by_cases hD : f = fD
      · subst hD
        rw [h.back0_D]
        rcases h.locD.tgt_slot h.slotsD (h.tgtSlots _ h.fD_lt) h.slotFreshD hj hs with ⟨-, rfl⟩ | ⟨-, -, hs0, -, b₀, hj0⟩
        · exact absurd h.locD.newU (h.notNewD ha)
        · exact Relation.EqvGen.rel _ _ ⟨hf', j, b₀, hj0, hs0⟩
      · by_cases hB : f = fB
        · subst hB
          rw [h.back0_B]
          rcases h.locB.tgt_slot h.slotsB (h.tgtSlots _ h.fB_lt) h.slotFreshB hj hs with ⟨-, rfl⟩ | ⟨-, -, hs0, -, b₀, hj0⟩
          · exact absurd h.locB.newU (h.notNewB ha)
          · exact Relation.EqvGen.rel _ _ ⟨hf', j, b₀, hj0, hs0⟩
        · rw [h.back0_other hD hB]
          refine Relation.EqvGen.rel _ _ ⟨hf', j, b, ?_, ?_⟩
          · rw [← h.tag f hD hB]; exact hj
          · rw [← h.slots f hD hB]; exact hs
  | side κ c k =>
    cases b with
    | content f y => exact hab.elim
    | side κ' c' k' =>
      have hκ : κ ≠ kM := ha
      exact Relation.EqvGen.rel _ _ (((h.kept κ hκ).join c k κ' c' k').mp hab)

/-- **A join of the old diagram away from the removed letters goes into a run of the new one.** -/
theorem Record.AddCross.join_fwd (a b : WPos) (hab : Record.WJoin Cat K r a b)
    (ha : ¬ Record.addGone fD fB GD GB a) :
    Record.WLinked Cat K R (Record.addFwd fD fB φD φB a) (Record.addFwd fD fB φD φB b) := by
  have hne := h.ne
  cases a with
  | content f y =>
    cases b with
    | content f' z =>
      obtain ⟨rfl, hf, φ', hj⟩ := hab
      by_cases hD : f = fD
      · subst hD
        rw [h.fwd_D, h.fwd_D]
        exact h.faceLinkedR hf (h.locD.joinFwd y z ⟨φ', hj⟩ fun g => ha (.inl ⟨rfl, g⟩))
      · by_cases hB : f = fB
        · subst hB
          rw [h.fwd_B, h.fwd_B]
          exact h.faceLinkedR hf (h.locB.joinFwd y z ⟨φ', hj⟩ fun g => ha (.inr ⟨rfl, g⟩))
        · rw [h.fwd_other hD hB, h.fwd_other hD hB]
          refine Relation.EqvGen.rel _ _ ⟨rfl, (h.lenIff f).mpr hf, φ', ?_⟩
          rw [h.tag f hD hB, h.plusW]; exact hj
    | side κ c k =>
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      show Record.WLinked Cat K R (Record.addFwd fD fB φD φB (.content f y)) (.side κ c k)
      by_cases hD : f = fD
      · subst hD
        rw [h.fwd_D]
        obtain ⟨-, y', b', hj', hs', hl⟩ := h.locD.tgt_fwd h.slotsD (h.tgtSlots _ h.fD_lt) hj hs
        refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h.faceLinkedR hf hl))
          (Relation.EqvGen.rel _ _ ⟨(h.lenIff _).mpr hf, j, b', by rw [h.plusW]; exact hj', hs'⟩)
      · by_cases hB : f = fB
        · subst hB
          rw [h.fwd_B]
          obtain ⟨-, y', b', hj', hs', hl⟩ := h.locB.tgt_fwd h.slotsB (h.tgtSlots _ h.fB_lt) hj hs
          refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h.faceLinkedR hf hl))
            (Relation.EqvGen.rel _ _ ⟨(h.lenIff _).mpr hf, j, b', by rw [h.plusW]; exact hj', hs'⟩)
        · rw [h.fwd_other hD hB]
          refine Relation.EqvGen.rel _ _ ⟨(h.lenIff f).mpr hf, j, b, ?_, ?_⟩
          · rw [h.tag f hD hB, h.plusW]; exact hj
          · rw [h.slots f hD hB]; exact hs
  | side κ c k =>
    cases b with
    | content f z => exact hab.elim
    | side κ' c' k' =>
      by_cases hκ : κ = kM
      · subst hκ
        exfalso
        obtain ⟨-, hc⟩ := hab
        rcases hc with ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩
        · exact h.freshC p hp
        · exact h.freshR' p d hp
      · exact Relation.EqvGen.rel _ _ (((h.kept κ hκ).join c k κ' c' k').mpr hab)

theorem Record.AddCross.legWords_eq : Record.legWords Cat K R = Record.legWords Cat K r := by
  funext i j; unfold Record.legWords; rw [h.prog, h.exprs]

theorem Record.AddCross.runStarts_eq : Record.runStarts Cat K R = Record.runStarts Cat K r := by
  funext i j o; unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [h.legWords_eq]

theorem Record.AddCross.markerAux_eq : Record.markerAux Cat K R = Record.markerAux Cat K r := by
  funext e; unfold Record.markerAux Record.legAux Record.legLetter; rw [h.legWords_eq]

/-- **The removed letters lie on whole runs of the old diagram.** -/
theorem Record.AddCross.gone_join (a b : WPos) (hab : Record.WJoin Cat K r a b) :
    Record.addGone fD fB GD GB a ↔ Record.addGone fD fB GD GB b := by
  have hne := h.ne
  cases a with
  | content f y =>
    cases b with
    | content f' z =>
      obtain ⟨rfl, hf, φ', hj⟩ := hab
      simp only [Record.addGone]
      by_cases hD : f = fD
      · subst hD
        have := h.locD.goneJoin y z ⟨φ', hj⟩
        simp only [true_and, hne, false_and, or_false, this]
      · by_cases hB : f = fB
        · subst hB
          have := h.locB.goneJoin y z ⟨φ', hj⟩
          simp only [true_and, hD, false_and, false_or, this]
        · simp [hD, hB]
    | side κ c k =>
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      simp only [Record.addGone, iff_false, not_or, not_and]
      refine ⟨fun hD => ?_, fun hB => ?_⟩
      · subst hD; exact (h.locD.tgtFwd j y b hj).1
      · subst hB; exact (h.locB.tgtFwd j y b hj).1
  | side κ c k =>
    cases b with
    | content f z => exact hab.elim
    | side κ' c' k' => exact Iff.rfl

theorem Record.AddCross.gone_linked {a b : WPos} (hab : Record.WLinked Cat K r a b) :
    Record.addGone fD fB GD GB a ↔ Record.addGone fD fB GD GB b := by
  induction hab with
  | rel a b hj => exact h.gone_join a b hj
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Record.AddCross.new_linked {a b : WPos} (hab : Record.WLinked Cat K R a b) :
    Record.addNew fD fB kM ND NB a ↔ Record.addNew fD fB kM ND NB b := by
  induction hab with
  | rel a b hj => exact h.new_join a b hj
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Record.AddCross.linked_back {a b : WPos} (hab : Record.WLinked Cat K R a b)
    (ha : ¬ Record.addNew fD fB kM ND NB a) :
    Record.WLinked Cat K r (Record.addBack0 fD fB βD βB a) (Record.addBack0 fD fB βD βB b) := by
  revert ha
  induction hab with
  | rel a b hj => exact fun ha => h.join_back a b hj ha
  | refl => exact fun _ => Relation.EqvGen.refl _
  | symm a b hab ih =>
    intro hb
    exact Relation.EqvGen.symm _ _ (ih fun ha => hb ((h.new_linked hab).mp ha))
  | trans a b c hab hbc ih₁ ih₂ =>
    intro ha
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha) (ih₂ fun hb => ha ((h.new_linked hab).mpr hb))

theorem Record.AddCross.linked_fwd {a b : WPos} (hab : Record.WLinked Cat K r a b)
    (ha : ¬ Record.addGone fD fB GD GB a) :
    Record.WLinked Cat K R (Record.addFwd fD fB φD φB a) (Record.addFwd fD fB φD φB b) := by
  revert ha
  induction hab with
  | rel a b hj => exact fun ha => h.join_fwd a b hj ha
  | refl => exact fun _ => Relation.EqvGen.refl _
  | symm a b hab ih =>
    intro hb
    exact Relation.EqvGen.symm _ _ (ih fun ha => hb ((h.gone_linked hab).mp ha))
  | trans a b c hab hbc ih₁ ih₂ =>
    intro ha
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha) (ih₂ fun hb => ha ((h.gone_linked hab).mpr hb))

/-- **A letter away from the created ones lies on the run of the image of its old letter.** -/
theorem Record.AddCross.bf {x : WPos} (hx : Record.WLetter Cat K R x) (hn : ¬ Record.addNew fD fB kM ND NB x) :
    Record.WLinked Cat K R x (Record.addFwd fD fB φD φB (Record.addBack0 fD fB βD βB x)) := by
  cases x with
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    rw [h.plusW] at hu
    have hf' := (h.lenIff f).mp hf
    by_cases hD : f = fD
    · subst hD
      rw [h.back0_D, h.fwd_D]
      exact h.faceLinkedR hf' (h.locD.bf u hu (h.notNewD hn))
    · by_cases hB : f = fB
      · subst hB
        rw [h.back0_B, h.fwd_B]
        exact h.faceLinkedR hf' (h.locB.bf u hu (h.notNewB hn))
      · rw [h.back0_other hD hB, h.fwd_other hD hB]
        exact Relation.EqvGen.refl _
  | side κ c k => exact Relation.EqvGen.refl _

/-- **A letter away from the created ones goes back to a letter away from the removed ones.** -/
theorem Record.AddCross.letter_back {x : WPos} (hx : Record.WLetter Cat K R x)
    (hn : ¬ Record.addNew fD fB kM ND NB x) :
    Record.WLetter Cat K r (Record.addBack0 fD fB βD βB x) ∧ ¬ Record.addGone fD fB GD GB (Record.addBack0 fD fB βD βB x) := by
  have hne := h.ne
  cases x with
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    rw [h.plusW] at hu
    have hf' := (h.lenIff f).mp hf
    by_cases hD : f = fD
    · subst hD
      rw [h.back0_D]
      obtain ⟨hl, hg⟩ := h.locD.letter u hu (h.notNewD hn)
      refine ⟨⟨hf', hl⟩, ?_⟩
      simp only [Record.addGone, true_and, hne, false_and, or_false]; exact hg
    · by_cases hB : f = fB
      · subst hB
        rw [h.back0_B]
        obtain ⟨hl, hg⟩ := h.locB.letter u hu (h.notNewB hn)
        refine ⟨⟨hf', hl⟩, ?_⟩
        simp only [Record.addGone, true_and, hD, false_and, false_or]; exact hg
      · rw [h.back0_other hD hB]
        refine ⟨⟨hf', by rw [← h.tag f hD hB]; exact hu⟩, ?_⟩
        simp [Record.addGone, hD, hB]
  | side κ c k =>
    have hκ : κ ≠ kM := hn
    exact ⟨((h.kept κ hκ).letter c k).mp hx, fun hg => hg⟩

/-! ## The ends -/

theorem Record.AddCross.wend_fwd {a : WPos} (ha : Record.WEnd Cat K r a) (hg : ¬ Record.addGone fD fB GD GB a) :
    Record.WEnd Cat K R (Record.addFwd fD fB φD φB a) ∧ ¬ Record.addNew fD fB kM ND NB (Record.addFwd fD fB φD φB a) := by
  have hne := h.ne
  cases a with
  | content f y =>
    obtain ⟨hf, e₀, he₀, rfl⟩ := ha
    have hf' := (h.lenIff f).mpr hf
    by_cases hD : f = fD
    · subst hD
      rw [h.fwd_D]
      obtain ⟨e, he, hn, -, hφ⟩ := h.locD.marker' e₀ he₀ fun g => hg (.inl ⟨rfl, g⟩)
      refine ⟨⟨hf', e, he, hφ⟩, ?_⟩
      rw [hφ]; rintro (⟨-, hx⟩ | ⟨hb, -⟩)
      · exact hn hx
      · exact hne hb
    · by_cases hB : f = fB
      · subst hB
        rw [h.fwd_B]
        obtain ⟨e, he, hn, -, hφ⟩ := h.locB.marker' e₀ he₀ fun g => hg (.inr ⟨rfl, g⟩)
        refine ⟨⟨hf', e, he, hφ⟩, ?_⟩
        rw [hφ]; rintro (⟨hd, -⟩ | ⟨-, hx⟩)
        · exact hD hd
        · exact hn hx
      · rw [h.fwd_other hD hB]
        refine ⟨⟨hf', e₀, by rw [h.tag f hD hB]; exact he₀, rfl⟩, ?_⟩
        rintro (⟨hd, -⟩ | ⟨hb, -⟩)
        · exact hD hd
        · exact hB hb
  | side κ c k =>
    have hκ : κ ≠ kM := by
      rintro rfl
      obtain ⟨p, d, hp, -⟩ := ha
      exact h.freshR' p d hp
    exact ⟨((h.kept κ hκ).wend c k).mpr ha, hκ⟩

theorem Record.AddCross.wend_back {a : WPos} (ha : Record.WEnd Cat K R a) (hn : ¬ Record.addNew fD fB kM ND NB a) :
    Record.WEnd Cat K r (Record.addBack0 fD fB βD βB a) ∧
      Record.addFwd fD fB φD φB (Record.addBack0 fD fB βD βB a) = a := by
  have hne := h.ne
  cases a with
  | content f y =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    have hf' := (h.lenIff f).mp hf
    by_cases hD : f = fD
    · subst hD
      rw [h.back0_D, h.fwd_D]
      obtain ⟨e₀, he₀, hb, hφ, -⟩ := h.locD.marker e he (h.notNewD hn)
      exact ⟨⟨hf', e₀, he₀, hb⟩, by rw [hb, hφ]⟩
    · by_cases hB : f = fB
      · subst hB
        rw [h.back0_B, h.fwd_B]
        obtain ⟨e₀, he₀, hb, hφ, -⟩ := h.locB.marker e he (h.notNewB hn)
        exact ⟨⟨hf', e₀, he₀, hb⟩, by rw [hb, hφ]⟩
      · rw [h.back0_other hD hB, h.fwd_other hD hB]
        exact ⟨⟨hf', e, by rw [← h.tag f hD hB]; exact he, rfl⟩, rfl⟩
  | side κ c k =>
    have hκ : κ ≠ kM := hn
    exact ⟨((h.kept κ hκ).wend c k).mp ha, rfl⟩

theorem Record.AddCross.back_fwd_end {a : WPos} (ha : Record.WEnd Cat K r a) (hg : ¬ Record.addGone fD fB GD GB a) :
    Record.addBack0 fD fB βD βB (Record.addFwd fD fB φD φB a) = a := by
  cases a with
  | content f y =>
    obtain ⟨hf, e₀, he₀, rfl⟩ := ha
    by_cases hD : f = fD
    · subst hD
      rw [h.fwd_D, h.back0_D]
      obtain ⟨e, -, -, hb, hφ⟩ := h.locD.marker' e₀ he₀ fun g => hg (.inl ⟨rfl, g⟩)
      rw [hφ, hb]
    · by_cases hB : f = fB
      · subst hB
        rw [h.fwd_B, h.back0_B]
        obtain ⟨e, -, -, hb, hφ⟩ := h.locB.marker' e₀ he₀ fun g => hg (.inr ⟨rfl, g⟩)
        rw [hφ, hb]
      · rw [h.fwd_other hD hB, h.back0_other hD hB]
  | side κ c k => rfl

theorem Record.AddCross.aux_iff {a : WPos} (ha : Record.WEnd Cat K R a) (hn : ¬ Record.addNew fD fB kM ND NB a) :
    Record.AuxAt Cat K R a ↔ Record.AuxAt Cat K r (Record.addBack0 fD fB βD βB a) := by
  cases a with
  | content f u =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    have hf' := (h.lenIff f).mp hf
    have key : ∀ (g : ℕ), g < r.faces.length → ∀ (v : ℕ × ℕ),
        (Record.AuxAt Cat K r (.content g v) ↔ Record.WAuxEnd Cat K r g v) := fun g hg v =>
      ⟨fun h' => by rcases h' with ⟨f', y, hy, -, hx⟩ | ⟨κ, k, hy, -⟩ <;> cases hy; exact hx,
        fun hx => .inl ⟨g, v, rfl, hg, hx⟩⟩
    have keyR : Record.AuxAt Cat K R (.content f (e.1, 0)) ↔ Record.WAuxEnd Cat K R f (e.1, 0) :=
      ⟨fun h' => by rcases h' with ⟨f', y, hy, -, hx⟩ | ⟨κ, k, hy, -⟩ <;> cases hy; exact hx,
        fun hx => .inl ⟨f, _, rfl, hf, hx⟩⟩
    rw [keyR]
    unfold Record.WAuxEnd
    rw [h.markerAux_eq]
    by_cases hD : f = fD
    · subst hD
      rw [h.back0_D, key _ hf']
      unfold Record.WAuxEnd
      exact h.locD.marker_iff (fun c => Record.markerAux Cat K r (0, c, (0, false))) (fun c c' hc => (h.ceLegs c c' (.inl hc)).2.1) he (h.notNewD hn)
    · by_cases hB : f = fB
      · subst hB
        rw [h.back0_B, key _ hf']
        unfold Record.WAuxEnd
        exact h.locB.marker_iff (fun c => Record.markerAux Cat K r (0, c, (0, false))) (fun c c' hc => (h.ceLegs c c' (.inr hc)).2.1) he (h.notNewB hn)
      · rw [h.back0_other hD hB, key _ hf']
        unfold Record.WAuxEnd
        rw [h.tag f hD hB]
  | side κ c k =>
    have hκ : κ ≠ kM := hn
    show Record.AuxAt Cat K R (.side κ c k) ↔ Record.AuxAt Cat K r (.side κ c k)
    constructor
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hκ).sideAux k).mp hx⟩
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hκ).sideAux k).mpr hx⟩

theorem Record.AddCross.start_iff {a : WPos} (ha : Record.WEnd Cat K R a) (hn : ¬ Record.addNew fD fB kM ND NB a) :
    Record.StartAt Cat K R a ↔ Record.StartAt Cat K r (Record.addBack0 fD fB βD βB a) := by
  cases a with
  | content f u =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    have hf' := (h.lenIff f).mp hf
    have key : ∀ (g : ℕ), g < r.faces.length → ∀ (v : ℕ × ℕ),
        (Record.StartAt Cat K r (.content g v) ↔ Record.WStart Cat K r g v) := fun g hg v =>
      ⟨fun h' => by rcases h' with ⟨f', y, hy, -, hx⟩ | ⟨κ, k, hy, -⟩ <;> cases hy; exact hx,
        fun hx => .inl ⟨g, v, rfl, hg, hx⟩⟩
    have keyR : Record.StartAt Cat K R (.content f (e.1, 0)) ↔ Record.WStart Cat K R f (e.1, 0) :=
      ⟨fun h' => by rcases h' with ⟨f', y, hy, -, hx⟩ | ⟨κ, k, hy, -⟩ <;> cases hy; exact hx,
        fun hx => .inl ⟨f, _, rfl, hf, hx⟩⟩
    rw [keyR]
    unfold Record.WStart
    simp only [h.runStarts_eq]
    by_cases hD : f = fD
    · subst hD
      rw [h.back0_D, key _ hf']
      unfold Record.WStart
      exact h.locD.marker_iff (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2)
        (fun c c' hc => (h.ceLegs c c' (.inl hc)).1) he (h.notNewD hn)
    · by_cases hB : f = fB
      · subst hB
        rw [h.back0_B, key _ hf']
        unfold Record.WStart
        exact h.locB.marker_iff (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2)
          (fun c c' hc => (h.ceLegs c c' (.inr hc)).1) he (h.notNewB hn)
      · rw [h.back0_other hD hB, key _ hf']
        unfold Record.WStart
        rw [h.tag f hD hB]
  | side κ c k =>
    have hκ : κ ≠ kM := hn
    show Record.StartAt Cat K R (.side κ c k) ↔ Record.StartAt Cat K r (.side κ c k)
    constructor
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hκ).sideStart k).mp hx⟩
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hκ).sideStart k).mpr hx⟩

/-- **An occurrence of an old leaf in the new diagram** is away from the created letters and goes back to an old
occurrence on the run of its image. -/
theorem Record.AddCross.leaf_occ {q : ℕ} (hq : ∃ c o, r.program.getD q .empty = .letter c o) (hnl : ¬ NewLeaf q)
    {p : ℕ} {x : WPos} (hx : Record.WOcc Cat K R q p x) :
    ¬ Record.addNew fD fB kM ND NB x ∧
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (Record.addBack0 fD fB βD βB x) := by
  have hne := h.ne
  cases x with
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    rw [h.prog] at hu
    have hf' := (h.lenIff f).mp hf
    by_cases hD : f = fD
    · subst hD
      obtain ⟨hn, y, hy, hl⟩ := h.occD q hq hnl p u hu
      refine ⟨?_, .content _ y, ⟨hf', hy⟩, ?_⟩
      · rintro (⟨-, hx⟩ | ⟨hb, -⟩)
        · exact hn hx
        · exact hne hb
      · rw [h.back0_D]; exact wLinked_of_faceLinked Cat K hf' hl
    · by_cases hB : f = fB
      · subst hB
        obtain ⟨hn, y, hy, hl⟩ := h.occB q hq hnl p u hu
        refine ⟨?_, .content _ y, ⟨hf', hy⟩, ?_⟩
        · rintro (⟨hd, -⟩ | ⟨-, hx⟩)
          · exact hD hd
          · exact hn hx
        · rw [h.back0_B]; exact wLinked_of_faceLinked Cat K hf' hl
      · refine ⟨?_, .content f u, ⟨hf', by rw [← h.tag f hD hB]; exact hu⟩,
          by rw [h.back0_other hD hB]; exact Relation.EqvGen.refl _⟩
        rintro (⟨hd, -⟩ | ⟨hb, -⟩)
        · exact hD hd
        · exact hB hb
  | side κ c k =>
    have hκ : κ ≠ kM := by rintro rfl; exact h.occM q hq hnl p c k hx
    exact ⟨hκ, .side κ c k, ((h.kept κ hκ).occ q p c k).mp hx, Relation.EqvGen.refl _⟩

open Classical in
theorem Record.AddCross.back_eq {x : WPos} (hn : ¬ Record.addNew fD fB kM ND NB x) :
    Record.addBack fD fB kM βD βB ND NB x = Record.addBack0 fD fB βD βB x := by
  simp only [Record.addBack, if_neg hn]

/-- **The added crossing transfers the runs.** -/
theorem Record.AddCross.runTransferN :
    Record.RunTransferN Cat K r R (Record.addBack fD fB kM βD βB ND NB) (Record.addFwd fD fB φD φB)
      (Record.addNew fD fB kM ND NB) (Record.addGone fD fB GD GB)
      (fun q => (∃ c o, r.program.getD q .empty = .letter c o) ∧ ¬ NewLeaf q) NewLeaf where
  newClosed := fun a b hab hn => (h.new_linked hab).mp hn
  newArcs := h.newArcs
  newStarts := h.newStarts
  goneClosed := fun a b hab hg => (h.gone_linked hab).mp hg
  letter := fun x hx hn => by rw [h.back_eq hn]; exact h.letter_back hx hn
  linkBack := fun x y hxy => by
    by_cases hn : Record.addNew fD fB kM ND NB x
    · have hn' := (h.new_linked hxy).mp hn
      simp only [Record.addBack, if_pos hn, if_pos hn']
      exact Relation.EqvGen.refl _
    · have hn' : ¬ Record.addNew fD fB kM ND NB y := fun h' => hn ((h.new_linked hxy).mpr h')
      rw [h.back_eq hn, h.back_eq hn']
      exact h.linked_back hxy hn
  linkEnd := fun x a hx hxn ha han hl => by
    rw [h.back_eq hxn, h.back_eq han] at hl
    have hg := (h.letter_back hx hxn).2
    have h1 := h.linked_fwd hl hg
    rw [(h.wend_back ha han).2] at h1
    exact Relation.EqvGen.trans _ _ _ (h.bf hx hxn) h1
  wend := fun a ha hg => h.wend_fwd ha hg
  wend' := fun a ha hn => by rw [h.back_eq hn]; exact (h.wend_back ha hn).1
  fbEnd := fun a ha hg => by rw [h.back_eq (h.wend_fwd ha hg).2]; exact h.back_fwd_end ha hg
  bfEnd := fun a ha hn => by rw [h.back_eq hn]; exact (h.wend_back ha hn).2
  aux := fun a ha hn => by rw [h.back_eq hn]; exact h.aux_iff ha hn
  start := fun a ha hn => by rw [h.back_eq hn]; exact h.start_iff ha hn
  codes := h.codes
  chains := h.chains
  oldLeaf := fun q hq => by
    by_cases hnl : NewLeaf q
    · exact .inr (.inr (.inr hnl))
    · exact .inl ⟨by rw [← h.prog]; exact hq, hnl⟩
  newNoOcc := fun q hq hsh => by
    exfalso
    obtain ⟨⟨c, o, he, -⟩, -⟩ := hsh
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.prog]; exact hq)] at he
    cases he
  oldLt := fun q _ hq => by rw [← h.prog]; exact hq
  oldNode := fun q _ => by rw [h.prog]
  shared := fun q hq => h.sharedEq q hq.2
  leafOcc := fun q hq p x hx => by
    obtain ⟨hn, y, hy, hl⟩ := h.leaf_occ hq.1 hq.2 hx
    exact ⟨y, hy, by rw [h.back_eq hn]; exact hl⟩
  newOcc := fun q hq p x hx => (h.leaf_occ hq.1 hq.2 hx).1
  newLeafOcc := h.newLeafOcc
  newLeafNot := fun q hq => ⟨fun ho => ho.2 hq, h.newLeafShared q hq⟩
  newLeafWires := h.newLeafWires

end Transfer

end SymPlGH.Paper.Section14Record
