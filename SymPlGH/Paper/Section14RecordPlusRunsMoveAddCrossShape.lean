module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCross

/-!
# The shape of a crossing added with a wire between two contents (Lemma 14.39(d): an addition)

`Record.AddShape`: the clauses of `Record.AddCross` on the faces, the readings, the contents and the crossings,
without the facts of the created runs and of the leaves. A join of the new diagram joins two created letters or two
letters that are not created (`Record.AddShape.new_join`), and `Record.AddShape.addCross` completes a shape with the
facts of the created runs and of the leaves to `Record.AddCross`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The shape of a crossing added with a wire between two contents** (see the head of the file). -/
structure Record.AddShape (r R : Record) (fD fB kM pM : ℕ) (βD φD βB φB : ℕ × ℕ → ℕ × ℕ)
    (ND GD NB GB : ℕ × ℕ → Prop) (uD uB : ℕ × ℕ) (CED CEB : ℕ → ℕ → Prop) : Prop where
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

variable {Cat K}

section Shape

variable {r R : Record} {fD fB kM pM : ℕ} {βD φD βB φB : ℕ × ℕ → ℕ × ℕ} {ND GD NB GB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  (h : Record.AddShape Cat K r R fD fB kM pM βD φD βB φB ND GD NB GB uD uB CED CEB)
include h

theorem Record.AddShape.plusW : Cat.plusProgram R.program = Cat.plusProgram r.program := by rw [h.prog]

theorem Record.AddShape.lenIff (f : ℕ) : f < R.faces.length ↔ f < r.faces.length := by rw [h.len]

theorem Record.AddShape.slotFreshD : ∀ t ∈ Record.readingSlots Cat r fD, t.1 ≠ (kM, 0, 0).1 :=
  h.slotFresh fD h.fD_lt

theorem Record.AddShape.slotFreshB : ∀ t ∈ Record.readingSlots Cat r fB, t.1 ≠ (kM, 1, 0).1 :=
  h.slotFresh fB h.fB_lt

theorem Record.AddShape.new_join (a b : WPos) (hab : Record.WJoin Cat K R a b) :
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

omit h in
/-- **A shape with the facts of the created runs and of the leaves is a crossing added with a wire.** -/
theorem Record.AddShape.addCross {NewLeaf : ℕ → Prop}
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD βB φB ND GD NB GB uD uB CED CEB)
    (occD : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ NewLeaf q → ∀ p x,
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fD)) (Cat.flatAddr r.program q) p x →
      ¬ ND x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD))
        (Cat.flatAddr r.program q) p y ∧ LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0 y (βD x))
    (occB : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ NewLeaf q → ∀ p x,
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fB)) (Cat.flatAddr r.program q) p x →
      ¬ NB x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Cat.flatAddr r.program q) p y ∧ LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0 y (βB x))
    (occM : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ NewLeaf q → ∀ p c k, ¬ Record.WOcc Cat K R q p (.side kM c k))
    (sharedEq : ∀ q, ¬ NewLeaf q → (Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q))
    (newArcs : ∀ x, Record.WLetter Cat K R x → Record.addNew fD fB kM ND NB x → Record.TwoEnds Cat K R x)
    (newStarts : ∀ x, Record.WLetter Cat K R x → Record.addNew fD fB kM ND NB x →
      ((∃ f y, f < R.faces.length ∧ Record.WAuxEnd Cat K R f y ∧ Record.WLinked Cat K R x (.content f y)) ∨
       (∃ κ k, Record.WSideAux Cat R κ k ∧ Record.WLinked Cat K R x (.side κ 2 k))) →
      ∃! a, ((∃ f y, a = .content f y ∧ f < R.faces.length ∧ Record.WStart Cat K R f y) ∨
             (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat R κ k)) ∧ Record.WLinked Cat K R x a)
    (codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)) →
      e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f')) → f < R.faces.length →
      f' < R.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e')
    (chains : Record.WRibbonsChain Cat K R)
    (newLeafOcc : ∀ q, NewLeaf q → ∀ p x, Record.WOcc Cat K R q p x → Record.addNew fD fB kM ND NB x)
    (newLeafShared : ∀ q, NewLeaf q → ¬ Record.SharedLeaf K R q)
    (newLeafWires : ∀ q q', NewLeaf q → NewLeaf q' → ∀ p p' x y, Record.WOcc Cat K R q p x →
      Record.WOcc Cat K R q' p' y → Record.WLinked Cat K R x y → q = q' ∧ p = p')
    : Record.AddCross Cat K r R fD fB kM pM βD φD βB φB ND GD NB GB uD uB CED CEB NewLeaf :=
  ⟨h.prog, h.exprs, h.len, h.fD_lt, h.fB_lt, h.ne, h.tag, h.slots, h.slotsD, h.slotsB, h.tgtSlots, h.locD, h.locB,
    h.ceLegs, h.kept, h.crossM, h.freshC, h.freshR, h.freshR', h.slotFresh, h.lenM, occD, occB, occM, sharedEq, newArcs, newStarts, codes, chains, newLeafOcc, newLeafShared, newLeafWires⟩

end Shape

end SymPlGH.Paper.Section14Record
