module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvStage

/-!
# The record after the visit is covered by the catalogue (proof of Lemma 14.23)

The record after the visit of the unshaded bigon (Theorem 14.10, `The diagram`) is built face by face: the content of
each face rotated past the items of its shift, the cups placed, and the content rotated once more when a cup wraps
(`WBVisitKeys.contentStep`). Each of these steps keeps the program referring backwards on the listed letters, the
forms with bank wires and every node covered (`Record.CoverState`), so the record after the visit is covered when the
record before it is (`WBVisitKeys.visitRecord_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem visitCupsAt_program (P fi : ℕ) : ∀ (ps : List ℕ) (s : Record), (Record.cupsAt P fi ps s).program = s.program
  | [], _ => rfl
  | pos :: ps, s => by
    show (Record.cupsAt P fi ps (s.cupFace P fi pos)).program = _
    rw [visitCupsAt_program P fi ps, Record.cupFace_program]

theorem coverState_cupsAt (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (P fi : ℕ) :
    ∀ (ps : List ℕ) {s : Record}, Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) s →
      P < s.program.length →
      Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) (Record.cupsAt P fi ps s)
  | [], _, h, _ => h
  | pos :: ps, s, h, hP => by
    show Record.CoverState _ _ _ _ (Record.cupsAt P fi ps (s.cupFace P fi pos))
    exact coverState_cupsAt hCat hK P fi ps (h.cupFace hCat hK hP fi pos) (by rw [Record.cupFace_program]; exact hP)

/-- **A content step of the visit keeps the state**, with the program growing. -/
theorem coverState_contentStep (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (hs : VisitSpot r V) (hS : StageInv K letters r) {fi : ℕ} (hfi : fi < r.faces.length) {s : Record}
    (h : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) s)
    (hp : ∃ more, s.program = r.program ++ more) :
    Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) (V.contentStep (K := K) r ops fi s) ∧
      ∃ more, (V.contentStep (K := K) r ops fi s).program = r.program ++ more := by
  have Fi := faceFacts hs hS hfi
  have hPQ : V.PQ < r.program.length := hs.PQ_lt
  obtain ⟨more, hmore⟩ := hp
  set f := r.faces.getD fi ([], [], 0) with hf
  set C := V.faceCups r f
  set O := Record.faceReading f
  set N := Record.faceReading (V.faceAfter r f)
  set its := (O.take (V.shift r C O N)).map r.itemOf with hits
  have hin : ∀ it ∈ its, it.InProgram s.program := by
    intro it hit
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
    rw [hmore]
    exact item_inProgram_append more (Fi.items x hx).1
  have hw : ∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters := by
    intro it hit a he
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hit
    unfold Record.itemOf at he
    split at he <;> cases he
  have h₁ := h.rotItems ops hCat hK hrc fi its hin hw
  obtain ⟨m₁, e₁⟩ := Record.rotItems_grows ops fi its s
  set s₁ := Record.rotItems ops fi its s
  have hP₁ : V.PQ < s₁.program.length := by rw [e₁, hmore]; simp only [List.length_append]; omega
  have h₂ := coverState_cupsAt hCat hK V.PQ fi (cupPositions r C (startReading C N)) h₁ hP₁
  have e₂ := visitCupsAt_program V.PQ fi (cupPositions r C (startReading C N)) s₁
  set s₂ := Record.cupsAt V.PQ fi (cupPositions r C (startReading C N)) s₁
  have hc : V.contentStep (K := K) r ops fi s = if wraps C N then s₂.rotItemFace (K := K) ops fi (.node V.PQ false)
      else s₂ := rfl
  rw [hc]
  split
  · refine ⟨h₂.rotItemFace ops hCat hK hrc fi (by show V.PQ < s₂.program.length; rw [e₂]; exact hP₁)
      (fun a he => by cases he), ?_⟩
    obtain ⟨m₃, e₃⟩ := Record.rotItemFace_grows ops s₂ fi (.node V.PQ false)
    exact ⟨more ++ m₁ ++ m₃, by rw [e₃, e₂, e₁, hmore]; simp⟩
  · exact ⟨h₂, ⟨more ++ m₁, by rw [e₂, e₁, hmore]; simp⟩⟩

/-- **The record after the visit is covered by the catalogue.** -/
theorem visitRecord_coverState (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (hs : VisitSpot r V) (hS : StageInv K letters r) (hcov : r.Covered Cat K) :
    Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) (V.visitRecord r ops) := by
  have h₀ : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) (V.visitBase r) :=
    ⟨hS.backward, hS.exprsBelow, hS.programOn, fun fm hfm => ⟨fun N hN => (hS.formsInBanks fm hfm).1 N hN,
      fun N hN => (hS.formsInBanks fm hfm).2 N hN⟩, hcov⟩
  have key : ∀ (l : List ℕ) (s : Record), (∀ fi ∈ l, fi < r.faces.length) →
      Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) s → (∃ more, s.program = r.program ++ more) →
      Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b))
        (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s) := by
    intro l
    induction l with
    | nil => intro s _ h _; exact h
    | cons fi l ih =>
      intro s hl h hp
      obtain ⟨h', hp'⟩ := coverState_contentStep ops hCat hK hrc hs hS (hl fi List.mem_cons_self) h hp
      exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h' hp'
  rw [visitRecord_eq]
  exact key _ _ (fun fi h => List.mem_range.mp h) h₀ ⟨[], (List.append_nil _).symm⟩

theorem visitRecord_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (hs : VisitSpot r V) (hS : StageInv K letters r) (hcov : r.Covered Cat K) :
    (V.visitRecord r ops).Covered Cat K :=
  (visitRecord_coverState ops hCat hK hrc hs hS hcov).covered

end WBVisitKeys

end SymPlGH.Paper.Section14Record
