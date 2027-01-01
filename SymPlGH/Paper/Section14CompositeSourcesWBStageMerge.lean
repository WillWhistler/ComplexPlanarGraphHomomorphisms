module

public import SymPlGH.Paper.Section14CompositeSourcesWBStageVac
public import SymPlGH.Paper.Section14CompositeSourcesMoveShaded
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge

/-!
# The sources at the host visit and the merge of the unshaded bigon (Theorem 14.10, `The diagram`; Section 14.10,
Lemma 14.43)

The host visit rotates each content, places cups in it and rotates it back (`WBVisitKeys.contentStep`); the merge
rotates the two contents, juxtaposes them with the gathering map (`Record.mgJuxt`, the juxtaposition of the shaded
bigon), closes the content (`Record.mgClose`, the closing of the shaded bigon) and rotates it back, and the dead root
crossing is closed (`Record.rootCloseOp`). Every step grows the record (`sGrow_visitRec`, `sGrow_mergeCloseRoot`); with
the vacuum step, the term of the unshaded bigon grows the record (`sGrow_wbTerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)

/-! ## The host visit -/

section Visit

include hrot

theorem sGrow_contentStep (r : Record) (V : WBVisitKeys) (fi : ℕ) (s : Record) :
    Record.SGrow K s (V.contentStep (K := K) r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  split
  · exact ((sGrow_rotItems ops hrot fi _ s).trans (sGrow_cupsAt _ fi _ _)).trans (sGrow_rotItemFace ops hrot _ fi _)
  · exact (sGrow_rotItems ops hrot fi _ s).trans (sGrow_cupsAt _ fi _ _)

theorem sGrow_contentSteps (r : Record) (V : WBVisitKeys) :
    ∀ (l : List ℕ) (s : Record), Record.SGrow K s (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s => Record.SGrow.refl s
  | fi :: l, s => (sGrow_contentStep ops hrot r V fi s).trans (sGrow_contentSteps r V l _)

/-- **The record after the visit grows the record.** -/
theorem sGrow_visitRecord (r : Record) (V : WBVisitKeys) : Record.SGrow K r (V.visitRecord r ops) := by
  unfold WBVisitKeys.visitRecord
  refine Record.SGrow.trans ?_ (sGrow_contentSteps ops hrot r V _ _)
  exact sGrow_of_same ⟨[], by simp⟩ rfl rfl

end Visit

/-- **The host visit grows the record.** -/
theorem sGrow_visitRec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) (r : Record) (i : ℕ) :
    Record.SGrow K r (Record.visitRec ops r i) := by
  unfold Record.visitRec
  split
  · exact sGrow_visitRecord ops hrot r _
  · exact Record.SGrow.refl r

/-! ## The merge -/

theorem pushNodeS_programGrow (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNodeS ws acc p inv).2 = ws ++ more := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨[], by simp [pushNodeS]⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem pushAll_programGrow (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m₁, h₁⟩ := pushAll_programGrow ws xs
    obtain ⟨m₂, h₂⟩ := pushNodeS_programGrow (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
    exact ⟨m₁ ++ m₂, by simp only [pushAll]; rw [h₂, h₁, List.append_assoc]⟩

section Merge

include hrot

/-- **A rotation of a content by the letters of items grows the record.** -/
theorem sGrow_rotBy (s : Record) (fi : ℕ) (l : List (ℕ × Bool)) : Record.SGrow K s (s.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · next p ws hpa =>
    obtain ⟨more, hm⟩ := pushAll_programGrow s.program (Record.dualPairs l)
    rw [hpa] at hm
    exact (sGrow_of_same (s' := ({ s with program := ws } : Record)) ⟨more, hm⟩ rfl rfl).trans
      (sGrow_rotFace ops hrot _ fi p _)
  · exact Record.SGrow.refl s

omit hrot in
/-- **The juxtaposition of the two contents grows the record**: it is the juxtaposition of the shaded bigon. -/
theorem sGrow_mgJuxt (s : Record) (fB fD : ℕ) : Record.SGrow K s (s.mgJuxt ops fB fD) :=
  sGrow_sbJuxt ops s fB fD

omit hrot in
/-- **The closing of the merged content grows the record**: it is the closing of the shaded bigon. -/
theorem sGrow_mgClose (s : Record) (fi pos p : ℕ) (inv : Bool) : Record.SGrow K s (s.mgClose fi pos p inv) :=
  sGrow_sbClose s fi pos p inv

theorem sGrow_mgContent (r : Record) (i : ℕ) (vis : Bool) : Record.SGrow K r (r.mgContent i vis ops) := by
  unfold Record.mgContent
  dsimp only
  refine Record.SGrow.trans ?_ (sGrow_rotBy ops hrot _ _ _)
  split
  · exact (((sGrow_rotBy ops hrot r _ _).trans (sGrow_rotBy ops hrot _ _ _)).trans (sGrow_mgJuxt ops _ _ _)).trans
      (sGrow_mgClose _ _ _ _ _)
  · exact ((sGrow_rotBy ops hrot r _ _).trans (sGrow_rotBy ops hrot _ _ _)).trans (sGrow_mgJuxt ops _ _ _)

theorem sGrow_mergeOp (r : Record) (i : ℕ) (vis : Bool) : Record.SGrow K r (r.mergeOp i vis ops) := by
  unfold Record.mergeOp
  exact (sGrow_mgContent ops hrot r i vis).trans (sGrow_of_same ⟨[], by simp [Record.mgBase]⟩ rfl rfl)

omit hrot in
theorem sGrow_rootCloseOp (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    Record.SGrow K s (s.rootCloseOp fi pos v ρ) :=
  (sGrow_mgClose s fi pos ρ.2.1 (!ρ.2.2)).trans (sGrow_of_same ⟨[], by simp [Record.rootCloseOp]⟩ rfl rfl)

/-- **The merge with the dead root closed grows the record.** -/
theorem sGrow_mergeCloseRoot (r : Record) (i : ℕ) (vis : Bool) : Record.SGrow K r (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (sGrow_mergeOp ops hrot r i vis).trans (sGrow_rootCloseOp _ _ _ _ _)
    · exact sGrow_mergeOp ops hrot r i vis
  · exact sGrow_mergeOp ops hrot r i vis

end Merge

/-! ## The term -/

/-- **The term of the unshaded bigon grows the record**: the vacuum step, the host visit and the merge with the dead
root closed. -/
theorem sGrow_wbTerm
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) (r : Record) (i : ℕ) :
    Record.SGrow K r (let v := Record.vacRec ops r i
      (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i)) :=
  (sGrow_vacFull ops hrot r i).trans ((sGrow_visitRec ops hrot _ i).trans (sGrow_mergeCloseRoot ops hrot _ i _))

end SymPlGH.Paper.Section14Composite
