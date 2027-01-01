module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransferOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs

/-!
# Two faces merged into one transfer the runs (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

`Record.FaceMerge r R fB fD mF φ Gn β δ Rel G`: the record `R` has the program of `r`; its faces are those of `r`
without the face `fD`, the face `f` of `R` being the face `φ f` of `r`, and the face `mF` (the merged face, at the
face `fB` of `r`) has a new content `E`. The other faces keep their contents and their readings. The keys `Gn` are
removed with their crossings; they are read only in `fB` and `fD`; every other key keeps its items. The letters of `E`
go back by `β` to letters of the contents of `fB` and `fD`; two letters on one run of `E` go to letters joined by the
classes of `Rel`, a relation of the old diagram that contains the joins of the two contents, and back, `δ` takes each
step of `Rel` into one run of `E`, each letter of `E` lying on the run of `δ` of its image. A letter of the old
contents at a side of a removed key and two sides of one removed crossing are joined by `Rel` through the old letters
`G` of the removed sides. The target of `E` stands at the reading of `mF` as the letters it goes back to stand at the
reading of `r`, and every letter of an old target at a kept side has a letter of the target of `E` at that side, on
the run of its image. The markers of `E` are those of the two contents, with the same legs. Then `R` keeps the runs of
the diagram of `r`, given its chains (`Record.FaceMerge.runTransfer`, `Record.FaceMerge.plusRunInvW`), with no
created and no removed runs: the letters of `R` go back by `Record.mergeBackW`, the old letters forward by `Record.mergeFwdG`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## Two small facts -/

theorem eqvGen_of_map_steps {α γ : Type} {J : α → α → Prop} {J' : γ → γ → Prop} (g : α → γ)
    (h : ∀ a b, J a b → Relation.EqvGen J' (g a) (g b)) {a b : α} (hab : Relation.EqvGen J a b) :
    Relation.EqvGen J' (g a) (g b) := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A run of the content of a face is a run of the diagram. -/
theorem wLinked_of_faceLinked {r : Record} {f : ℕ} (hf : f < r.faces.length) {u v : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 u v) :
    Record.WLinked Cat K r (.content f u) (.content f v) := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨rfl, hf, hab⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ## The hypotheses -/

/-- **Two faces merged into one** (see the head of the file). -/
structure Record.FaceMerge (r R : Record) (fB fD mF : ℕ) (φ : ℕ → ℕ) (Gn : ℕ → Prop) (β : ℕ × ℕ → WPos)
    (δ : WPos → ℕ × ℕ) (Rel : WPos → WPos → Prop) (G : ℕ → ℕ → ℕ → WPos) : Prop where
  prog : R.program = r.program
  fB_lt : fB < r.faces.length
  fD_lt : fD < r.faces.length
  fB_ne : fB ≠ fD
  mF_lt : mF < R.faces.length
  face_lt : ∀ f < R.faces.length, φ f < r.faces.length
  face_mF : φ mF = fB
  face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f'
  face_ne : ∀ f < R.faces.length, φ f ≠ fD
  face_onto : ∀ g < r.faces.length, g ≠ fD → ∃ f < R.faces.length, φ f = g
  tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
    Record.nodeTagged Cat K r (Record.faceContent r (φ f))
  slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat r (φ f)
  kept : ∀ κ, ¬ Gn κ → Record.SideAgree r R κ
  goneNew : ∀ κ, Gn κ → (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d, (κ, p, d) ∉ Record.readoutItems R
  goneRead : ∀ κ, Gn κ → ∀ p d, (κ, p, d) ∉ Record.readoutItems r
  goneFace : ∀ f < r.faces.length, ∀ j κ c k : ℕ, Gn κ → (Record.readingSlots Cat r f)[j]? = some (κ, c, k) →
    f = fB ∨ f = fD
  letter : ∀ u, LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 u →
    ∃ fx y, (fx = fB ∨ fx = fD) ∧ β u = .content fx y ∧
      LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0 y
  linkRel : ∀ u v, LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 u v →
    Relation.EqvGen Rel (β u) (β v)
  relLinked : ∀ a b, Rel a b → Record.WLinked Cat K r a b
  relBack : ∀ a b, Rel a b →
    LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 (δ a) (δ b)
  letterBack : ∀ u, LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 u →
    LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 u (δ (β u))
  joinRel : ∀ fx, (fx = fB ∨ fx = fD) → ∀ (y z : ℕ × ℕ) (φ' : Bool),
    RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0 y z φ' →
    Rel (.content fx y) (.content fx z)
  goneJoin : ∀ (f : ℕ) (y : ℕ × ℕ) (κ c k : ℕ), Gn κ → Record.WJoin Cat K r (.content f y) (.side κ c k) →
    Relation.EqvGen Rel (.content f y) (G κ c k)
  goneSide : ∀ κ c k κ' c' k' : ℕ, Gn κ → Record.WJoin Cat K r (.side κ c k) (.side κ' c' k') →
    Relation.EqvGen Rel (G κ c k) (G κ' c' k')
  tgtOld : Record.SlotLinked Cat K r (Record.readingSlots Cat R mF)
    ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0).map β)
  tgtNew : ∀ fx, (fx = fB ∨ fx = fD) → ∀ (j : ℕ) (y : ℕ × ℕ) (b : Bool) (κ c k : ℕ),
    (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0)[j]? = some (y, b) →
    (Record.readingSlots Cat r fx)[j]? = some (κ, c, k) → ¬ Gn κ →
    ∃ (j' : ℕ) (u : ℕ × ℕ) (b' : Bool),
      (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0)[j']? =
        some (u, b') ∧ (Record.readingSlots Cat R mF)[j']? = some (κ, c, k) ∧
      LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 u
        (δ (.content fx y))
  marker : ∀ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)), ∃ fx e₀, (fx = fB ∨ fx = fD) ∧
    e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)) ∧ β (e.1, 0) = .content fx (e₀.1, 0) ∧
    e.2.1 = e₀.2.1
  marker' : ∀ fx, (fx = fB ∨ fx = fD) → ∀ e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)),
    ∃ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)), β (e.1, 0) = .content fx (e₀.1, 0)
  markerInj : ∀ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)),
    ∀ e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)), β (e.1, 0) = β (e'.1, 0) → e = e'
  markerBack : ∀ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)),
    LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 (e.1, 0)
      (δ (β (e.1, 0)))
  legs : ∀ f < r.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
    Record.markerLeaf Cat R e = Record.markerLeaf Cat r e ∧ Record.markerAux Cat K R e = Record.markerAux Cat K r e ∧
    Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
      Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2
  shared : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
    (Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q)

/-! ## The maps of the letters -/

open Classical in
/-- The face of the merged record at a face of the old one. -/
def mergeFaceInv (R : Record) (φ : ℕ → ℕ) (g : ℕ) : ℕ :=
  if h : ∃ f < R.faces.length, φ f = g then Classical.choose h else 0

/-- **The letters of the merged record, back**: a letter of the merged content to its image, a letter of another
face to the same letter at its old face, a side to itself. -/
def Record.mergeBackW (mF : ℕ) (φ : ℕ → ℕ) (β : ℕ × ℕ → WPos) : WPos → WPos
  | .content f u => if f = mF then β u else .content (φ f) u
  | .side κ c k => .side κ c k

open Classical in
/-- **The old letters, forward**: a letter of the two merged contents to the letter `δ` of it in the merged
content, a letter of another face to the same letter at its new face, a removed side to the letter `δ` of its old
letter `G`, a kept side to itself. -/
def Record.mergeFwdG (R : Record) (fB fD mF : ℕ) (φ : ℕ → ℕ) (Gn : ℕ → Prop) (δ : WPos → ℕ × ℕ)
    (G : ℕ → ℕ → ℕ → WPos) : WPos → WPos
  | .content f y => if f = fB ∨ f = fD then .content mF (δ (.content f y)) else .content (mergeFaceInv R φ f) y
  | .side κ c k => if Gn κ then .content mF (δ (G κ c k)) else .side κ c k

open Classical in
/-- **The old ends, forward**: a marker of the two merged contents to the marker of the merged content at it, every
other end as `Record.mergeFwdG`. -/
def Record.mergeFwdE (R : Record) (mF : ℕ) (β : ℕ × ℕ → WPos) (g : WPos → WPos) (a : WPos) : WPos :=
  if h : ∃ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)), β (e.1, 0) = a then
    .content mF ((Classical.choose h).1, 0) else g a

section Merge

variable {Cat K} {r R : Record} {fB fD mF : ℕ} {φ : ℕ → ℕ} {Gn : ℕ → Prop} {β : ℕ × ℕ → WPos}
  {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
  (h : Record.FaceMerge Cat K r R fB fD mF φ Gn β δ Rel G)
include h

theorem Record.FaceMerge.back_mF (u : ℕ × ℕ) : Record.mergeBackW mF φ β (.content mF u) = β u := by
  simp [Record.mergeBackW]

theorem Record.FaceMerge.back_other {f : ℕ} (hf : f ≠ mF) (u : ℕ × ℕ) :
    Record.mergeBackW mF φ β (.content f u) = .content (φ f) u := by
  simp [Record.mergeBackW, hf]

theorem Record.FaceMerge.inv_spec {g : ℕ} (hg : g < r.faces.length) (hgD : g ≠ fD) :
    mergeFaceInv R φ g < R.faces.length ∧ φ (mergeFaceInv R φ g) = g := by
  have hx := h.face_onto g hg hgD
  unfold mergeFaceInv
  rw [dif_pos hx]
  exact Classical.choose_spec hx

theorem Record.FaceMerge.inv_self {f : ℕ} (hf : f < R.faces.length) : mergeFaceInv R φ (φ f) = f := by
  obtain ⟨h1, h2⟩ := h.inv_spec (h.face_lt f hf) (h.face_ne f hf)
  exact h.face_inj _ h1 f hf h2

theorem Record.FaceMerge.inv_ne {g : ℕ} (hg : g < r.faces.length) (hgB : g ≠ fB) (hgD : g ≠ fD) :
    mergeFaceInv R φ g ≠ mF := by
  intro he
  have := (h.inv_spec hg hgD).2
  rw [he, h.face_mF] at this
  exact hgB this.symm

theorem Record.FaceMerge.other_ne {f : ℕ} (hf : f < R.faces.length) (hm : f ≠ mF) : φ f ≠ fB ∧ φ f ≠ fD := by
  refine ⟨fun he => hm (h.face_inj f hf mF h.mF_lt (by rw [he, h.face_mF])), h.face_ne f hf⟩

theorem Record.FaceMerge.fwd_fB (y : ℕ × ℕ) {f : ℕ} (hf : f = fB ∨ f = fD) :
    Record.mergeFwdG R fB fD mF φ Gn δ G (.content f y) = .content mF (δ (.content f y)) := by
  simp [Record.mergeFwdG, hf]

theorem Record.FaceMerge.fwd_other (y : ℕ × ℕ) {f : ℕ} (hB : f ≠ fB) (hD : f ≠ fD) :
    Record.mergeFwdG R fB fD mF φ Gn δ G (.content f y) = .content (mergeFaceInv R φ f) y := by
  simp [Record.mergeFwdG, hB, hD]

theorem Record.FaceMerge.fwd_gone {κ : ℕ} (hg : Gn κ) (c k : ℕ) :
    Record.mergeFwdG R fB fD mF φ Gn δ G (.side κ c k) = .content mF (δ (G κ c k)) := by
  simp [Record.mergeFwdG, hg]

theorem Record.FaceMerge.fwd_kept {κ : ℕ} (hg : ¬ Gn κ) (c k : ℕ) :
    Record.mergeFwdG R fB fD mF φ Gn δ G (.side κ c k) = .side κ c k := by
  simp [Record.mergeFwdG, hg]

/-- A run of the merged content is a run of the merged diagram. -/
theorem Record.FaceMerge.linked_mF {u v : ℕ × ℕ}
    (hl : LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 u v) :
    Record.WLinked Cat K R (.content mF u) (.content mF v) := by
  refine wLinked_of_faceLinked Cat K h.mF_lt ?_
  rw [h.prog]; exact hl

theorem Record.FaceMerge.rel_linked {a b : WPos} (hab : Relation.EqvGen Rel a b) : Record.WLinked Cat K r a b :=
  eqvGen_of_map_steps id h.relLinked hab

theorem Record.FaceMerge.rel_back {a b : WPos} (hab : Relation.EqvGen Rel a b) :
    LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0 (δ a) (δ b) :=
  eqvGen_of_map_steps δ (fun a b hr => h.relBack a b hr) hab

theorem Record.FaceMerge.not_gone_side {κ c k : ℕ} (hx : Record.WLetter Cat K R (.side κ c k)) : ¬ Gn κ := by
  intro hg
  obtain ⟨h1, h2⟩ := h.goneNew κ hg
  rcases hx with ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩
  · exact h1 p hp
  · exact h2 p d hp

theorem Record.FaceMerge.not_gone_end {κ c k : ℕ} (hx : Record.WEnd Cat K R (.side κ c k)) : ¬ Gn κ := by
  intro hg
  obtain ⟨p, d, hp, -⟩ := hx
  exact (h.goneNew κ hg).2 p d hp

theorem Record.FaceMerge.not_gone_end_old {κ c k : ℕ} (hx : Record.WEnd Cat K r (.side κ c k)) : ¬ Gn κ := by
  intro hg
  obtain ⟨p, d, hp, -⟩ := hx
  exact h.goneRead κ hg p d hp

/-! ## The joins of the merged diagram go into runs of the old one -/

theorem Record.FaceMerge.join_back (a b : WPos) (hab : Record.WJoin Cat K R a b) :
    Record.WLinked Cat K r (Record.mergeBackW mF φ β a) (Record.mergeBackW mF φ β b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hf, φ', hj⟩ := hab
      by_cases hm : f = mF
      · subst hm
        rw [h.back_mF, h.back_mF]
        refine h.rel_linked (h.linkRel x y (Relation.EqvGen.rel _ _ ⟨φ', ?_⟩))
        rw [← h.prog]; exact hj
      · rw [h.back_other hm, h.back_other hm]
        refine Relation.EqvGen.rel _ _ ⟨rfl, h.face_lt f hf, φ', ?_⟩
        rw [← h.tag f hf hm, ← h.prog]; exact hj
    | side κ c k =>
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      show Record.WLinked Cat K r (Record.mergeBackW mF φ β (.content f x)) (.side κ c k)
      by_cases hm : f = mF
      · subst hm
        rw [h.back_mF]
        have ht : ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0).map β)[j]? =
            some (β x) := by
          simp only [tgtL, List.map_map, List.getElem?_map]
          rw [← h.prog, hj]; rfl
        exact Relation.EqvGen.symm _ _ (h.tgtOld.2 j κ c k _ hs ht)
      · rw [h.back_other hm]
        refine Relation.EqvGen.rel _ _ ⟨h.face_lt f hf, j, b, ?_, ?_⟩
        · rw [← h.tag f hf hm, ← h.prog]; exact hj
        · rw [← h.slots f hf hm]; exact hs
  | side κ c k =>
    cases b with
    | content f y => exact hab.elim
    | side κ' c' k' =>
      show Record.WLinked Cat K r (.side κ c k) (.side κ' c' k')
      by_cases hg : Gn κ
      · exfalso
        obtain ⟨-, hc⟩ := hab
        obtain ⟨h1, h2⟩ := h.goneNew κ hg
        rcases hc with ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩
        · exact h1 p hp
        · exact h2 p d hp
      · exact Relation.EqvGen.rel _ _ (((h.kept κ hg).join c k κ' c' k').mp hab)

theorem Record.FaceMerge.linked_back {a b : WPos} (hab : Record.WLinked Cat K R a b) :
    Record.WLinked Cat K r (Record.mergeBackW mF φ β a) (Record.mergeBackW mF φ β b) :=
  eqvGen_of_map_steps _ h.join_back hab

/-! ## The joins of the old diagram go into runs of the merged one -/

theorem Record.FaceMerge.join_fwd (a b : WPos) (hab : Record.WJoin Cat K r a b) :
    Record.WLinked Cat K R (Record.mergeFwdG R fB fD mF φ Gn δ G a) (Record.mergeFwdG R fB fD mF φ Gn δ G b) := by
  cases a with
  | content f y =>
    cases b with
    | content f' z =>
      obtain ⟨rfl, hf, φ', hj⟩ := hab
      by_cases hBD : f = fB ∨ f = fD
      · rw [h.fwd_fB y hBD, h.fwd_fB z hBD]
        exact h.linked_mF (h.relBack _ _ (h.joinRel f hBD y z φ' hj))
      · rw [not_or] at hBD
        rw [h.fwd_other y hBD.1 hBD.2, h.fwd_other z hBD.1 hBD.2]
        obtain ⟨hlt, he⟩ := h.inv_spec hf hBD.2
        have hne := h.inv_ne hf hBD.1 hBD.2
        refine Relation.EqvGen.rel _ _ ⟨rfl, hlt, φ', ?_⟩
        rw [h.tag _ hlt hne, he, h.prog]; exact hj
    | side κ c k =>
      by_cases hg : Gn κ
      · have hBD : f = fB ∨ f = fD := by
          obtain ⟨hf, j, b, -, hs⟩ := hab
          exact h.goneFace f hf j κ c k hg hs
        rw [h.fwd_fB y hBD, h.fwd_gone hg]
        exact h.linked_mF (h.rel_back (h.goneJoin f y κ c k hg hab))
      · rw [h.fwd_kept hg]
        obtain ⟨hf, j, b, hj, hs⟩ := hab
        by_cases hBD : f = fB ∨ f = fD
        · rw [h.fwd_fB y hBD]
          obtain ⟨j', u, b', hj', hs', hl⟩ := h.tgtNew f hBD j y b κ c k hj hs hg
          refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h.linked_mF hl))
            (Relation.EqvGen.rel (WPos.content mF u) (WPos.side κ c k) ⟨h.mF_lt, j', b', ?_, hs'⟩)
          rw [h.prog]; exact hj'
        · rw [not_or] at hBD
          rw [h.fwd_other y hBD.1 hBD.2]
          obtain ⟨hlt, he⟩ := h.inv_spec hf hBD.2
          have hne := h.inv_ne hf hBD.1 hBD.2
          refine Relation.EqvGen.rel _ _ ⟨hlt, j, b, ?_, ?_⟩
          · rw [h.tag _ hlt hne, he, h.prog]; exact hj
          · rw [h.slots _ hlt hne, he]; exact hs
  | side κ c k =>
    cases b with
    | content f z => exact hab.elim
    | side κ' c' k' =>
      have hκ : κ' = κ := hab.1.symm
      subst hκ
      by_cases hg : Gn κ'
      · rw [h.fwd_gone hg, h.fwd_gone hg]
        exact h.linked_mF (h.rel_back (h.goneSide κ' c k κ' c' k' hg hab))
      · rw [h.fwd_kept hg, h.fwd_kept hg]
        exact Relation.EqvGen.rel _ _ (((h.kept κ' hg).join c k κ' c' k').mpr hab)

theorem Record.FaceMerge.linked_fwd {a b : WPos} (hab : Record.WLinked Cat K r a b) :
    Record.WLinked Cat K R (Record.mergeFwdG R fB fD mF φ Gn δ G a) (Record.mergeFwdG R fB fD mF φ Gn δ G b) :=
  eqvGen_of_map_steps _ h.join_fwd hab

/-! ## Every letter lies on the run of the image of its image -/

theorem Record.FaceMerge.fwd_back_other {f : ℕ} (hf : f < R.faces.length) (hm : f ≠ mF) (u : ℕ × ℕ) :
    Record.mergeFwdG R fB fD mF φ Gn δ G (Record.mergeBackW mF φ β (.content f u)) = .content f u := by
  obtain ⟨hB, hD⟩ := h.other_ne hf hm
  rw [h.back_other hm, h.fwd_other u hB hD, h.inv_self hf]

/-- The letters of the merged content, of the other faces, and the kept sides lie on the runs of the images of
their images. -/
theorem Record.FaceMerge.linked_fwd_back {x : WPos}
    (hx : Record.WLetter Cat K R x ∨ ∃ κ c k, x = .side κ c k ∧ ¬ Gn κ) :
    Record.WLinked Cat K R x (Record.mergeFwdG R fB fD mF φ Gn δ G (Record.mergeBackW mF φ β x)) := by
  cases x with
  | content f u =>
    have hx' : f < R.faces.length ∧
        RunLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) u := by
      rcases hx with hx | ⟨_, _, _, hx, _⟩
      · exact hx
      · cases hx
    by_cases hm : f = mF
    · subst hm
      have hu : LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0 u := by
        rw [← h.prog]; exact hx'.2
      obtain ⟨fx, y, hfx, hb, -⟩ := h.letter u hu
      rw [h.back_mF, hb, h.fwd_fB y hfx, ← hb]
      exact h.linked_mF (h.letterBack u hu)
    · rw [h.fwd_back_other hx'.1 hm]; exact Relation.EqvGen.refl _
  | side κ c k =>
    have hg : ¬ Gn κ := by
      rcases hx with hx | ⟨κ', c', k', hx, hg⟩
      · exact h.not_gone_side hx
      · cases hx; exact hg
    show Record.WLinked Cat K R (.side κ c k) (Record.mergeFwdG R fB fD mF φ Gn δ G (.side κ c k))
    rw [h.fwd_kept hg]; exact Relation.EqvGen.refl _

theorem Record.FaceMerge.end_fwd_back {a : WPos} (ha : Record.WEnd Cat K R a) :
    Record.WLinked Cat K R (Record.mergeFwdG R fB fD mF φ Gn δ G (Record.mergeBackW mF φ β a)) a := by
  cases a with
  | content f u =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hm : f = mF
    · subst hm
      obtain ⟨fx, e₀, hfx, -, hb, -⟩ := h.marker e he
      rw [h.back_mF, hb, h.fwd_fB _ hfx, ← hb]
      exact Relation.EqvGen.symm _ _ (h.linked_mF (h.markerBack e he))
    · rw [h.fwd_back_other hf hm]; exact Relation.EqvGen.refl _
  | side κ c k =>
    show Record.WLinked Cat K R (Record.mergeFwdG R fB fD mF φ Gn δ G (.side κ c k)) (.side κ c k)
    rw [h.fwd_kept (h.not_gone_end ha)]; exact Relation.EqvGen.refl _

/-- **A letter lies on the run of an end when their images do.** -/
theorem Record.FaceMerge.link_end {x a : WPos}
    (hx : Record.WLetter Cat K R x ∨ ∃ κ c k, x = .side κ c k ∧ ¬ Gn κ) (ha : Record.WEnd Cat K R a)
    (hl : Record.WLinked Cat K r (Record.mergeBackW mF φ β x) (Record.mergeBackW mF φ β a)) :
    Record.WLinked Cat K R x a :=
  Relation.EqvGen.trans _ _ _ (h.linked_fwd_back hx)
    (Relation.EqvGen.trans _ _ _ (h.linked_fwd hl) (h.end_fwd_back ha))

/-! ## The letters, the ends and the markers -/

theorem Record.FaceMerge.letter_back {x : WPos} (hx : Record.WLetter Cat K R x) :
    Record.WLetter Cat K r (Record.mergeBackW mF φ β x) := by
  cases x with
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    by_cases hm : f = mF
    · subst hm
      have hu' : LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0 u := by
        rw [← h.prog]; exact hu
      obtain ⟨fx, y, hfx, hb, hy⟩ := h.letter u hu'
      rw [h.back_mF, hb]
      refine ⟨?_, hy⟩
      rcases hfx with rfl | rfl
      · exact h.fB_lt
      · exact h.fD_lt
    · rw [h.back_other hm]
      refine ⟨h.face_lt f hf, ?_⟩
      rw [← h.tag f hf hm, ← h.prog]; exact hu
  | side κ c k =>
    exact ((h.kept κ (h.not_gone_side hx)).letter c k).mp hx

theorem Record.FaceMerge.not_marker_other {g : ℕ} (hB : g ≠ fB) (hD : g ≠ fD) (y : ℕ × ℕ) :
    ¬ ∃ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)), β (e.1, 0) = .content g y := by
  rintro ⟨e, he, hb⟩
  obtain ⟨fx, e₀, hfx, -, hb', -⟩ := h.marker e he
  rw [hb] at hb'
  cases hb'
  rcases hfx with rfl | rfl
  · exact hB rfl
  · exact hD rfl

theorem Record.FaceMerge.not_marker_side (κ c k : ℕ) :
    ¬ ∃ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF)), β (e.1, 0) = .side κ c k := by
  rintro ⟨e, he, hb⟩
  obtain ⟨fx, e₀, -, -, hb', -⟩ := h.marker e he
  rw [hb] at hb'
  cases hb'

theorem Record.FaceMerge.wend_fwd {a : WPos} (ha : Record.WEnd Cat K r a) :
    Record.WEnd Cat K R (Record.mergeFwdE Cat K R mF β (Record.mergeFwdG R fB fD mF φ Gn δ G) a) := by
  cases a with
  | content f y =>
    obtain ⟨hf, e₀, he₀, rfl⟩ := ha
    by_cases hBD : f = fB ∨ f = fD
    · have hx := h.marker' f hBD e₀ he₀
      unfold Record.mergeFwdE
      rw [dif_pos hx]
      exact ⟨h.mF_lt, _, (Classical.choose_spec hx).1, rfl⟩
    · rw [not_or] at hBD
      unfold Record.mergeFwdE
      rw [dif_neg (h.not_marker_other hBD.1 hBD.2 _), h.fwd_other _ hBD.1 hBD.2]
      obtain ⟨hlt, he⟩ := h.inv_spec hf hBD.2
      refine ⟨hlt, e₀, ?_, rfl⟩
      rw [h.tag _ hlt (h.inv_ne hf hBD.1 hBD.2), he]; exact he₀
  | side κ c k =>
    have hg := h.not_gone_end_old ha
    unfold Record.mergeFwdE
    rw [dif_neg (h.not_marker_side κ c k), h.fwd_kept hg]
    exact ((h.kept κ hg).wend c k).mpr ha

theorem Record.FaceMerge.wend_back {a : WPos} (ha : Record.WEnd Cat K R a) :
    Record.WEnd Cat K r (Record.mergeBackW mF φ β a) := by
  cases a with
  | content f u =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hm : f = mF
    · subst hm
      obtain ⟨fx, e₀, hfx, he₀, hb, -⟩ := h.marker e he
      rw [h.back_mF, hb]
      refine ⟨?_, e₀, he₀, rfl⟩
      rcases hfx with rfl | rfl
      · exact h.fB_lt
      · exact h.fD_lt
    · rw [h.back_other hm]
      refine ⟨h.face_lt f hf, e, ?_, rfl⟩
      rw [← h.tag f hf hm]; exact he
  | side κ c k => exact ((h.kept κ (h.not_gone_end ha)).wend c k).mp ha

theorem Record.FaceMerge.back_fwd_end {a : WPos} (ha : Record.WEnd Cat K r a) :
    Record.mergeBackW mF φ β (Record.mergeFwdE Cat K R mF β (Record.mergeFwdG R fB fD mF φ Gn δ G) a) = a := by
  cases a with
  | content f y =>
    obtain ⟨hf, e₀, he₀, rfl⟩ := ha
    by_cases hBD : f = fB ∨ f = fD
    · have hx := h.marker' f hBD e₀ he₀
      unfold Record.mergeFwdE
      rw [dif_pos hx, h.back_mF]
      exact (Classical.choose_spec hx).2
    · rw [not_or] at hBD
      unfold Record.mergeFwdE
      rw [dif_neg (h.not_marker_other hBD.1 hBD.2 _), h.fwd_other _ hBD.1 hBD.2,
        h.back_other (h.inv_ne hf hBD.1 hBD.2), (h.inv_spec hf hBD.2).2]
  | side κ c k =>
    have hg := h.not_gone_end_old ha
    unfold Record.mergeFwdE
    rw [dif_neg (h.not_marker_side κ c k), h.fwd_kept hg]
    rfl

theorem Record.FaceMerge.fwd_back_end {a : WPos} (ha : Record.WEnd Cat K R a) :
    Record.mergeFwdE Cat K R mF β (Record.mergeFwdG R fB fD mF φ Gn δ G) (Record.mergeBackW mF φ β a) = a := by
  cases a with
  | content f u =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hm : f = mF
    · subst hm
      rw [h.back_mF]
      have hx : ∃ e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)), β (e'.1, 0) = β (e.1, 0) :=
        ⟨e, he, rfl⟩
      unfold Record.mergeFwdE
      rw [dif_pos hx]
      have he' := h.markerInj _ (Classical.choose_spec hx).1 e he (Classical.choose_spec hx).2
      rw [he']
    · obtain ⟨hB, hD⟩ := h.other_ne hf hm
      rw [h.back_other hm]
      unfold Record.mergeFwdE
      rw [dif_neg (h.not_marker_other hB hD _), h.fwd_other _ hB hD, h.inv_self hf]
  | side κ c k =>
    have hg := h.not_gone_end ha
    show Record.mergeFwdE Cat K R mF β (Record.mergeFwdG R fB fD mF φ Gn δ G) (.side κ c k) = .side κ c k
    unfold Record.mergeFwdE
    rw [dif_neg (h.not_marker_side κ c k), h.fwd_kept hg]

/-- The legs of a marker of the merged content, from the old marker at it. -/
theorem Record.FaceMerge.marker_legs {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R mF))) :
    ∃ fx e₀, (fx = fB ∨ fx = fD) ∧ e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)) ∧
      β (e.1, 0) = .content fx (e₀.1, 0) ∧ e.2.1 = e₀.2.1 ∧
      Record.markerLeaf Cat R e = Record.markerLeaf Cat r e₀ ∧ Record.markerAux Cat K R e = Record.markerAux Cat K r e₀ ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 := by
  obtain ⟨fx, e₀, hfx, he₀, hb, hc⟩ := h.marker e he
  have hlt : fx < r.faces.length := by
    rcases hfx with rfl | rfl
    · exact h.fB_lt
    · exact h.fD_lt
  obtain ⟨l1, l2, l3⟩ := h.legs fx hlt e₀ he₀
  refine ⟨fx, e₀, hfx, he₀, hb, hc, ?_, ?_, ?_⟩
  · rw [← l1]; unfold Record.markerLeaf; rw [hc]
  · rw [← l2]; unfold Record.markerAux; rw [hc]
  · rw [hc]; exact l3

theorem Record.FaceMerge.aux_iff {a : WPos} (ha : Record.WEnd Cat K R a) :
    Record.AuxAt Cat K R a ↔ Record.AuxAt Cat K r (Record.mergeBackW mF φ β a) := by
  cases a with
  | content f u =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hm : f = mF
    · subst hm
      rw [h.back_mF]
      obtain ⟨fx, e₀, hfx, he₀, hb, hc, -, ha₀, -⟩ := h.marker_legs he
      have hlt : fx < r.faces.length := by
        rcases hfx with rfl | rfl
        · exact h.fB_lt
        · exact h.fD_lt
      rw [hb]
      constructor
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          have := markers_eq_of_fst he he' (Prod.mk.inj hy').1
          subst this
          exact .inl ⟨fx, _, rfl, hlt, e₀, he₀, rfl, by rw [← ha₀]; exact hx⟩
        · cases hy
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          have he0 : e' = e₀ := markers_eq_of_fst he' he₀ (by
            have := hy'; simp only [Prod.mk.injEq] at this; exact this.1.symm)
          subst he0
          exact .inl ⟨f, _, rfl, h.mF_lt, e, he, rfl, by rw [ha₀]; exact hx⟩
        · cases hy
    · rw [h.back_other hm]
      have ht := h.tag f hf hm
      constructor
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          rw [ht] at he'
          refine .inl ⟨φ f, _, rfl, h.face_lt f hf, e', he', hy', ?_⟩
          rw [← (h.legs (φ f) (h.face_lt f hf) e' he').2.1]; exact hx
        · cases hy
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          refine .inl ⟨f, _, rfl, hf, e', by rw [ht]; exact he', hy', ?_⟩
          rw [(h.legs (φ f) (h.face_lt f hf) e' he').2.1]; exact hx
        · cases hy
  | side κ c k =>
    have hg := h.not_gone_end ha
    show Record.AuxAt Cat K R (.side κ c k) ↔ Record.AuxAt Cat K r (.side κ c k)
    constructor
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hg).sideAux k).mp hx⟩
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hg).sideAux k).mpr hx⟩

theorem Record.FaceMerge.start_iff {a : WPos} (ha : Record.WEnd Cat K R a) :
    Record.StartAt Cat K R a ↔ Record.StartAt Cat K r (Record.mergeBackW mF φ β a) := by
  cases a with
  | content f u =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hm : f = mF
    · subst hm
      rw [h.back_mF]
      obtain ⟨fx, e₀, hfx, he₀, hb, hc, -, -, hs₀⟩ := h.marker_legs he
      have hlt : fx < r.faces.length := by
        rcases hfx with rfl | rfl
        · exact h.fB_lt
        · exact h.fD_lt
      rw [hb]
      constructor
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          have := markers_eq_of_fst he he' (Prod.mk.inj hy').1
          subst this
          exact .inl ⟨fx, _, rfl, hlt, e₀, he₀, rfl, by rw [← hs₀]; exact hx⟩
        · cases hy
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          have he0 : e' = e₀ := markers_eq_of_fst he' he₀ (by
            have := hy'; simp only [Prod.mk.injEq] at this; exact this.1.symm)
          subst he0
          exact .inl ⟨f, _, rfl, h.mF_lt, e, he, rfl, by rw [hs₀]; exact hx⟩
        · cases hy
    · rw [h.back_other hm]
      have ht := h.tag f hf hm
      constructor
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          rw [ht] at he'
          refine .inl ⟨φ f, _, rfl, h.face_lt f hf, e', he', hy', ?_⟩
          rw [← (h.legs (φ f) (h.face_lt f hf) e' he').2.2]; exact hx
        · cases hy
      · rintro (⟨f', y, hy, -, e', he', hy', hx⟩ | ⟨κ, k, hy, -⟩)
        · cases hy
          refine .inl ⟨f, _, rfl, hf, e', by rw [ht]; exact he', hy', ?_⟩
          rw [(h.legs (φ f) (h.face_lt f hf) e' he').2.2]; exact hx
        · cases hy
  | side κ c k =>
    have hg := h.not_gone_end ha
    show Record.StartAt Cat K R (.side κ c k) ↔ Record.StartAt Cat K r (.side κ c k)
    constructor
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hg).sideStart k).mp hx⟩
    · rintro (⟨f, y, hy, -⟩ | ⟨κ', k', hy, hx⟩)
      · cases hy
      · obtain ⟨rfl, rfl, rfl⟩ : κ = κ' ∧ c = 2 ∧ k = k' := by simpa using hy
        exact .inr ⟨κ, k, rfl, ((h.kept κ hg).sideStart k).mpr hx⟩

/-- An old face and old marker for each marker of the merged record. -/
theorem Record.FaceMerge.marker_old {f : ℕ} (hf : f < R.faces.length) {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f))) :
    ∃ f₀ e₀, f₀ < r.faces.length ∧ e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f₀)) ∧
      Record.mergeBackW mF φ β (.content f (e.1, 0)) = .content f₀ (e₀.1, 0) ∧ e.2.1 = e₀.2.1 ∧
      (f = mF ↔ (f₀ = fB ∨ f₀ = fD)) ∧ (f ≠ mF → f₀ = φ f ∧ e₀ = e) ∧
      Record.markerLeaf Cat R e = Record.markerLeaf Cat r e₀ ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 := by
  by_cases hm : f = mF
  · subst hm
    obtain ⟨fx, e₀, hfx, he₀, hb, hc, hl, -, hs⟩ := h.marker_legs he
    have hlt : fx < r.faces.length := by
      rcases hfx with rfl | rfl
      · exact h.fB_lt
      · exact h.fD_lt
    exact ⟨fx, e₀, hlt, he₀, by rw [h.back_mF]; exact hb, hc, ⟨fun _ => hfx, fun _ => rfl⟩,
      fun hne => absurd rfl hne, hl, hs⟩
  · have ht := h.tag f hf hm
    rw [ht] at he
    obtain ⟨l1, -, l3⟩ := h.legs (φ f) (h.face_lt f hf) e he
    refine ⟨φ f, e, h.face_lt f hf, he, h.back_other hm _, rfl, ⟨fun h' => absurd h' hm, fun h' => ?_⟩,
      fun _ => ⟨rfl, rfl⟩, l1, l3⟩
    exact absurd h' (by rw [not_or]; exact h.other_ne hf hm)

theorem Record.FaceMerge.codes (f f' : ℕ) (e e' : ℕ × ℕ × (ℕ × Bool))
    (he : e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)))
    (he' : e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f'))) (hf : f < R.faces.length)
    (hf' : f' < R.faces.length) (hc : e.2.1 = e'.2.1) (hr : PlusRunInvW Cat K r) : f = f' ∧ e = e' := by
  obtain ⟨f₀, e₀, hf₀, he₀, hb, hc₀, hiff, hoth, -⟩ := h.marker_old hf he
  obtain ⟨f₀', e₀', hf₀', he₀', hb', hc₀', hiff', hoth', -⟩ := h.marker_old hf' he'
  obtain ⟨hff, hee⟩ := hr.codes f₀ f₀' e₀ e₀' he₀ he₀' hf₀ hf₀' (by rw [← hc₀, ← hc₀', hc])
  subst hff hee
  by_cases hm : f = mF
  · have hm' : f' = mF := hiff'.mpr (hiff.mp hm)
    subst hm hm'
    refine ⟨rfl, h.markerInj e he e' he' ?_⟩
    rw [h.back_mF] at hb hb'
    rw [hb, hb']
  · have hm' : f' ≠ mF := fun h' => hm (hiff.mpr (hiff'.mp h'))
    obtain ⟨h1, h2⟩ := hoth hm
    obtain ⟨h1', h2'⟩ := hoth' hm'
    exact ⟨h.face_inj f hf f' hf' (h1.symm.trans h1'), h2.symm.trans h2'⟩

/-! ## The occurrences of the leaves -/

theorem Record.FaceMerge.occ_letter {q p : ℕ} {x : WPos} (hx : Record.WOcc Cat K R q p x) :
    Record.WLetter Cat K R x ∨ ∃ κ c k, x = .side κ c k ∧ ¬ Gn κ := by
  cases x with
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    exact .inl ⟨hf, runLetter_of_occ _ _ _ _ _ hu⟩
  | side κ c k =>
    refine .inr ⟨κ, c, k, rfl, fun hg => ?_⟩
    obtain ⟨-, hcr, -⟩ := hx
    obtain ⟨h1, h2⟩ := h.goneNew κ hg
    rcases hcr with ⟨p', hp, -⟩ | ⟨p', d, hp, -⟩
    · exact h1 p' hp
    · exact h2 p' d hp

theorem Record.FaceMerge.leaf_occ (hocc : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ (p : ℕ) (u : ℕ × ℕ),
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
        (Cat.flatAddr r.program q) p u →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (β u)) {q : ℕ} (hq : ∃ c o, r.program.getD q .empty = .letter c o) {p : ℕ} {x : WPos}
    (hx : Record.WOcc Cat K R q p x) :
    ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (Record.mergeBackW mF φ β x) := by
  cases x with
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    by_cases hm : f = mF
    · subst hm
      rw [h.back_mF]
      refine hocc q hq p u ?_
      rw [← h.prog]; exact hu
    · rw [h.back_other hm]
      refine ⟨.content (φ f) u, ⟨h.face_lt f hf, ?_⟩, Relation.EqvGen.refl _⟩
      rw [← h.tag f hf hm, ← h.prog]; exact hu
  | side κ c k =>
    rcases h.occ_letter hx with hl | ⟨κ', c', k', he, hg⟩
    · exact ⟨_, ((h.kept κ (h.not_gone_side hl)).occ q p c k).mp hx, Relation.EqvGen.refl _⟩
    · cases he
      exact ⟨_, ((h.kept κ hg).occ q p c k).mp hx, Relation.EqvGen.refl _⟩

/-! ## The transfer -/

/-- **Two faces merged into one transfer the runs**, with no created and no removed runs, the letter nodes of the
program being the old leaves. -/
theorem Record.FaceMerge.runTransfer (hr : PlusRunInvW Cat K r) (hch : Record.WRibbonsChain Cat K R)
    (hocc : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ (p : ℕ) (u : ℕ × ℕ),
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
        (Cat.flatAddr r.program q) p u →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (β u)) :
    Record.RunTransferO Cat K r R (Record.mergeBackW mF φ β)
      (Record.mergeFwdE Cat K R mF β (Record.mergeFwdG R fB fD mF φ Gn δ G)) (fun _ => False) (fun _ => False)
      (fun q => (∃ c o, r.program.getD q .empty = .letter c o) ∧ ∃ p x, Record.WOcc Cat K R q p x) where
  newClosed := fun _ _ _ hn => hn
  newArcs := fun _ _ hn => hn.elim
  newStarts := fun _ _ hn => hn.elim
  goneClosed := fun _ _ _ hn => hn
  letter := fun x hx _ => ⟨h.letter_back hx, id⟩
  linkBack := fun x y hxy => h.linked_back hxy
  linkEnd := fun x a hx _ ha _ hl => h.link_end (.inl hx) ha hl
  wend := fun a ha _ => ⟨h.wend_fwd ha, id⟩
  wend' := fun a ha _ => h.wend_back ha
  fbEnd := fun a ha _ => h.back_fwd_end ha
  bfEnd := fun a ha _ => h.fwd_back_end ha
  aux := fun a ha _ => h.aux_iff ha
  start := fun a ha _ => h.start_iff ha
  codes := fun f f' e e' he he' hf hf' hc => h.codes f f' e e' he he' hf hf' hc hr
  chains := hch
  oldLeaf := fun q hq => by
    by_cases ho : ∃ p x, Record.WOcc Cat K R q p x
    · exact .inl ⟨by rw [← h.prog]; exact hq, ho⟩
    · exact .inr (.inr fun p x hx => ho ⟨p, x, hx⟩)
  newNoOcc := by
    rintro q hq ⟨⟨c, o, he, -⟩, -⟩
    exfalso
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.prog]; exact hq)] at he
    cases he
  oldLt := fun q _ hq => by rw [← h.prog]; exact hq
  oldNode := fun q _ => by rw [h.prog]
  shared := fun q hq => h.shared q hq.1 hq.2
  leafOcc := fun q hq p x hx => h.leaf_occ hocc hq.1 hx
  newOcc := fun _ _ _ _ _ hn => hn

/-- **Two faces merged into one keep the runs of the diagram.** -/
theorem Record.FaceMerge.plusRunInvW (hr : PlusRunInvW Cat K r) (hch : Record.WRibbonsChain Cat K R)
    (hocc : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ (p : ℕ) (u : ℕ × ℕ),
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
        (Cat.flatAddr r.program q) p u →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (β u)) : PlusRunInvW Cat K R :=
  plusRunInvW_of_runTransferO (h.runTransfer hr hch hocc) hr

end Merge

end SymPlGH.Paper.Section14Record
