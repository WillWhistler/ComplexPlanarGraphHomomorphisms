module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxEnds

/-!
# The new runs of a tree put into a box (Lemma 14.39(d), Lemma 14.22)

The letters of the box on the run of no place of its target (`tbNew`) are closed along the runs of the new record,
which stay inside the box (`Record.TreeBox.new_linked`): a run leaves the box only at a place of its target. Such a run
is a run of the box between two ends of the box, the two partners of the tangle (`Record.TreeBox.newArcs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

/-- The statement closed along the runs: new on both sides, and inside the box. -/
def NewLink (a b : WPos) : Prop :=
  (tbNew Cat K r r' t a → tbNew Cat K r r' t b ∧ ∃ y z, a = .content r.faces.length y ∧ b = .content r.faces.length z ∧
    LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z) ∧
  (tbNew Cat K r r' t b → tbNew Cat K r r' t a ∧ ∃ y z, a = .content r.faces.length y ∧ b = .content r.faces.length z ∧
    LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z)

omit H in
theorem tbNew_of_linked {y z : ℕ × ℕ} (h : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z)
    (hy : tbNew Cat K r r' t (.content r.faces.length y)) : tbNew Cat K r r' t (.content r.faces.length z) :=
  ⟨rfl, fun ⟨j, hj, hl⟩ => hy.2 ⟨j, hj, h.trans _ _ _ hl⟩⟩

theorem not_new_tgt {f : ℕ} {a : ℕ × ℕ} {j : ℕ} {b : Bool}
    (htg : (runTgt (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f)) 0)[j]? =
      some (a, b)) : ¬ tbNew Cat K r r' t (.content f a) := by
  rintro ⟨rfl, hn⟩
  have hjl := (List.getElem?_eq_some_iff.mp htg).1
  refine hn ⟨j, by rw [← H.tgt]; exact hjl, ?_⟩
  have : (tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0) = a := by
    simp [tgtL, List.getD_eq_getElem?_getD, htg]
  rw [this]; exact Relation.EqvGen.refl _

theorem newLink_join {a b : WPos} (h : Record.WJoin Cat K r' a b) : NewLink (Cat := Cat) (K := K) (r := r) (r' := r') (t := t) a b := by
  match a, b, h with
  | .content f y, .content f' z, ⟨hff, hf, φ, hj⟩ =>
    subst hff
    refine ⟨fun hy => ?_, fun hz => ?_⟩
    · have hfe := hy.1; subst hfe
      have hl : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z := Relation.EqvGen.rel _ _ ⟨φ, hj⟩
      exact ⟨tbNew_of_linked hl hy, y, z, rfl, rfl, hl⟩
    · have hfe := hz.1; subst hfe
      have hl : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z := Relation.EqvGen.rel _ _ ⟨φ, hj⟩
      exact ⟨tbNew_of_linked (Relation.EqvGen.symm _ _ hl) hz, y, z, rfl, rfl, hl⟩
  | .content f y, .side κ c k, ⟨hf, j, b, htg, hsl⟩ =>
    exact ⟨fun hy => (H.not_new_tgt htg hy).elim, fun hz => hz.elim⟩
  | .side κ c k, .side κ' c' k', _ => exact ⟨fun h => h.elim, fun h => h.elim⟩

theorem newLink_linked {a b : WPos} (h : Record.WLinked Cat K r' a b) : NewLink (Cat := Cat) (K := K) (r := r) (r' := r') (t := t) a b := by
  induction h with
  | rel a b hab => exact H.newLink_join hab
  | refl a =>
    have key : tbNew Cat K r r' t a → ∃ y z, a = .content r.faces.length y ∧ a = .content r.faces.length z ∧
        LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z := by
      intro ha
      cases a with
      | content f y => exact ⟨y, y, by rw [ha.1], by rw [ha.1], Relation.EqvGen.refl _⟩
      | side _ _ _ => exact ha.elim
    exact ⟨fun ha => ⟨ha, key ha⟩, fun ha => ⟨ha, key ha⟩⟩
  | symm a b _ ih =>
    refine ⟨fun hb => ?_, fun ha => ?_⟩
    · obtain ⟨ha, y, z, h1, h2, hl⟩ := ih.2 hb
      exact ⟨ha, z, y, h2, h1, Relation.EqvGen.symm _ _ hl⟩
    · obtain ⟨hb, y, z, h1, h2, hl⟩ := ih.1 ha
      exact ⟨hb, z, y, h2, h1, Relation.EqvGen.symm _ _ hl⟩
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨fun ha => ?_, fun hc => ?_⟩
    · obtain ⟨hb, y, z, h1, h2, hl⟩ := ih₁.1 ha
      obtain ⟨hc, z', w, h3, h4, hl'⟩ := ih₂.1 hb
      rw [h2] at h3; cases h3
      exact ⟨hc, y, w, h1, h4, hl.trans _ _ _ hl'⟩
    · obtain ⟨hb, z', w, h3, h4, hl'⟩ := ih₂.2 hc
      obtain ⟨ha, y, z, h1, h2, hl⟩ := ih₁.2 hb
      rw [h2] at h3; cases h3
      exact ⟨ha, y, w, h1, h4, hl.trans _ _ _ hl'⟩

/-- **The new runs are closed along the runs of the new record.** -/
theorem newClosed {a b : WPos} (h : Record.WLinked Cat K r' a b) (ha : tbNew Cat K r r' t a) :
    tbNew Cat K r r' t b :=
  ((H.newLink_linked h).1 ha).1

/-- **A run of the new record through a new letter stays inside the box.** -/
theorem new_linked {y : ℕ × ℕ} {b : WPos} (h : Record.WLinked Cat K r' (.content r.faces.length y) b)
    (hy : tbNew Cat K r r' t (.content r.faces.length y)) :
    ∃ z, b = .content r.faces.length z ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z := by
  obtain ⟨-, y', z, h1, h2, hl⟩ := (H.newLink_linked h).1 hy
  cases h1
  exact ⟨z, h2, hl⟩

/-- **A new run has exactly two ends**: the partners of the tangle of the box at an end of the box. -/
theorem newArcs {x : WPos} (hx : Record.WLetter Cat K r' x) (hn : tbNew Cat K r r' t x) : Record.TwoEnds Cat K r' x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = .content r.faces.length y := by
    cases x with
    | content f y => exact ⟨y, by rw [hn.1]⟩
    | side _ _ _ => exact hn.elim
  have hfl : r.faces.length < r'.faces.length := by rw [H.flen]; omega
  have hlet : LetterAt (tbW Cat r') (tbBox Cat K r r') 0 y := hx.2
  obtain ⟨b, hb, hyb⟩ := H.tangle.cover y hlet
  -- the boundary point is an end
  have hnt : ∀ j, (TPt.t j).Valid (tbW Cat r') (tbBox Cat K r r') 0 →
      ¬ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y ((TPt.t j).letter (tbW Cat r') (tbBox Cat K r r') 0) := by
    intro j hj hl
    exact hn.2 ⟨j, by rw [← H.tgt]; exact hj, hl⟩
  have hns : ∀ j, ¬ (TPt.s j).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
    intro j hj
    have hs : (runSrc (tbW Cat r') (tbBox Cat K r r') 0).length = 0 := H.src
    simp only [TPt.Valid] at hj
    omega
  obtain ⟨e₁, rfl⟩ : ∃ e₁, b = .e e₁ := by
    cases b with
    | e x => exact ⟨x, rfl⟩
    | s j => exact (hns j hb).elim
    | t j => exact (hnt j hb hyb).elim
  have hπv := H.tangle.valid _ hb
  have hπl := H.tangle.link _ hb
  have hyπ : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y ((π (.e e₁)).letter (tbW Cat r') (tbBox Cat K r r') 0) :=
    hyb.trans _ _ _ hπl
  obtain ⟨e₂, he₂⟩ : ∃ e₂, π (.e e₁) = .e e₂ := by
    rcases hπ : π (.e e₁) with x | j | j
    · exact ⟨x, rfl⟩
    · rw [hπ] at hπv; exact (hns j hπv).elim
    · rw [hπ] at hπv hyπ; exact (hnt j hπv hyπ).elim
  rw [he₂] at hπv hyπ
  have hne : e₁ ≠ e₂ := by
    intro h; apply H.tangle.ne _ hb; rw [he₂, h]
  have hend : ∀ e, (TPt.e e).Valid (tbW Cat r') (tbBox Cat K r r') 0 →
      Record.WEnd Cat K r' (.content r.faces.length e) := fun e he => ⟨hfl, (endsAt_zero _ e).mp he⟩
  refine ⟨.content r.faces.length e₁, .content r.faces.length e₂, fun h => hne (by cases h; rfl), hend e₁ hb,
    hend e₂ hπv, linkedAt_wLinked (Cat := Cat) (K := K) hfl hyb, linkedAt_wLinked (Cat := Cat) (K := K) hfl hyπ,
    fun c hc hlc => ?_⟩
  obtain ⟨z, rfl, hlz⟩ := H.new_linked hlc hn
  obtain ⟨-, e, he, hze⟩ := hc
  have hzv : (TPt.e z).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
    show z ∈ endsAt _ _; rw [endsAt_zero]; exact ⟨e, he, hze⟩
  rcases H.tangle.exact hb hzv (hyb.symm.trans _ _ _ hlz) with h | h
  · left; cases h; rfl
  · right; rw [he₂] at h; cases h; rfl

end Record.TreeBox

end SymPlGH.Paper.Section14Record
