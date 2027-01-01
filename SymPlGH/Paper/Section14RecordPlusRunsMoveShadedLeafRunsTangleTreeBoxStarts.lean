module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxAux
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPairs

/-!
# The starts of the new runs of a tree put into a box (Lemma 14.39(d), Lemma 14.22)

A new run of a tree put into a box is a run of the box between two of its ends (`Record.TreeBox.newArcs`); if one of
its ends is auxiliary, the run starts at exactly one of them (`Record.boxPair_markerVal`), so it has exactly one start
(`Record.TreeBox.newStarts`). The auxiliary ends and the starts off the new runs are those of the old record
(`Record.TreeBox.auxStart`).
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

/-- **The auxiliary ends and the starts off the new runs are those of the old record.** -/
theorem auxStart (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r') {ta : List Item}
    (hlm : r'.exprLegs K (Record.faceContent r' r.faces.length) = some ([], ta))
    (hw : itemsWord r'.program ta = mapTreeWord r'.program t) {a : WPos}
    (ha : Record.WEnd Cat K r' a) (hn : ¬ tbNew Cat K r r' t a) :
    (Record.AuxAt Cat K r' a ↔ Record.AuxAt Cat K r (tbBack Cat K r r' t kf a)) ∧
      (Record.StartAt Cat K r' a ↔ Record.StartAt Cat K r (tbBack Cat K r r' t kf a)) := by
  match a, ha, hn with
  | .content f y, ha, hn =>
    have hf : f < r'.faces.length := ha.1
    rw [H.flen] at hf
    by_cases hfm : f < r.faces.length
    · rw [H.tbBack_old hfm]; exact H.auxStart_old hfm y
    · have hfe : f = r.faces.length := by omega
      subst hfe
      exact H.auxStart_box hinj htr hE hlm hw ha hn
  | .side κ c k, ⟨p, d, hp, hc, _⟩, _ =>
    subst hc
    obtain ⟨hp₀, hκt⟩ := (H.readNew κ p d).mp hp
    have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
      rintro ⟨i, hi, rfl⟩; exact H.freshR i p d hi hp₀
    rw [H.back_side_old hnf]
    exact H.auxStart_side hκt

/-- **A new run with an auxiliary end has exactly one start.** -/
theorem newStarts (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r') {ta : List Item}
    (hlm : r'.exprLegs K (Record.faceContent r' r.faces.length) = some ([], ta)) {x : WPos}
    (hx : Record.WLetter Cat K r' x) (hn : tbNew Cat K r r' t x)
    (haux : (∃ f y, f < r'.faces.length ∧ Record.WAuxEnd Cat K r' f y ∧ Record.WLinked Cat K r' x (.content f y)) ∨
      (∃ κ k, Record.WSideAux Cat r' κ k ∧ Record.WLinked Cat K r' x (.side κ 2 k))) :
    ∃! a, ((∃ f y, a = .content f y ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y) ∨
        (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) ∧ Record.WLinked Cat K r' x a := by
  obtain ⟨y, rfl⟩ : ∃ y, x = .content r.faces.length y := by
    cases x with
    | content f y => exact ⟨y, by rw [hn.1]⟩
    | side _ _ _ => exact hn.elim
  have hfl : r.faces.length < r'.faces.length := by rw [H.flen]; omega
  have hlet : LetterAt (tbW Cat r') (tbBox Cat K r r') 0 y := hx.2
  obtain ⟨b, hb, hyb⟩ := H.tangle.cover y hlet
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
  have hyπ := hyb.trans _ _ _ hπl
  obtain ⟨e₂, he₂⟩ : ∃ e₂, π (.e e₁) = .e e₂ := by
    rcases hπ : π (.e e₁) with x | j | j
    · exact ⟨x, rfl⟩
    · rw [hπ] at hπv; exact (hns j hπv).elim
    · rw [hπ] at hπv hyπ; exact (hnt j hπv hyπ).elim
  rw [he₂] at hπv hyπ
  have hyπ' : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y e₂ := hyπ
  have hyb' : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y e₁ := hyb
  obtain ⟨E₁, hE₁, hx₁⟩ := (endsAt_zero _ e₁).mp hb
  obtain ⟨E₂, hE₂, hx₂⟩ := (endsAt_zero _ e₂).mp hπv
  subst hx₁ hx₂
  have htwo : ∀ z, (TPt.e z).Valid (tbW Cat r') (tbBox Cat K r r') 0 →
      LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z → z = (E₁.1, 0) ∨ z = (E₂.1, 0) := by
    intro z hz hlz
    rcases H.tangle.exact hb hz (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hyb') hlz) with h | h
    · left; injection h
    · right; rw [he₂] at h; injection h
  have hmk : ∀ z e, e ∈ markers (tbBox Cat K r r') → z = (e.1, 0) →
      LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z → e = E₁ ∨ e = E₂ := by
    intro z e he hze hlz
    have hzv : (TPt.e z).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
      show z ∈ endsAt _ _; rw [endsAt_zero]; exact ⟨e, he, hze⟩
    rcases htwo z hzv hlz with h | h
    · left; exact markers_eq_of_fst he hE₁ (by rw [hze] at h; injection h)
    · right; exact markers_eq_of_fst he hE₂ (by rw [hze] at h; injection h)
  obtain ⟨i₁, j₁, o₁, i₂, j₂, o₂, hc₁, hc₂, ⟨u₁, v₁, a₁, hQ₁, hl₁, ha₁⟩, ⟨u₂, v₂, a₂, hQ₂, hl₂, ha₂⟩, hsum⟩ :=
    Record.boxPair_markerVal hinj htr hE hlm H.tangle hE₁ hE₂ he₂
  rw [markerVal_auxOrient hinj hQ₁ hl₁ ha₁, markerVal_auxOrient hinj hQ₂ hl₂ ha₂] at hsum
  have hA₁ : Record.markerAux Cat K r' E₁ = Record.legAux Cat K r' i₁ j₁ o₁ := by
    unfold Record.markerAux; rw [hc₁, legOfCode_legCode]
  have hA₂ : Record.markerAux Cat K r' E₂ = Record.legAux Cat K r' i₂ j₂ o₂ := by
    unfold Record.markerAux; rw [hc₂, legOfCode_legCode]
  have hS₁ : Record.runStarts Cat K r' (legOfCode E₁.2.1).1 (legOfCode E₁.2.1).2.1 (legOfCode E₁.2.1).2.2 =
      (Record.legLeaving Cat K r' i₁ j₁ o₁ && Record.legAux Cat K r' i₁ j₁ o₁) := by
    rw [hc₁, legOfCode_legCode]; rfl
  have hS₂ : Record.runStarts Cat K r' (legOfCode E₂.2.1).1 (legOfCode E₂.2.1).2.1 (legOfCode E₂.2.1).2.2 =
      (Record.legLeaving Cat K r' i₂ j₂ o₂ && Record.legAux Cat K r' i₂ j₂ o₂) := by
    rw [hc₂, legOfCode_legCode]; rfl
  have hauxE : Record.markerAux Cat K r' E₁ = true ∨ Record.markerAux Cat K r' E₂ = true := by
    rcases haux with ⟨f, y', hf, ⟨e, he, hye, hax⟩, hl⟩ | ⟨κ, k, -, hl⟩
    · obtain ⟨z, hz, hlz⟩ := H.new_linked hl hn
      cases hz
      rcases hmk _ e he hye hlz with rfl | rfl
      · left; exact hax
      · right; exact hax
    · obtain ⟨z, hz, -⟩ := H.new_linked hl hn
      cases hz
  rw [hA₁, hA₂] at hauxE
  have hone : (Record.runStarts Cat K r' (legOfCode E₁.2.1).1 (legOfCode E₁.2.1).2.1 (legOfCode E₁.2.1).2.2 = true ∧
      Record.runStarts Cat K r' (legOfCode E₂.2.1).1 (legOfCode E₂.2.1).2.1 (legOfCode E₂.2.1).2.2 = false) ∨
      (Record.runStarts Cat K r' (legOfCode E₁.2.1).1 (legOfCode E₁.2.1).2.1 (legOfCode E₁.2.1).2.2 = false ∧
      Record.runStarts Cat K r' (legOfCode E₂.2.1).1 (legOfCode E₂.2.1).2.1 (legOfCode E₂.2.1).2.2 = true) := by
    rw [hS₁, hS₂]
    revert hsum hauxE
    generalize Record.legAux Cat K r' i₁ j₁ o₁ = A₁
    generalize Record.legAux Cat K r' i₂ j₂ o₂ = A₂
    generalize Record.legLeaving Cat K r' i₁ j₁ o₁ = L₁
    generalize Record.legLeaving Cat K r' i₂ j₂ o₂ = L₂
    cases A₁ <;> cases A₂ <;> cases L₁ <;> cases L₂ <;> simp
  have hstart : ∀ a, ((∃ f y', a = .content f y' ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y') ∨
      (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) → Record.WLinked Cat K r' (.content r.faces.length y) a →
      (a = .content r.faces.length (E₁.1, 0) ∧
        Record.runStarts Cat K r' (legOfCode E₁.2.1).1 (legOfCode E₁.2.1).2.1 (legOfCode E₁.2.1).2.2 = true) ∨
      (a = .content r.faces.length (E₂.1, 0) ∧
        Record.runStarts Cat K r' (legOfCode E₂.2.1).1 (legOfCode E₂.2.1).2.1 (legOfCode E₂.2.1).2.2 = true) := by
    intro a ha hl
    obtain ⟨z, rfl, hlz⟩ := H.new_linked hl hn
    rcases ha with ⟨f, y', he, -, e, hem, hye, hst⟩ | ⟨_, _, he, -⟩
    · cases he
      rcases hmk _ e hem hye hlz with rfl | rfl
      · left; exact ⟨by rw [hye], hst⟩
      · right; exact ⟨by rw [hye], hst⟩
    · cases he
  have hmkStart : ∀ E ∈ markers (tbBox Cat K r r'),
      Record.runStarts Cat K r' (legOfCode E.2.1).1 (legOfCode E.2.1).2.1 (legOfCode E.2.1).2.2 = true →
      ((∃ f y', WPos.content r.faces.length (E.1, 0) = .content f y' ∧ f < r'.faces.length ∧
        Record.WStart Cat K r' f y') ∨
        (∃ κ k, WPos.content r.faces.length (E.1, 0) = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) :=
    fun E hE hs => Or.inl ⟨r.faces.length, (E.1, 0), rfl, hfl, E, hE, rfl, hs⟩
  rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨.content r.faces.length (E₁.1, 0), ⟨hmkStart E₁ hE₁ h1, linkedAt_wLinked (Cat := Cat) (K := K) hfl hyb'⟩,
      fun a ⟨ha, hl⟩ => ?_⟩
    rcases hstart a ha hl with ⟨rfl, -⟩ | ⟨rfl, h⟩
    · rfl
    · rw [h2] at h; cases h
  · refine ⟨.content r.faces.length (E₂.1, 0), ⟨hmkStart E₂ hE₂ h2, linkedAt_wLinked (Cat := Cat) (K := K) hfl hyπ'⟩,
      fun a ⟨ha, hl⟩ => ?_⟩
    rcases hstart a ha hl with ⟨rfl, h⟩ | ⟨rfl, -⟩
    · rw [h1] at h; cases h
    · rfl

end Record.TreeBox

end SymPlGH.Paper.Section14Record
