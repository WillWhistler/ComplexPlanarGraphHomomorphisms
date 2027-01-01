module

public import SymPlGH.Paper.Section14RecordPlusRunsFormGather
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusRunsSimForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeMarkLetters

/-!
# The runs of a completed map against its box (proof of Lemma 14.23, `Boxes`)

A completed map `D` and its box `B` both have the runs of a gathering map (`GatherShape`): the map has input runs, one
at each source letter, and output runs, one at each target letter, and the box only output runs, as many. When neither
has an occurrence of a node of the program, the runs of the map follow those of the box (`formRunsX_gatherShapes`):
the input runs of the map are its displacement letters, and every other letter goes to the box by its output run,
a marker of the map to the marker of the box on the same output run, a target letter to the target letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}


theorem lk_symm {W : WordProgram} {c : CExpr P.R.signature} {x y : ℕ × ℕ} (h : LinkedAt W c 0 x y) :
    LinkedAt W c 0 y x := Relation.EqvGen.symm _ _ h

theorem lk_trans {W : WordProgram} {c : CExpr P.R.signature} {x y z : ℕ × ℕ} (h₁ : LinkedAt W c 0 x y)
    (h₂ : LinkedAt W c 0 y z) : LinkedAt W c 0 x z := Relation.EqvGen.trans _ _ _ h₁ h₂

theorem lk_refl {W : WordProgram} {c : CExpr P.R.signature} (x : ℕ × ℕ) : LinkedAt W c 0 x x :=
  Relation.EqvGen.refl _

section Boxes

variable {r : Record} {D B : CExpr P.R.signature} {nI nO : ℕ} {oD cD oB cB : ℕ → ℕ}
  (hD : GatherShape (Cat.plusProgram r.program) D nI nO oD cD)
  (hB : GatherShape (Cat.plusProgram r.program) B 0 nO oB cB)
include hD hB

/-- The output run of a letter of a gathering expression. -/
def outCls (W : WordProgram) (E : CExpr P.R.signature) (nO : ℕ) (x : ℕ × ℕ) : ℕ :=
  if h : ∃ j, j < nO ∧ LinkedAt W E 0 x (tgtLetter W E j) then Classical.choose h else 0

omit hD hB in
theorem outCls_spec {W : WordProgram} {E : CExpr P.R.signature} {nO : ℕ} {x : ℕ × ℕ}
    (h : ∃ j, j < nO ∧ LinkedAt W E 0 x (tgtLetter W E j)) :
    outCls W E nO x < nO ∧ LinkedAt W E 0 x (tgtLetter W E (outCls W E nO x)) := by
  unfold outCls; rw [dif_pos h]; exact Classical.choose_spec h

omit hD hB in
theorem outCls_eq {W : WordProgram} {E : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape W E nI nO oO cO) {x : ℕ × ℕ} {j : ℕ} (hj : j < nO)
    (h : LinkedAt W E 0 x (tgtLetter W E j)) : outCls W E nO x = j := by
  obtain ⟨h1, h2⟩ := outCls_spec ⟨j, hj, h⟩
  exact hG.sepO _ h1 _ hj (lk_trans (lk_symm h2) h)

omit hD hB in
theorem oO_inj {W : WordProgram} {E : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape W E nI nO oO cO) {j j' : ℕ} (hj : j < nO) (hj' : j' < nO) (h : oO j = oO j') : j = j' := by
  have a := hG.linkO j hj
  have b := hG.linkO j' hj'
  rw [← h] at b
  exact hG.sepO _ hj _ hj' (lk_trans a (lk_symm b))

/-- The image in the box of a letter of the map. -/
def boxBack (W : WordProgram) (D B : CExpr P.R.signature) (nO : ℕ) (oD oB : ℕ → ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if h : ∃ j, j < nO ∧ x = (oD j, 0) then (oB (Classical.choose h), 0) else tgtLetter W B (outCls W D nO x)

omit hD hB in
theorem boxBack_marker {W : WordProgram} {nI : ℕ} {cD : ℕ → ℕ} (hG : GatherShape W D nI nO oD cD) {j : ℕ}
    (hj : j < nO) : boxBack W D B nO oD oB (oD j, 0) = (oB j, 0) := by
  have h : ∃ j', j' < nO ∧ (oD j, 0) = (oD j', 0) := ⟨j, hj, rfl⟩
  unfold boxBack; rw [dif_pos h]
  have h1 := (Classical.choose_spec h).1
  have h2 := congrArg Prod.fst (Classical.choose_spec h).2
  congr 2
  exact oO_inj hG h1 hj h2.symm

omit hD hB in
theorem boxBack_tgt {W : WordProgram} {nI : ℕ} {cD : ℕ → ℕ} (hG : GatherShape W D nI nO oD cD)
    (hdD : ∀ j < nO, ∀ j' < nO, tgtLetter W D j ≠ (oD j', 0)) {j : ℕ} (hj : j < nO) :
    boxBack W D B nO oD oB (tgtLetter W D j) = tgtLetter W B j := by
  have h : ¬ ∃ j', j' < nO ∧ tgtLetter W D j = (oD j', 0) := fun ⟨j', hj', e⟩ => hdD j hj j' hj' e
  unfold boxBack; rw [dif_neg h, outCls_eq hG hj (lk_refl _)]

omit hD hB in
/-- The image of a letter on the output run `j` stands on the output run `j` of the box. -/
theorem boxBack_cls {W : WordProgram} {nI nI' : ℕ} {cD cB : ℕ → ℕ} (hG : GatherShape W D nI nO oD cD)
    (hH : GatherShape W B nI' nO oB cB) {x : ℕ × ℕ} {j : ℕ} (hj : j < nO) (hx : LinkedAt W D 0 x (tgtLetter W D j)) :
    LinkedAt W B 0 (boxBack W D B nO oD oB x) (tgtLetter W B j) := by
  by_cases h : ∃ j', j' < nO ∧ x = (oD j', 0)
  · obtain ⟨j', hj', rfl⟩ := h
    have e := hG.sepO _ hj' _ hj (lk_trans (hG.linkO j' hj') hx)
    subst e
    rw [boxBack_marker hG hj']
    exact lk_symm (hH.linkO j' hj')
  · unfold boxBack; rw [dif_neg h, outCls_eq hG hj hx]; exact lk_refl _

/-- The image in the map of a letter of the box. -/
def boxFwd (W : WordProgram) (D B : CExpr P.R.signature) (nO : ℕ) (oD oB : ℕ → ℕ) (y : ℕ × ℕ) : ℕ × ℕ :=
  boxBack W B D nO oB oD y

/-- **The runs of a completed map against its box** (see the head of the file). -/
theorem formRunsX_gatherShapes
    (hdD : ∀ j < nO, ∀ j' < nO, tgtLetter (Cat.plusProgram r.program) D j ≠ (oD j', 0))
    (hdB : ∀ j < nO, ∀ j' < nO, tgtLetter (Cat.plusProgram r.program) B j ≠ (oB j', 0))
    (hlD : ∀ e ∈ markers D, 0 < (portWordAt (Cat.plusProgram r.program) e.2.2).length)
    (hlB : ∀ e ∈ markers B, 0 < (portWordAt (Cat.plusProgram r.program) e.2.2).length)
    (hml : ∀ j < nO, ∀ e e₀ : ℕ × ℕ × (ℕ × Bool), e.2.1 = cD j → e₀.2.1 = cB j →
      Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
      Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
      Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e)
    (hoD : ∀ q < r.program.length, 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ∀ β, ¬ OccAt (Cat.plusProgram r.program) D (Cat.flatAddr r.program q) β)
    (hoB : ∀ q < r.program.length, 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ∀ β, ¬ OccAt (Cat.plusProgram r.program) B (Cat.flatAddr r.program q) β)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length) :
    FormRunsX Cat K r D B (boxBack (Cat.plusProgram r.program) D B nO oD oB)
      (boxFwd (Cat.plusProgram r.program) D B nO oD oB) (fun _ β => β) (fun _ β => β)
      (fun x => ∃ j < nI, LinkedAt (Cat.plusProgram r.program) D 0 x (j, 0)) (fun _ => False) := by
  set W := Cat.plusProgram r.program with hW
  have srcD : ∀ {a : ℕ × ℕ} {b : Bool}, (a, b) ∈ runSrc W D 0 → ∃ k < nI, a = (k, 0) := by
    intro a b h
    obtain ⟨k, hk, ha, -⟩ := mem_src_index h
    rw [hD.srcLen] at hk
    exact ⟨k, hk, by rw [ha, hD.srcLetter_eq hk]⟩
  have tgtD : ∀ vb ∈ runTgt W D 0, ∃ k < nO, vb.1 = tgtLetter W D k := by
    intro vb h
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
    refine ⟨k, by rw [← hD.tgtLen]; exact hk, ?_⟩
    unfold tgtLetter; rw [List.getD_eq_getElem _ _ hk, he]
  have notNewT : ∀ {x : ℕ × ℕ} {j : ℕ}, j < nO → LinkedAt W D 0 x (tgtLetter W D j) →
      ¬ ∃ j' < nI, LinkedAt W D 0 x (j', 0) := by
    rintro x j hj hx ⟨j', hj', hx'⟩
    exact hD.sepIO j' hj' j hj (lk_trans (lk_symm hx') hx)
  -- every letter of the map lies on an input run or on an output run
  have clsD : ∀ x, LetterAt W D 0 x → ¬ (∃ j < nI, LinkedAt W D 0 x (j, 0)) →
      outCls W D nO x < nO ∧ LinkedAt W D 0 x (tgtLetter W D (outCls W D nO x)) := by
    intro x hx hn
    rcases hD.cover x hx with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · exact absurd ⟨j, hj, h⟩ hn
    · exact outCls_spec ⟨j, hj, h⟩
  have clsB : ∀ y, LetterAt W B 0 y →
      outCls W B nO y < nO ∧ LinkedAt W B 0 y (tgtLetter W B (outCls W B nO y)) := by
    intro y hy
    rcases hB.cover y hy with ⟨j, hj, -⟩ | ⟨j, hj, h⟩
    · omega
    · exact outCls_spec ⟨j, hj, h⟩
  -- the markers of the map on input runs
  have mkIn : ∀ {x : ℕ × ℕ} {j : ℕ}, j < nI → LinkedAt W D 0 x (j, 0) → ∀ {e : ℕ × ℕ × (ℕ × Bool)},
      e ∈ markers D → LinkedAt W D 0 x (e.1, 0) → e.1 = j := by
    intro x j hj hx e he hl
    rcases hD.marks e he with ⟨j', hj', h1⟩ | ⟨j', hj', h1, -⟩
    · rw [h1] at hl ⊢
      exact hD.sepI _ hj' _ hj (lk_trans (lk_symm hl) hx)
    · exfalso
      rw [h1] at hl
      exact hD.sepIO j hj j' hj' (lk_trans (lk_symm hx)
        (lk_trans hl (lk_symm (hD.linkO j' hj'))))
  have hq_lt : ∀ q, Record.SharedLeaf K r q → q < r.program.length := by
    rintro q ⟨⟨c, o, hco, -⟩, -⟩
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco
  refine ⟨?_, fun _ _ _ h => h, ?_, ?_, fun _ _ h => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- newClosedM
    rintro x y h ⟨j, hj, hx⟩
    exact ⟨j, hj, lk_trans (lk_symm h) hx⟩
  · -- newSrc
    rintro x ⟨b, hb⟩
    obtain ⟨k, hk, rfl⟩ := srcD hb
    exact ⟨k, hk, lk_refl _⟩
  · -- newTgtM
    intro vb hvb
    obtain ⟨k, hk, he⟩ := tgtD vb hvb
    rw [he]
    exact notNewT hk (lk_refl _)
  · -- newRuns
    rintro x - ⟨j, hj, hx⟩
    obtain ⟨e, he, he1⟩ := hD.mkI j hj
    refine ⟨.marker j, .src j, by simp, ⟨e, he, he1⟩, (by show j < (runSrc W D 0).length; rw [hD.srcLen]; exact hj),
      hx, by show LinkedAt W D 0 x (srcLetter W D j); rw [hD.srcLetter_eq hj]; exact hx, ?_⟩
    rintro c hc hl
    rcases c with o | k
    · obtain ⟨e', he', rfl⟩ := hc
      exact .inl (by rw [mkIn hj hx he' hl])
    · have hk : k < nI := by have : k < (runSrc W D 0).length := hc; rwa [hD.srcLen] at this
      change LinkedAt W D 0 x (srcLetter W D k) at hl
      rw [hD.srcLetter_eq hk] at hl
      exact .inr (by rw [hD.sepI _ hk _ hj (lk_trans (lk_symm hl) hx)])
  · -- newStart
    rintro x - ⟨j, hj, hx⟩
    refine existsUnique_srcStart_of
      (st := fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2)
      ⟨(j, 0), ⟨.inr ?_, hx⟩, ?_⟩
    · have := hD.src j hj
      exact List.mem_of_getElem? this
    · rintro a ⟨hc, hl⟩
      rcases hc with ⟨e, he, rfl, -⟩ | hsrc
      · rw [mkIn hj hx he hl]
      · obtain ⟨k, hk, rfl⟩ := srcD hsrc
        rw [hD.sepI _ hk _ hj (lk_trans (lk_symm hl) hx)]
  · -- letter
    intro x hx hn
    refine ⟨?_, id⟩
    by_cases h : ∃ j, j < nO ∧ x = (oD j, 0)
    · obtain ⟨j, hj, rfl⟩ := h
      show LetterAt W B 0 (boxBack W D B nO oD oB (oD j, 0))
      rw [boxBack_marker hD hj]
      obtain ⟨e, he, he1, -⟩ := hB.mkO j hj
      have := marker_letterAt he (hlB e he)
      rwa [he1] at this
    · show LetterAt W B 0 (boxBack W D B nO oD oB x)
      unfold boxBack; rw [dif_neg h]
      exact tgtLetter_letter (by rw [hB.tgtLen]; exact (clsD x hx hn).1)
  · -- join
    intro a b φ h _
    have ha := joinsAt_fst_letter (Cat.plusProgram r.program) B 0 ⟨φ, h⟩
    obtain ⟨h1, h2⟩ := clsB a ha
    have hb : LinkedAt W B 0 b (tgtLetter W B (outCls W B nO a)) :=
      lk_trans (lk_symm (Relation.EqvGen.rel _ _ ⟨φ, h⟩)) h2
    have c1 := boxBack_cls hB hD h1 h2
    have c2 := boxBack_cls hB hD h1 hb
    exact lk_trans c1 (lk_symm c2)
  · -- join'
    intro a b φ h hn
    have ha := joinsAt_fst_letter (Cat.plusProgram r.program) D 0 ⟨φ, h⟩
    obtain ⟨h1, h2⟩ := clsD a ha hn
    have hb : LinkedAt W D 0 b (tgtLetter W D (outCls W D nO a)) :=
      lk_trans (lk_symm (Relation.EqvGen.rel _ _ ⟨φ, h⟩)) h2
    have c1 := boxBack_cls hD hB h1 h2
    have c2 := boxBack_cls hD hB h1 hb
    exact lk_trans c1 (lk_symm c2)
  · -- bf
    intro x hx hn
    obtain ⟨h1, h2⟩ := clsD x hx hn
    set j := outCls W D nO x
    have c1 := boxBack_cls hD hB h1 h2
    have c2 := boxBack_cls hB hD h1 c1
    exact lk_trans h2 (lk_symm c2)
  · -- tgt
    refine List.ext_getElem (by simp only [List.length_map, ← hW, hD.tgtLen, hB.tgtLen]) fun k h1 h2 => ?_
    simp only [List.getElem_map]
    have hk : k < nO := by
      have h1' := h1
      simp only [List.length_map, ← hW, hD.tgtLen] at h1'
      exact h1'
    have e1 : ((runTgt W D 0)[k]'(by simpa using h1)).1 = tgtLetter W D k := by
      unfold tgtLetter; rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    have e2 : ((runTgt W B 0)[k]'(by simpa using h2)).1 = tgtLetter W B k := by
      unfold tgtLetter; rw [List.getD_eq_getElem _ _ (by simpa using h2)]
    rw [e1, e2, boxBack_tgt hD hdD hk]
  · -- tgtFwd
    intro vb hvb
    obtain ⟨k, hk, he⟩ := tgtD vb hvb
    rw [he]
    show boxBack W B D nO oB oD (boxBack W D B nO oD oB (tgtLetter W D k)) = _
    rw [boxBack_tgt hD hdD hk, boxBack_tgt hB hdB hk]
  · -- marker
    intro e he hn
    rcases hD.marks e he with ⟨j, hj, h1⟩ | ⟨j, hj, h1, h2⟩
    · exact absurd ⟨j, hj, by rw [h1]; exact lk_refl _⟩ hn
    · obtain ⟨e₀, he₀, h01, h02⟩ := hB.mkO j hj
      obtain ⟨m1, m2, m3⟩ := hml j hj e e₀ h2 h02
      refine ⟨e₀, he₀, ?_, ?_, m1, m2, m3⟩
      · rw [h1, boxBack_marker hD hj, h01]
      · show boxBack W B D nO oB oD (e₀.1, 0) = _
        rw [h01, boxBack_marker hB hj, h1]
  · -- marker'
    intro e₀ he₀ _
    rcases hB.marks e₀ he₀ with ⟨j, hj, -⟩ | ⟨j, hj, h01, -⟩
    · omega
    · obtain ⟨e, he, h1, -⟩ := hD.mkO j hj
      refine ⟨e, he, ?_, ?_, ?_⟩
      · rw [h1]; exact notNewT hj (lk_symm (hD.linkO j hj))
      · rw [h1, boxBack_marker hD hj, h01]
      · show boxBack W B D nO oB oD (e₀.1, 0) = _
        rw [h01, boxBack_marker hB hj, h1]
  · -- occ
    intro q p x hq _ h
    obtain ⟨hp, β, hβ, -⟩ := (occLetter_iff W D _ p x).mp h
    exact absurd hβ (hoD q hq.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) β)
  · -- sharedNoOcc
    intro q p x hq h
    obtain ⟨hp, β, hβ, -⟩ := (occLetter_iff W D _ p x).mp h
    exact hoD q (hq_lt q hq) (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) β hβ
  · -- block
    intro q hq hs β h
    exact absurd h (hoD q hq (hpos q hq hs) β)
  · -- step
    intro q hq hs β β' h
    exact absurd h (hoB q hq (hpos q hq hs) β)
  · -- backFwd
    intro q hq hs β h
    exact absurd h (hoD q hq (hpos q hq hs) β)
  · -- tgtBlock
    intro q hq hs β ks h
    exact absurd h (hoB q hq (hpos q hq hs) β)

end Boxes

end SymPlGH.Paper.Section14Record
