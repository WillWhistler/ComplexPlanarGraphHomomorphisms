module

public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormRen

/-!
# The runs of a stored form in another record with other shared leaves (Lemma 14.39, the stored forms)

The runs of a map against its node on two expressions (`FormRunsX`) pass to a record with the same program, markers,
starts and auxiliary flags, when no leaf that is shared in one of the two records only occurs in the node (`formRunsX_congr_shared`): a leaf shared in the first record does not occur in the map, and one
shared in the second record only does not occur in the map either, since its occurrences there stand at occurrences in
the node; so the runs of an old stored form pass to an extended record with other
shared leaves (`formRunsX_lift_shared`). A content without source items has its own runs (`formRunsX_refl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem occLetter_of_occAt {W : WordProgram} {c : CExpr P.R.signature} {Q : ℕ} {B : OccBlock}
    (hp : 0 < (W.word Q).length) (h : OccAt W c Q B) : OccLetter W c Q 0 (blockLetter W Q B 0) :=
  (occLetter_iff W c Q 0 _).mpr ⟨hp, B, h, rfl⟩

/-- **The runs of a stored form pass to a record with other shared leaves** (see the head of the file). -/
theorem formRunsX_congr_shared {r r' : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) (hp : r'.program = r.program)
    (hno : ∀ q, Record.SharedLeaf K r q → ¬ Record.SharedLeaf K r' q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) p x)
    (hno' : ∀ q, Record.SharedLeaf K r' q → ¬ Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) p x)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r' q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hml : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec → Record.markerLeaf Cat r' e = Record.markerLeaf Cat r e)
    (hrs : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec →
      Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (hma : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec → Record.markerAux Cat K r' e = Record.markerAux Cat K r e) :
    FormRunsX Cat K r' Em Ec back fwd bBack bFwd NewM NewC := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21⟩ := X
  simp only [← hp] at x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x15 x16 x17 x18 x19 x20 x21 hno hno' hpos
  refine ⟨x1, x2, x3, x4, x5, x6, fun x hx hn => ?st, x8, x9, x10, x11, x12, x13, fun e he hn => ?mk, x15,
    fun q p x hq hs h => ?oc, fun q p x hs h => ?sn,
    fun q hq hs B hB => ?bl, fun q hq hs B B' hB hB' hst => ?sp, fun q hq hs B hB => ?bf,
    fun q hq hs B ks hB hks => ?tb⟩
  case st =>
    obtain ⟨a, ⟨ha, hla⟩, hu⟩ := x7 x hx hn
    have conv : ∀ a', ((∃ e ∈ markers Em, a' = (e.1, 0) ∧
        Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
        SrcStart (Cat.plusProgram r'.program) Em
          (fun c => Record.runStarts Cat K r' (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a') ↔
        ((∃ e ∈ markers Em, a' = (e.1, 0) ∧
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
        SrcStart (Cat.plusProgram r'.program) Em
          (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a') := by
      intro a'
      constructor
      · rintro (⟨e, he, h1, h2⟩ | h)
        · exact .inl ⟨e, he, h1, by rw [← hrs e (.inl he)]; exact h2⟩
        · exact .inr ⟨h.1, fun e he hs hl => h.2 e he (by beta_reduce at hs ⊢; rw [hrs e (.inl he)]; exact hs) hl⟩
      · rintro (⟨e, he, h1, h2⟩ | h)
        · exact .inl ⟨e, he, h1, by rw [hrs e (.inl he)]; exact h2⟩
        · exact .inr ⟨h.1, fun e he hs hl => h.2 e he (by beta_reduce at hs ⊢; rw [← hrs e (.inl he)]; exact hs) hl⟩
    exact ⟨a, ⟨(conv a).mpr ha, hla⟩, fun a' ⟨ha', hla'⟩ => hu a' ⟨(conv a').mp ha', hla'⟩⟩
  case mk =>
    obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := x14 e he hn
    refine ⟨e₀, he₀, h1, h2, ?_, ?_, ?_⟩
    · rw [hml e₀ (.inr he₀), hml e (.inl he)]; exact h3
    · rw [hrs e₀ (.inr he₀), hrs e (.inl he)]; exact h4
    · rw [hma e₀ (.inr he₀), hma e (.inl he)]; exact h5
  case sn =>
    by_cases hr : Record.SharedLeaf K r q
    · exact x17 q p x hr h
    · have hl : IsProgLeaf r'.program q := by
        obtain ⟨⟨c, o, hco, -⟩, -⟩ := hs
        refine ⟨?_, c, o, hco⟩
        by_contra hn
        rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco
      obtain ⟨-, y, hy, -⟩ := x16 q p x hl hr h
      exact hno' q hs hr p y hy
  case oc =>
    by_cases hr : Record.SharedLeaf K r q
    · exact absurd h (x17 q p x hr)
    · exact x16 q p x hq hr h
  case bl =>
    by_cases hr : Record.SharedLeaf K r q
    · exact absurd (occLetter_of_occAt (hpos q hq hs) hB) (x17 q 0 _ hr)
    · exact x18 q hq hr B hB
  case sp =>
    by_cases hr : Record.SharedLeaf K r q
    · exact absurd (occLetter_of_occAt (hpos q hq hs) hB) (hno q hr hs 0 _)
    · exact x19 q hq hr B B' hB hB' hst
  case bf =>
    by_cases hr : Record.SharedLeaf K r q
    · exact absurd (occLetter_of_occAt (hpos q hq hs) hB) (x17 q 0 _ hr)
    · exact x20 q hq hr B hB
  case tb =>
    by_cases hr : Record.SharedLeaf K r q
    · exact absurd (occLetter_of_occAt (hpos q hq hs) hB) (hno q hr hs 0 _)
    · exact x21 q hq hr B ks hB hks

/-- **A content without source items has its own runs**: the map is the node. -/
theorem formRunsX_refl {r : Record} {c : CExpr P.R.signature}
    (hsrc : runSrc (Cat.plusProgram r.program) c 0 = [])
    (hsh : ∀ q, Record.SharedLeaf K r q → ∀ p x, ¬ OccLetter (Cat.plusProgram r.program) c (Cat.flatAddr r.program q) p x) :
    FormRunsX Cat K r c c id id (fun _ B => B) (fun _ B => B) (fun _ => False) (fun _ => False) := by
  refine ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun x ⟨b, hb⟩ => (by rw [hsrc] at hb; cases hb),
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h.elim, fun _ _ h => h.elim, fun x hx _ => ⟨hx, id⟩,
    fun a b φ h _ => Relation.EqvGen.rel _ _ ⟨φ, h⟩, fun a b φ h _ => Relation.EqvGen.rel _ _ ⟨φ, h⟩,
    fun x _ _ => Relation.EqvGen.refl _, (by simp), fun _ _ => rfl,
    fun e he _ => ⟨e, he, rfl, rfl, rfl, rfl, rfl⟩, fun e he _ => ⟨e, he, id, rfl, rfl⟩,
    fun q p x _ _ h => ⟨id, x, h, Relation.EqvGen.refl _⟩, fun q p x hq h => hsh q hq p x h,
    fun _ _ _ B h => h, ?_, fun _ _ _ B _ => Relation.EqvGen.refl _,
    fun _ _ _ B ks hB hks => ⟨B, hB, hks, Relation.EqvGen.refl _⟩⟩
  intro q _ _ B B' hB hB' hst
  exact Relation.EqvGen.rel _ _ ⟨hB, hB', hst⟩

/-- **A content without source items has its own runs**, on the expansions of a record. -/
theorem formAtX_refl {R : Record} (hE : Record.ExpOK Cat K R) {c : ℕ} {t : List Item}
    (hl : R.exprLegs K c = some ([], t)) (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c)) :
    Record.FormAtX Cat K R c c :=
  ⟨⟨[], t, hl, hl⟩, _, _, _, _, _, _,
    formRunsX_refl (Record.runSrc_nodeTagged_nil hE.listed hE.old hE.typed hE.cov hl).1 hsh⟩

/-- **The runs of an old stored form on its expansions in an extended record with other shared leaves**: the program
and the expressions of `R` extend those of `r`, and no leaf shared in only one of `R` and `r` on the program of `R`
occurs in the node. -/
theorem formRunsX_lift_shared (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {r R : Record} (hI : Record.GrowInv K r) (hcov : r.Covered Cat K) (hext : r.Extends R)
    (hB' : Backward R.program) (hE' : ∀ e ∈ r.exprs, e.NodesBelow R.program.length)
    {a b : ℕ} (ha : a < r.exprs.length) (hb : b < r.exprs.length)
    (hno : ∀ q, Record.SharedLeaf K { r with program := R.program } q → ¬ Record.SharedLeaf K R q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R b) (Cat.flatAddr R.program q) p x)
    (hno' : ∀ q, Record.SharedLeaf K R q → ¬ Record.SharedLeaf K { r with program := R.program } q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R b) (Cat.flatAddr R.program q) p x)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b) back fwd bBack bFwd NewM NewC) :
    FormRunsX Cat K R (Record.nodeTagged Cat K R a) (Record.nodeTagged Cat K R b) back fwd bBack bFwd NewM NewC := by
  obtain ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ := hext
  set r₁ : Record := { r with program := R.program }
  have hG : Record.ProgGrow r r₁ := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E₁ : Record.ExtOK Cat K r r₁ := ⟨hCat, hNew, hK, hI, hcov, hG⟩
  have X₁ := E₁.formRunsX X
  have ha' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov
    ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ ha
  have hb' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov
    ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ hb
  have eR : extRen Cat r r₁ = extRen Cat r R := rfl
  rw [eR, ← ha', ← hb'] at X₁
  have hcode : ∀ e, e ∈ markers (Record.nodeTagged Cat K R a) ∨ e ∈ markers (Record.nodeTagged Cat K R b) →
      (legOfCode e.2.1).1 < r₁.exprs.length := by
    rintro e (he | he)
    · rw [ha', markers_progRename E₁.ren] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact markers_code_lt htr hcov a e' he'
    · rw [hb', markers_progRename E₁.ren] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact markers_code_lt htr hcov b e' he'
  have hp' : R.program = r₁.program ++ [] := by rw [List.append_nil]
  exact formRunsX_congr_shared (r := r₁) X₁ rfl hno hno' hpos
    (fun e h => markerLeaf_extends (r := r₁) (s := R) hB' hE' hp' hes (hcode e h))
    (fun e h => runStarts_extends (r := r₁) (s := R) hK hB' hE' hp' hes (hcode e h) _ _)
    (fun e h => markerAux_extends (r := r₁) (s := R) hK hB' hE' hp' hes (hcode e h))

end SymPlGH.Paper.Section14Record
