module

public import SymPlGH.Paper.Section14RecordPlusRunsFormRen
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesReach

/-!
# The runs of the old stored forms in an extended record, with their codes

The runs of a stored form on two expressions pass to a record with the same program when the shared leaves agree on
the nodes below `n` and no node from `n` on occurs in the two expressions (`formRunsX_congr_lt`). So the runs of an
old stored form pass to an extended record `R` whose shared leaves among the old nodes are those before
(`formRunsX_lift_lt`). The codes of the markers of the map of a form are kept by the extension (`codes_lift`), and at a
record whose maps and contents lie below disjoint lists of nodes (`Record.BelowSep`) the markers of the map of a form
carry no code of a marker of another content (`codesOther_of_belowSep`). Together (`Record.formRuns_lift_sep`): the
runs of an old stored form pass to `R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs on two expressions pass to a record with the same program**, when the shared leaves agree below `n`,
no node from `n` on occurs in the two expressions, and the leaf letters, the starts and the auxiliary flags stay at
their markers. -/
theorem formRunsX_congr_lt {r r' : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) (hp : r'.program = r.program) (n : ℕ)
    (hsh : ∀ q < n, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (hnoM : ∀ q, n ≤ q → q < r.program.length → ∀ B,
      ¬ OccAt (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) B)
    (hnoC : ∀ q, n ≤ q → q < r.program.length → ∀ B,
      ¬ OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B)
    (hml : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec → Record.markerLeaf Cat r' e = Record.markerLeaf Cat r e)
    (hrs : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec →
      Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (hma : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec → Record.markerAux Cat K r' e = Record.markerAux Cat K r e) :
    FormRunsX Cat K r' Em Ec back fwd bBack bFwd NewM NewC := by
  have hnoML : ∀ q, n ≤ q → q < r.program.length → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) p x := by
    intro q h1 h2 p x hx
    obtain ⟨-, B, hB, -⟩ := (occLetter_iff _ _ _ p x).mp hx
    exact hnoM q h1 h2 B hB
  have hlen : ∀ q, Record.SharedLeaf K r' q → q < r.program.length := by
    rintro q ⟨⟨c, o, hco, -⟩, -⟩
    by_contra hn
    rw [hp, List.getD_eq_default _ _ (by omega)] at hco; cases hco
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21⟩ := X
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx hn => ?st, ?_, ?_, ?_, ?_, ?_, ?_, fun e he hn => ?mk, ?_,
    fun q p x hq hs hx => ?occ, fun q p x hs hx => ?sno, fun q hq hs B hB => ?blk, fun q hq hs B B' h1 h2 h3 => ?stp,
    fun q hq hs B hB => ?bfw, fun q hq hs B ks hB hk => ?tgb⟩
  case st =>
    simp only [hp] at hx ⊢
    obtain ⟨a, ⟨ha, hla⟩, hu⟩ := x7 x hx hn
    have conv : ∀ a', ((∃ e ∈ markers Em, a' = (e.1, 0) ∧
        Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
        SrcStart (Cat.plusProgram r.program) Em
          (fun c => Record.runStarts Cat K r' (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a') ↔
        ((∃ e ∈ markers Em, a' = (e.1, 0) ∧
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
        SrcStart (Cat.plusProgram r.program) Em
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
  case occ =>
    simp only [hp] at hq hx ⊢
    by_cases hqn : q < n
    · exact x16 q p x hq (fun h => hs ((hsh q hqn).mpr h)) hx
    · exact absurd hx (hnoML q (by omega) hq.1 p x)
  case sno =>
    simp only [hp] at hx ⊢
    by_cases hqn : q < n
    · exact x17 q p x ((hsh q hqn).mp hs) hx
    · exact hnoML q (by omega) (hlen q hs) p x hx
  case blk =>
    simp only [hp] at hq hB ⊢
    by_cases hqn : q < n
    · exact x18 q hq (fun h => hs ((hsh q hqn).mpr h)) B hB
    · exact absurd hB (hnoM q (by omega) hq B)
  case stp =>
    simp only [hp] at hq h1 h2 h3 ⊢
    by_cases hqn : q < n
    · exact x19 q hq (fun h => hs ((hsh q hqn).mpr h)) B B' h1 h2 h3
    · exact absurd h1 (hnoC q (by omega) hq B)
  case bfw =>
    simp only [hp] at hq hB ⊢
    by_cases hqn : q < n
    · exact x20 q hq (fun h => hs ((hsh q hqn).mpr h)) B hB
    · exact absurd hB (hnoM q (by omega) hq B)
  case tgb =>
    simp only [hp] at hq hB hk ⊢
    by_cases hqn : q < n
    · exact x21 q hq (fun h => hs ((hsh q hqn).mpr h)) B ks hB hk
    · exact absurd hB (hnoC q (by omega) hq B)
  all_goals first
    | (simp only [hp]; assumption)
    | assumption

/-- **The runs of an old stored form on its expansions in an extended record**, the shared leaves among the old
nodes of the program agreeing. -/
theorem formRunsX_lift_lt (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {r R : Record} (hI : Record.GrowInv K r) (hcov : r.Covered Cat K) (hext : r.Extends R)
    (hB' : Backward R.program) (hE' : ∀ e ∈ r.exprs, e.NodesBelow R.program.length)
    (hsh : ∀ q < r.program.length, Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q)
    {a b : ℕ} (ha : a < r.exprs.length) (hb : b < r.exprs.length)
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
  have hcode : ∀ e, e ∈ markers (renameP (extRen Cat r R) (Record.nodeTagged Cat K r a)) ∨
      e ∈ markers (renameP (extRen Cat r R) (Record.nodeTagged Cat K r b)) → (legOfCode e.2.1).1 < r₁.exprs.length := by
    rintro e (he | he)
    · rw [← eR, markers_progRename E₁.ren] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact markers_code_lt htr hcov a e' he'
    · rw [← eR, markers_progRename E₁.ren] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact markers_code_lt htr hcov b e' he'
  rw [eR] at X₁
  have hp' : R.program = r₁.program ++ [] := by rw [List.append_nil]
  have hE₁ : ∀ e ∈ r₁.exprs, e.NodesBelow r₁.program.length := hE'
  have X₂ := formRunsX_congr_lt (r := r₁) (r' := R) X₁ rfl r.program.length
    (fun q hq => (E₁.shared hq).trans (hsh q hq).symm |>.symm)
    (fun q h1 h2 B => by rw [← eR]; exact (E₁.newAbsent h1 h2 _).2 B)
    (fun q h1 h2 B => by rw [← eR]; exact (E₁.newAbsent h1 h2 _).2 B)
    (fun e h => markerLeaf_extends (r := r₁) (s := R) hB' hE₁ hp' hes (hcode e h))
    (fun e h => runStarts_extends (r := r₁) (s := R) hK hB' hE₁ hp' hes (hcode e h) _ _)
    (fun e h => markerAux_extends (r := r₁) (s := R) hK hB' hE₁ hp' hes (hcode e h))
  rw [ha', hb']; exact X₂

/-- **The codes of the markers of the map of an old form are kept** in an extended record. -/
theorem codes_lift (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r R : Record} (hI : Record.GrowInv K r)
    (hcov : r.Covered Cat K) (hext : r.Extends R) {a : ℕ} (ha : a < r.exprs.length)
    (h : ∀ e ∈ markers (Record.nodeTagged Cat K r a), ∀ e' ∈ markers (Record.nodeTagged Cat K r a), e.2.1 = e'.2.1 →
      e = e') :
    ∀ e ∈ markers (Record.nodeTagged Cat K R a), ∀ e' ∈ markers (Record.nodeTagged Cat K R a), e.2.1 = e'.2.1 →
      e = e' := by
  obtain ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ := hext
  set r₁ : Record := { r with program := R.program }
  have hG : Record.ProgGrow r r₁ := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hren := Record.ProgGrow.ren (Cat := Cat) hCat hI hG
  have eR : extRen Cat r r₁ = extRen Cat r R := rfl
  have ha' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov
    ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ ha
  rw [ha', ← eR, markers_progRename hren]
  intro e he e' he' hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  obtain ⟨d', hd', rfl⟩ := List.mem_map.mp he'
  rw [h d hd d' hd' hc]

/-- **The markers of the map of a form carry no code of a marker of another content**, at a record whose maps and
contents lie below disjoint lists of nodes. -/
theorem codesOther_of_belowSep (htr : Cat.TransColour) {R : Record} (hcov : R.Covered Cat K) (hsep : R.BelowSep)
    {fm : BVForm} (hfm : fm ∈ R.forms) :
    ∀ e ∈ markers (Record.nodeTagged Cat K R fm.map), ∀ f < R.faces.length, Record.faceContent R f ≠ fm.node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)), e.2.1 ≠ e'.2.1 := by
  intro e he f hf hne e' he' heq
  have h₁ := markers_code_reach_len htr hcov fm.map e he
  have h₂ := markers_code_reach_len htr hcov (Record.faceContent R f) e' he'
  rw [heq] at h₁
  have hc : Record.faceContent R f = (R.faces[f]'hf).2.2 := by
    unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hf]
  rw [hc] at h₂ hne
  exact hsep.2.2 _ (List.getElem_mem hf) fm hfm (Ne.symm hne) _ h₂ h₁

/-- **The runs of an old stored form in an extended record** whose shared leaves among the old nodes are those
before and whose maps and contents lie below disjoint lists of nodes. -/
theorem Record.formRuns_lift_sep (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {r R : Record} (hI : Record.GrowInv K r) (hcov : r.Covered Cat K) (hext : r.Extends R)
    (hB' : Backward R.program) (hE' : ∀ e ∈ r.exprs, e.NodesBelow R.program.length)
    (hsh : ∀ q < r.program.length, Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q)
    (hcovR : R.Covered Cat K) (hsep : R.BelowSep) {fm : BVForm} (hfm : fm ∈ R.forms)
    (ha : fm.map < r.exprs.length) (hb : fm.node < r.exprs.length) (H : Record.FormRuns Cat K r fm) :
    Record.FormRuns Cat K R fm := by
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := H
  have X := formRunsX_lift_lt htr hCat hNew hK hI hcov hext hB' hE' hsh ha hb (formRunsX_of_formRunsE H)
  exact ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
    (codes_lift hCat hK hI hcov hext ha H.codes) (codesOther_of_belowSep htr hcovR hsep hfm)⟩

end SymPlGH.Paper.Section14Record
