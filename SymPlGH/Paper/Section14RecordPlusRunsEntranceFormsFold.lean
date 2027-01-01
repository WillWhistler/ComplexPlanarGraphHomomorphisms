module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormsBox
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFold

/-!
# The runs of the stored forms of the entrance (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

At a record `R` extending the record of `D₀` with forms after each step, whose nodes have their expansions and which
carries the runs through its rotations, the runs of the map of every form written by the steps of the faces against
its node hold (`Record.FormOK`): a sector (`sectorStep_formOK`), a pair of sectors (`pairStep_formOK`), the further
pairs (`pairsRest_formOK`), the content of a face (`faceStep_formOK`) and the fixed scalars (`scalarsStep_formOK`), when
the gathered bank wires carry no colour letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem Record.FormOK.mono {R s s' : Record} {lo : ℕ} {f : BVForm} (h : Record.FormOK Cat K R lo (s, f))
    (hl : s.exprs.length ≤ s'.exprs.length) : Record.FormOK Cat K R lo (s', f) :=
  ⟨lt_of_lt_of_le h.1 hl, lt_of_lt_of_le h.2.1 hl, fun hsh => by
    obtain ⟨a, b, c⟩ := h.2.2 hsh
    exact ⟨a, b, c.mono hl⟩⟩

section Instance

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

variable {R : Record} (hE : Record.ExpOK Cat K R) (RA : Record.RotRunsAt Cat K R)
  (hinj : Cat.LettersApart) (htr : Cat.TransColour)
  (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
    0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
  (hcol : ∀ X₁ Y₁ X₂ Y₂ : Option ℕ, ∀ a ∈ Cat.flatW (legWord R.program
    (bankNodes banks (bankBase C x wt) X₁ Y₁ ++ bankNodes banks (bankBase C x wt) X₂ Y₂)), Cat.isColour a = false)
include hE RA hinj htr hpos hcol

/-- **A juxtaposition of a form and the form of a step.** -/
theorem juxt_formOK' {f₁ : BVForm} {rf : Record × BVForm} {s₁ : Record} {lo₁ lo₂ : ℕ}
    (h₁ : Record.FormOK Cat K R lo₁ (s₁, f₁)) (h₂ : Record.FormOK Cat K R lo₂ rf)
    (hl₁ : lo₁ ≤ s₁.exprs.length) (hs : s₁.exprs.length ≤ lo₂) (hl₂ : lo₂ ≤ rf.1.exprs.length)
    (hx : ExtE (juxtStep banks (bankBase C x wt) ops f₁ rf).1 R) :
    Record.FormOK Cat K R lo₁ (juxtStep banks (bankBase C x wt) ops f₁ rf) :=
  formOK_juxtStep ops hE hinj htr hpos banks _ h₁ h₂ hl₁ hs hl₂ hx (hcol _ _ _ _)

omit RA hinj htr hcol in
theorem box_formOK' (Rw Lw : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (hx : ExtE (boxStep banks (bankBase C x wt) Rw Lw tag t g r).1 R) :
    Record.FormOK Cat K R r.exprs.length (boxStep banks (bankBase C x wt) Rw Lw tag t g r) :=
  formOK_boxStep hE hpos banks _ Rw Lw tag t g r hx

/-- **The sector of a corner has the runs of its form.** -/
theorem sectorStep_formOK (s : Bool) (key m o k : ℕ) (r : Record)
    (hx : ExtE (sectorStep C x wt ops B banks s key m o k r).1 R) :
    Record.FormOK Cat K R r.exprs.length (sectorStep C x wt ops B banks s key m o k r) := by
  unfold sectorStep at hx ⊢
  split_ifs with h1 h0 h2
  · rw [if_pos h1] at hx
    exact box_formOK' C x wt banks hE hpos _ _ _ _ _ r hx
  · rw [if_neg h1, if_pos h0] at hx
    exact formOK_cupStep hE _ r hx
  · rw [if_neg h1, if_neg h0, if_pos h2] at hx
    exact formOK_rotStep ops hE RA _ 1 (box_formOK' C x wt banks hE hpos _ _ _ _ _ r (ExtE.of_extends ⟨_, rfl⟩ hx)) hx
  · rw [if_neg h1, if_neg h0, if_neg h2] at hx
    set a := rotStep ops (o + 2 * m) 1
      (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r) with ha
    set b := boxStep banks (bankBase C x wt) (B.wR key) (B.wL key) (B.wTag key) (C.wbox key) [o + 2 * m, o] a.1 with hb
    have hxJ : ExtE (juxtStep banks (bankBase C x wt) ops a.2 b).1 R := ExtE.of_extends ⟨_, rfl⟩ hx
    have hxb : ExtE b.1 R := ExtE.of_extends ⟨_ :: _, rfl⟩ hxJ
    have hxa : ExtE a.1 R := ExtE.of_extends ⟨_, rfl⟩ hxb
    have FA := formOK_rotStep ops hE RA _ 1 (box_formOK' C x wt banks hE hpos _ _ _ _ _ r (ExtE.of_extends ⟨_, rfl⟩ hxa))
      hxa
    have FB := box_formOK' C x wt banks hE hpos _ _ _ _ _ a.1 hxb
    have hra : r.exprs.length ≤ a.1.exprs.length := by
      rw [ha]
      simp only [rotStep, boxStep, Record.pushExprs_length]
      omega
    have hab : a.1.exprs.length ≤ b.1.exprs.length := by
      rw [hb]
      simp only [boxStep, Record.pushExprs_length]
      omega
    have FJ := juxt_formOK' C x wt ops banks hE RA hinj htr hpos hcol FA FB hra le_rfl hab hxJ
    exact formOK_closeStep hE 2 (o + m) FJ hx

theorem dartStep_formOK (d : Fin (board D x).dartCount) (r : Record)
    (hx : ExtE (dartStep C x wt ops B banks d r).1 R) :
    Record.FormOK Cat K R r.exprs.length (dartStep C x wt ops B banks d r) := by
  unfold dartStep at hx ⊢
  exact sectorStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol _ _ _ _ _ r hx

/-- **A pair of sectors has the runs of its form.** -/
theorem pairStep_formOK (dR dL : Fin (board D x).dartCount) (r : Record)
    (hx : ExtE (pairStep C x wt ops B banks dR dL r).1 R) :
    Record.FormOK Cat K R r.exprs.length (pairStep C x wt ops B banks dR dL r) := by
  unfold pairStep at hx ⊢
  set e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r) with he
  set sR := dartStep C x wt ops B banks dR e.1 with hsR
  set c₁ := closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 sR) with hc₁
  set r₁ := rotStep ops (dartKeepDual x dL) 1 c₁ with hr₁
  set sL := dartStep C x wt ops B banks dL r₁.1 with hsL
  have hxJ₂ : ExtE (juxtStep banks (bankBase C x wt) ops r₁.2 sL).1 R := ExtE.of_extends ⟨_, rfl⟩ hx
  have hxsL : ExtE sL.1 R := ExtE.of_extends ⟨_ :: _, rfl⟩ hxJ₂
  have hxr₁ : ExtE r₁.1 R := ExtE.of_extends (dartStep_val C x wt K ops B banks dL r₁.1).1.1 hxsL
  have hxc₁ : ExtE c₁.1 R := ExtE.of_extends ⟨_, rfl⟩ hxr₁
  have hxJ₁ : ExtE (juxtStep banks (bankBase C x wt) ops e.2 sR).1 R := ExtE.of_extends ⟨_, rfl⟩ hxc₁
  have hxsR : ExtE sR.1 R := ExtE.of_extends ⟨_ :: _, rfl⟩ hxJ₁
  have hxe : ExtE e.1 R := ExtE.of_extends (dartStep_val C x wt K ops B banks dR e.1).1.1 hxsR
  have FE := formOK_rotStep ops hE RA _ 1 (box_formOK' C x wt banks hE hpos _ _ _ _ _ r (ExtE.of_extends ⟨_, rfl⟩ hxe))
    hxe
  have FR := dartStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol dR e.1 hxsR
  have FJ₁ := juxt_formOK' C x wt ops banks hE RA hinj htr hpos hcol FE FR
    (Extends.trans ⟨_, rfl⟩ ⟨_, rfl⟩).length_le le_rfl (dartStep_val C x wt K ops B banks dR e.1).1.1.length_le hxJ₁
  have FC₁ := formOK_closeStep hE 1 (dartKeep x dR) FJ₁ hxc₁
  have FR₁ : Record.FormOK Cat K R r.exprs.length r₁ := formOK_rotStep ops hE RA (dartKeepDual x dL) 1 FC₁ hxr₁
  have FL := dartStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol dL r₁.1 hxsL
  have hr₁len : r.exprs.length ≤ r₁.1.exprs.length := by
    have h₁ : Extends r e.1 := Extends.trans
      (r₂ := (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r).1)
      ⟨_, rfl⟩ ⟨_, rfl⟩
    have h₂ : Extends e.1 sR.1 := (dartStep_val C x wt K ops B banks dR e.1).1.1
    have h₃ : Extends sR.1 (juxtStep banks (bankBase C x wt) ops e.2 sR).1 := ⟨_ :: _, rfl⟩
    have h₄ : Extends (juxtStep banks (bankBase C x wt) ops e.2 sR).1 c₁.1 := ⟨_, rfl⟩
    have h₅ : Extends c₁.1 r₁.1 := ⟨_, rfl⟩
    exact (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))).length_le
  have hsLlen : r₁.1.exprs.length ≤ sL.1.exprs.length := by
    rw [hsL]; exact (dartStep_val C x wt K ops B banks dL r₁.1).1.1.length_le
  have FJ₂ := juxt_formOK' C x wt ops banks hE RA hinj htr hpos hcol (s₁ := r₁.1) (f₁ := r₁.2) (rf := sL)
    (lo₁ := r.exprs.length) (lo₂ := r₁.1.exprs.length) FR₁ FL
    hr₁len le_rfl hsLlen hxJ₂
  exact formOK_closeStep hE _ (dartKeep x dL) FJ₂ hx

/-- **The further pairs of a face keep the runs of the form.** -/
theorem pairsRest_formOK : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm) (lo : ℕ),
    lo ≤ rf.1.exprs.length → Record.FormOK Cat K R lo rf → ExtE (pairsRest C x wt ops B banks l rf).1 R →
    Record.FormOK Cat K R lo (pairsRest C x wt ops B banks l rf)
  | dR :: dL :: l, rf, lo, hlo, h, hx => by
    rw [pairsRest] at hx ⊢
    have hxJ := ExtE.of_extends (pairsRest_spec_ext C x wt ops B banks l _) hx
    have hxP : ExtE (pairStep C x wt ops B banks dR dL rf.1).1 R := ExtE.of_extends ⟨_ :: _, rfl⟩ hxJ
    have FP := pairStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol dR dL rf.1 hxP
    have hPl := (pairStep_val C x wt K ops B banks dR dL rf.1).1.1.length_le
    have FJ := juxt_formOK' C x wt ops banks hE RA hinj htr hpos hcol h FP hlo le_rfl hPl hxJ
    exact pairsRest_formOK l _ lo (le_trans hlo (le_trans hPl (Extends.length_le ⟨_ :: _, rfl⟩))) FJ hx
  | [], _, _, _, h, _ => h
  | [_], _, _, _, h, _ => h

/-- **The content of a face has the runs of its form.** -/
theorem faceStep_formOK (d : Fin (board D x).dartCount) (r : Record)
    (hx : ExtE (faceStep C x wt ops B banks d r).1 R) :
    Record.FormOK Cat K R r.exprs.length (faceStep C x wt ops B banks d r) := by
  unfold faceStep at hx ⊢
  split
  next dR dL l heq =>
    rw [heq] at hx
    have hxP := ExtE.of_extends (pairsRest_spec_ext C x wt ops B banks l _) hx
    exact pairsRest_formOK C x wt ops B banks hE RA hinj htr hpos hcol l _ _
      (pairStep_val C x wt K ops B banks dR dL r).1.1.length_le
      (pairStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol dR dL r hxP) hx
  next hno =>
    split at hx
    · next dR dL l heq => exact absurd heq (hno dR dL l)
    · exact box_formOK' C x wt banks hE hpos _ _ _ _ _ r hx

omit RA hinj htr hpos hcol in
theorem scalarsStep_formOK : ∀ (cs : List ℕ) (rf : Record × BVForm) (lo : ℕ), Record.FormOK Cat K R lo rf →
    ExtE (scalarsStep cs rf).1 R → Record.FormOK Cat K R lo (scalarsStep cs rf)
  | [], _, _, h, _ => h
  | c :: cs, rf, lo, h, hx => by
    have hx' : ExtE (scalarStep c rf).1 R := ExtE.of_extends (scalarsStep_ext cs (scalarStep c rf)) hx
    exact scalarsStep_formOK cs _ lo (formOK_scalarStep c h hx') hx

end Instance

end SymPlGH.Paper.Section14Record
