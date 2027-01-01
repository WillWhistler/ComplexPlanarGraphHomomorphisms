module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormsFold
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceMarkerCodes
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceSharedLeaves

/-!
# The runs of the stored forms of the entrance (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

Every form written by the faces of the entrance satisfies `Record.FormOK` at the entrance with forms
(`facesStep_formOK`). Since no shared leaf occurs in a content (`entrance_sharedNoOcc`), each stored form carries the
runs of its map against its node; the markers of the map carry distinct codes of legs of fixed maps, which are not the
codes of the markers of a content, legs of fixed nodes (`ewf_face_codes`). So the stored forms of the entrance carry
their runs (`entranceWithForms_formsRun`, the clause `forms` of the invariant of the expansion).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Instance

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

section Fold

variable {R : Record} (hE : Record.ExpOK Cat K R) (RA : Record.RotRunsAt Cat K R)
  (hinj : Cat.LettersApart) (htr : Cat.TransColour)
  (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
    0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
  (hcol : ∀ X₁ Y₁ X₂ Y₂ : Option ℕ, ∀ a ∈ Cat.flatW (legWord R.program
    (bankNodes banks (bankBase C x wt) X₁ Y₁ ++ bankNodes banks (bankBase C x wt) X₂ Y₂)), Cat.isColour a = false)
include hE RA hinj htr hpos hcol

/-- **Every form written by the faces satisfies `Record.FormOK`.** -/
theorem facesStep_formOK : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    ExtE (facesStep C x wt ops B banks first ds r).1 R →
    ∀ fm ∈ (facesStep C x wt ops B banks first ds r).2.2, ∃ lo s, Record.FormOK Cat K R lo (s, fm)
  | _, [], r, _ => by simp [facesStep]
  | first, d :: ds, r, hx => by
    simp only [facesStep] at hx ⊢
    set rf := if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
      else faceStep C x wt ops B banks d r with hrf
    have hxr : ExtE rf.1 R := ExtE.of_extends (facesStep_ext C x wt ops B banks false ds rf.1) hx
    intro fm hfm
    rcases List.mem_cons.mp hfm with rfl | hfm
    · have h : Record.FormOK Cat K R r.exprs.length rf := by
        rw [hrf] at hxr ⊢
        split_ifs at hxr ⊢
        · exact scalarsStep_formOK hE _ _ _
            (faceStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol d r
              (ExtE.of_extends (scalarsStep_ext _ _) hxr)) hxr
        · exact faceStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol d r hxr
      exact ⟨_, rf.1, h⟩
    · exact facesStep_formOK false ds rf.1 hx fm hfm

end Fold

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- **The stored forms of the entrance carry their runs** (the clause `forms` of the invariant of the expansion), when
its nodes have their expansions, it carries the runs through its rotations and its gathered bank wires carry no colour
letter. -/
theorem entranceWithForms_formsRun (hC : EntranceClassWires C)
    (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks)) (hF : Cat.FlatCat) (hR : Cat.FlatReach)
    (hE : Record.ExpOK Cat K (entranceWithForms C x wt ops B banks))
    (RA : Record.RotRunsAt Cat K (entranceWithForms C x wt ops B banks))
    (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hpos : ∀ q < (entranceWithForms C x wt ops B banks).program.length,
      ¬ Record.SharedLeaf K (entranceWithForms C x wt ops B banks) q →
      0 < ((Cat.plusProgram (entranceWithForms C x wt ops B banks).program).word
        (Cat.flatAddr (entranceWithForms C x wt ops B banks).program q)).length)
    (hcol : ∀ X₁ Y₁ X₂ Y₂ : Option ℕ, ∀ a ∈ Cat.flatW (legWord (entranceWithForms C x wt ops B banks).program
      (bankNodes banks (bankBase C x wt) X₁ Y₁ ++ bankNodes banks (bankBase C x wt) X₂ Y₂)), Cat.isColour a = false) :
    Record.FormsRun Cat K (entranceWithForms C x wt ops B banks) := by
  intro fm hfm f hf hfc
  have hx : ExtE (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1
      (entranceWithForms C x wt ops B banks) := ⟨[], (List.append_nil _).symm⟩
  obtain ⟨lo, s, hok⟩ := facesStep_formOK C x wt ops B banks hE RA hinj htr hpos hcol true (faceStarts x) _ hx fm hfm
  have hno : Record.NoShOcc Cat K (entranceWithForms C x wt ops B banks)
      (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks) fm.node) := by
    intro q hq p y hy
    have hql : q < (entranceWithForms C x wt ops B banks).program.length := by
      obtain ⟨c, o, hco, -⟩ := hq.1
      by_contra hq'
      rw [List.getD_eq_default _ _ (by omega)] at hco
      cases hco
    refine entrance_sharedNoOcc C x wt ops B banks hC hcov hF hR q hql hq p (.content f y) ⟨hf, ?_⟩
    rw [hfc]
    exact hy
  obtain ⟨⟨-, back, fwd, bBack, bFwd, NewM, NewC, X⟩, -, hmc⟩ := hok.2.2 hno
  have hm : ∀ {c : CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers c → e.2.1 ∈ codesAt c 0 := by
    intro c e h; rw [← markers_codes]; exact List.mem_map_of_mem h
  refine ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
    ?_ ?_⟩
  · intro e he e' he' h
    have hn := hmc.1
    rw [← markers_codes] at hn
    exact List.inj_on_of_nodup_map hn he he' h
  · intro e he f' hf' _ e' he' h
    obtain ⟨i, t, s', g, j, -, -, hi, hl⟩ := hmc.2 _ (hm he)
    obtain ⟨lf, hc, -⟩ := ewf_face_codes C x wt ops B banks hC hcov hf'
    obtain ⟨i', t', g', j', -, -, hi', -, hl'⟩ := hc.2 _ (hm he')
    have hii : i = i' := (legCode_inj (hl.symm.trans (h.trans hl'))).1
    subst hii
    rw [hi] at hi'
    cases hi'

end Instance

end SymPlGH.Paper.Section14Record
