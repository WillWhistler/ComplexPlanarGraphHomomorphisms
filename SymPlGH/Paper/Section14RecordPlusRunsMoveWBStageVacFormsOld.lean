module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOld
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOp
public import SymPlGH.Paper.Section14RecordPlusRunsFormShared
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvForms
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBelowFull

/-!
# The old stored forms after the vacuum step (Theorem 14.10, `The content`; Lemma 14.23)

The record after the vacuum step extends the record before it, keeps every stored form whose node is an old node, and
keeps the content of every face other than the disk and the face beyond (`vacFull_facts`, `vac_face_full`). A leaf
shared at the record with the program after the step occurs in no content of an old face (`vacNoOcc_shared_ext`), and
a leaf shared after the step occurs in no content after it, by the runs of its diagram. So every old form keeps its
runs (`formRunsX_lift_shared`), with its codes distinct and apart from those of the other contents; with the runs of
the two new forms, the record after the vacuum step keeps the runs of its stored forms (`vacFull_formsRun_of_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- A shared leaf is a node of the program. -/
theorem vacSharedLeaf_lt {R : Record} {q : ℕ} (h : Record.SharedLeaf K R q) : q < R.program.length := by
  obtain ⟨⟨c, o, hco, -⟩, -⟩ := h
  by_contra hn
  rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco

/-- **A leaf shared at a record with an extended program occurs in no content of an old face**, on the expansions
of an extension `R`, when the old record keeps the runs of its diagram. -/
theorem vacNoOcc_shared_ext (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {r R : Record}
    (hI : Record.GrowInv K r) (hcov : r.Covered Cat K) (hext : r.Extends R) (hW : PlusRunInvW Cat K r)
    {f : ℕ} (hf : f < r.faces.length) (hc : Record.faceContent r f < r.exprs.length) :
    ∀ q, Record.SharedLeaf K ({ r with program := R.program } : Record) q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent r f))
        (Cat.flatAddr R.program q) p x := by
  have hb' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward
    hcov hext hc
  obtain ⟨⟨more, hmore⟩, -⟩ := hext
  have hG : Record.ProgGrow r ({ r with program := R.program } : Record) := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E₁ : Record.ExtOK Cat K r ({ r with program := R.program } : Record) := ⟨hCat, hNew, hK, hI, hcov, hG⟩
  have eR : extRen Cat r ({ r with program := R.program } : Record) = extRen Cat r R := rfl
  intro q hq p x hx
  rw [hb'] at hx
  have hql : q < R.program.length := vacSharedLeaf_lt (K := K) (R := ({ r with program := R.program } : Record)) hq
  by_cases hlt : q < r.program.length
  · have hshr := (E₁.shared hlt).mp hq
    have ha : Cat.flatAddr R.program q = extRen Cat r R (Cat.flatAddr r.program q) := by
      rw [← eR]; exact E₁.addr hlt
    rw [ha, ← eR, occLetter_progRename E₁.ren] at hx
    exact hW.sharedNoOcc q hlt hshr p (.content f x) ⟨hf, hx⟩
  · exact (E₁.newAbsent (not_lt.mp hlt) hql _).1 p x (by rw [eR]; exact hx)

section Old

variable {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The record after the vacuum step keeps the runs of its stored forms**, given those of its new forms (the forms
whose nodes are new): the old forms keep their runs from the record before the step. -/
theorem vacFull_formsRun_of_new (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hP : PlusInv Cat K r) (hcov' : (r.vacFull ops i).Covered Cat K) (hW' : PlusRunInvW Cat K (r.vacFull ops i))
    (hpos' : ∀ q < (r.vacFull ops i).program.length, ¬ Record.SharedLeaf K (r.vacFull ops i) q →
      0 < ((Cat.plusProgram (r.vacFull ops i).program).word (Cat.flatAddr (r.vacFull ops i).program q)).length)
    (hN : ∀ g ∈ (r.vacFull ops i).forms, r.exprs.length ≤ g.node → ∀ f < (r.vacFull ops i).faces.length,
      Record.faceContent (r.vacFull ops i) f = g.node → Record.FormRuns Cat K (r.vacFull ops i) g) :
    Record.FormsRun Cat K (r.vacFull ops i) := by
  have hS := C.stage
  have hG := hS.growInv
  obtain ⟨hPg, hcr, ⟨fm, hfm, hmem, hnode⟩, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact hP.forms
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hNb : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨dV, dM, bV, fb, hfaces, hforms, hfb, hdV, hdVb, -, -, -, -, -, -, hext, -, -, -⟩ :=
    vacFull_facts hK hdim PL ops M hbl hvac hPg hcr hfm hL hfm₂ hf hR hNb hg hf₂ hR₂ hL₂ hg₂ hYn hon₁ hon₂ hv₂ hJ₂
  obtain ⟨hlen', hface'⟩ := vac_face_full C (K.wire N) hfaces
  have hS' := vacFull_stageInv C hF hK hdim PL ops hrot M hbl hvac
  have hsep := vacFull_belowSep C hF hK hdim PL ops hrot M hbl hvac
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  set R := r.vacFull ops i with hRdef
  intro g hg' f hfR hcf
  by_cases hnew : r.exprs.length ≤ g.node
  · exact hN g hg' hnew f hfR hcf
  have hglt : g.node < r.exprs.length := not_le.mp hnew
  -- the old form
  have hg'' := hg'
  rw [hforms] at hg''
  obtain ⟨g₀, hg₀, h⟩ := mem_forms_two hg''
  have hgg : g = g₀ := by
    rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact absurd hdV (by simp only at hglt; omega)
    · exact absurd hglt (by rw [hfb]; omega)
    · exact absurd hglt (by rw [hfb]; omega)
    · rfl
  subst hgg
  -- its face is an old face
  have hf' : f < r.faces.length := by rw [← hlen']; exact hfR
  have hc := (hface' f hf').2.2
  have hcr' : Record.faceContent R f = (R.faces.getD f ([], [], 0)).2.2 := rfl
  have hcf₀ : Record.faceContent r f = g.node := by
    rw [hcr', hc] at hcf
    by_cases hj : f = r.vacFaceIdx (r.graph.vacKb i)
    · rw [if_pos hj] at hcf; exact absurd hglt (by rw [← hcf]; omega)
    · rw [if_neg hj] at hcf
      by_cases hi : f = r.vacFaceIdx i
      · rw [if_pos hi] at hcf; exact absurd hglt (by rw [← hcf]; omega)
      · rw [if_neg hi] at hcf; exact hcf
  obtain ⟨hnl, hml, -⟩ := hFsl g hg₀
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hP.forms g hg₀ f hf' hcf₀
  have hno := vacNoOcc_shared_ext hCat hNew hK hG hP.covered hext hP.runs hf' (by rw [hcf₀]; exact hnl)
  rw [hcf₀] at hno
  have hE' : ∀ e ∈ r.exprs, e.NodesBelow R.program.length := fun e he =>
    ENode.nodesBelow_mono hext.programLength_le e (hG.exprsBelow e he)
  have X := formRunsX_lift_shared htr hCat hNew hK hG hP.covered hext hS'.backward hE' hml hnl
    (fun q h1 _ => hno q h1)
    (fun q h1 _ p x hx => hW'.sharedNoOcc q (vacSharedLeaf_lt h1) h1 p (.content f x) ⟨hfR, by rw [hcf]; exact hx⟩)
    hpos' (formRunsX_of_formRunsE H)
  exact ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
    (codes_lift hCat hK hG hP.covered hext hml H.codes) (codesOther_of_belowSep htr hcov' hsep hg')⟩

end Old

end SymPlGH.Paper.Section14Record
