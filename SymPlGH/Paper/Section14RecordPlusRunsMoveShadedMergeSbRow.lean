module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSb

/-!
# The row of the merged content of the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

`Record.sbMerge_row`: on the record before the juxtaposition, the merged content of the shaded bigon
(`Record.sbPipe`) is the juxtaposition of the contents of the faces across the bigon followed by a row of steps on
their target items and readings (`MgItemsRun`): the rotations of the last rotation, then one closing for each
removed crossing, the closings closing the keys of the removed crossings in order, each against the node of its
crossing or against a dual of it written at the end of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem Record.dropFace_found_zero {s : Record} (h : s.Found 1) : (s.dropFace 0).Found 0 := by
  unfold Record.Found at h ⊢
  rw [Record.dropFace_contentOf_zero]
  exact h

/-- **The merged content of the shaded bigon as a row** (see the head of the file). -/
theorem Record.sbMerge_row (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hWL : Cat.WordsListed (r.sbPreMerge d ops).program) (hOW : Cat.OldWords (r.sbPreMerge d ops).program)
    (hwt : (r.sbPreMerge d ops).WellTyped K) (hcov : (r.sbPreMerge d ops).Covered Cat K)
    (hF : Cat.FlatCat) (hB : Backward (r.sbPreMerge d ops).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hrotn : ∀ a ∈ r.sbRotIts d, a.node < (r.sb d).program.length)
    (hits : ∀ x ∈ r.sbReading₀ d, x.node < (r.sb d).program.length)
    (hcl : SbMergeCloses (r.sbPreMerge d ops) (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (hmatch : ItemsMatch (r.sbMergedRot d) (r.sbReading₀ d)) {tB tD : List Item}
    (hlB : (r.sbPreMerge d ops).exprLegs K (Record.faceContent (r.sbPreMerge d ops) (r.sbI₂ d)) = some ([], tB))
    (hlD : (r.sbPreMerge d ops).exprLegs K (Record.faceContent (r.sbPreMerge d ops) (r.sbI₁ d)) = some ([], tD)) :
    ∃ (ss₁ ss₂ : List MgStep) (v : List Item),
      MgItemsRun Cat (r.sbPreMerge d ops)
        (.tensor (Record.nodeTagged Cat K (r.sbPreMerge d ops) (Record.faceContent (r.sbPreMerge d ops) (r.sbI₂ d)))
          (Record.nodeTagged Cat K (r.sbPreMerge d ops) (Record.faceContent (r.sbPreMerge d ops) (r.sbI₁ d))))
        (tB ++ tD) (r.sbRead₂ d ++ r.sbRead₁ d) (ss₁ ++ ss₂)
        (Record.nodeTagged Cat K (r.sbPreMerge d ops) ((r.sbPipe d ops).contentOf 0)) v
        (stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d)) ∧
      (r.sbPreMerge d ops).exprLegs K ((r.sbPipe d ops).contentOf 0) = some ([], v) ∧
      (∀ st ∈ ss₁, st.close = none) ∧ ss₂.map MgStep.key = (NormStep.stubs (r.sbParts d).steps).map Prod.fst ∧
      (∀ st ∈ ss₂, ∃ e ∈ NormStep.stubs (r.sbParts d).steps, st.key = e.1 ∧ st.node = e.2.1 ∧ ∃ tt,
        st.close = some tt ∧ ∃ p₀ : ℕ, tt.2.1 = (Cat.flatAddr (r.sbPreMerge d ops).program p₀, true) ∧
        p₀ < (r.sbPreMerge d ops).program.length ∧ (p₀ = e.2.1 ∧ e.2.2 = true ∨
          e.2.2 = false ∧ (r.sbPreMerge d ops).program[p₀]? = some (.dual e.2.1) ∧
          (r.sbPipe₆ d ops).program.length ≤ p₀)) ∧
      ss₂.Pairwise (fun st st' => ∀ (tt tt' : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) (p₁ p₂ : ℕ),
        st.close = some tt → st'.close = some tt' → tt.2.1 = (Cat.flatAddr (r.sbPreMerge d ops).program p₁, true) →
        tt'.2.1 = (Cat.flatAddr (r.sbPreMerge d ops).program p₂, true) → p₁ < (r.sbPreMerge d ops).program.length →
        p₂ < (r.sbPreMerge d ops).program.length → (r.sb d).program.length ≤ p₁ → p₁ ≠ p₂) := by
  set s := r.sbPreMerge d ops with hsdef
  have i₁ := hFS.i₁_lt
  have i₂ := hFS.i₂_lt
  obtain ⟨hc₂, hc₁, -, -⟩ := Record.sbPreMerge_content r d ops i₁ i₂ hFS.ne hlen
  obtain ⟨hn₄, hF₄₀, hF₄₁, hfl₄, hne₄⟩ := Record.sbPr₄_stage r d ops Cat hI hfs hFS
  set pr₄ := r.sbPr₄ d ops with hpr₄
  set pr₅ := (pr₄.sbJuxt ops 1 0).dropFace 0 with hpr₅
  set pr₆ := Record.rotItems ops 0 (r.sbRotItems d) pr₅ with hpr₆
  have hpipe : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) pr₆ := rfl
  have hpipe₆ : r.sbPipe₆ d ops = pr₆ := rfl
  have hpipeS : (r.sbPipe d ops).Extends s := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  -- the stages extend the record
  obtain ⟨J₁, J₂, J₃, J₄⟩ := Record.sbJuxt_exp (Cat := Cat) (K := K) ops hn₄ hfl₄ hF₄₁ hF₄₀
  have hn₅ : ∀ h ∈ pr₅.forms, h.node < pr₅.exprs.length := J₃
  have A₆ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 (r.sbRotItems d) hn₅
  obtain ⟨m₄, hm₄⟩ := Record.sbPr₄_grows r d ops
  obtain ⟨m₅, hm₅⟩ := Record.sbJuxt_grows ops pr₄ 1 0
  obtain ⟨m₆, hm₆⟩ := Record.rotItems_grows ops 0 (r.sbRotItems d) pr₅
  have hp₅ : pr₅.program = (r.sb d).program ++ (m₄ ++ m₅) := by
    show (pr₄.sbJuxt ops 1 0).program = _; rw [hm₅, hm₄, List.append_assoc]
  have hp₆ : pr₆.program = (r.sb d).program ++ (m₄ ++ m₅ ++ m₆) := by
    rw [hm₆, hp₅, List.append_assoc]
  have hstub : ∀ x ∈ NormStep.stubs (r.sbParts d).steps, x.2.1 < pr₆.program.length := fun x hx => by
    have := Record.sb_stub_lt hI d x hx
    rw [hp₆, List.length_append]; omega
  have A₇ := Record.FaceStepE.sbCloses (Cat := Cat) (K := K) (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) A₆.nodes hstub
  rw [hpipe] at hpipeS
  have E₆ : pr₆.Extends s := A₇.ext.trans_mg hpipeS
  have E₅ : pr₅.Extends s := A₆.ext.trans_mg E₆
  have E₄' : (pr₄.sbJuxt ops 1 0).Extends s :=
    (extends_of_program (s := pr₄.sbJuxt ops 1 0) (s' := pr₅) ⟨[], (List.append_nil _).symm⟩ rfl).trans_mg E₅
  -- the two contents before the juxtaposition
  obtain ⟨xB, hxB⟩ := Record.plusAt_some hWL hOW hwt hcov hlB
  obtain ⟨xD, hxD⟩ := Record.plusAt_some hWL hOW hwt hcov hlD
  have eB := nodeTagged_of_plusAt Cat K hxB
  have eD := nodeTagged_of_plusAt Cat K hxD
  have XB : Record.ExpAt Cat K s (pr₄.contentOf 1) xB tB := by rw [← hc₂]; exact ⟨hxB, hlB⟩
  have XD : Record.ExpAt Cat K s (pr₄.contentOf 0) xD tD := by rw [← hc₁]; exact ⟨hxD, hlD⟩
  have hJ := J₄ s E₄' hwt xB tB xD tD XB XD
  have hJ' : Record.ExpAt Cat K s (pr₅.contentOf 0) (.tensor xB xD) (tB ++ tD) := by
    rw [hpr₅, Record.dropFace_contentOf_zero]; exact hJ
  have hF₅ : pr₅.Found 0 := Record.dropFace_found_zero (Record.found_sbJuxt ops hfl₄ hF₄₁ hF₄₀ hne₄.symm)
  have hfl₅ : 0 < pr₅.faces.length := by
    show 0 < ((pr₄.sbJuxt ops 1 0).faces.eraseIdx 0).length
    rw [List.length_eraseIdx]; rw [J₂]; split <;> omega
  -- the last rotation
  obtain ⟨ss₁, x', t', run₁, hx₆, hnone⟩ := Record.sbRotRun ops hwt rfl (r.sbRotIts d) (r.sbRead₂' d ++ r.sbRead₁ d)
    (r.sbRotItems d) pr₅ _ _ (r.sbRotItems_match d)
    (fun a ha => by rw [hp₅, List.length_append]; have := hrotn a ha; omega) hn₅ hF₅ hfl₅ E₆ hJ'
  -- the closings
  have K₆ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 0 (r.sbRotItems d) hn₅ hfl₅
  have hws : ∃ more, s.program = (r.sb d).program ++ more := by
    obtain ⟨m₇, hm₇⟩ := A₇.ext.program
    exact ⟨m₄ ++ m₅ ++ m₆ ++ m₇, by
      show (r.sbPipe d ops).program = _
      rw [hpipe, hm₇, hp₆, List.append_assoc]⟩
  obtain ⟨ss₂, z, v, run₂, hz, hkeys, hinfo, hpair⟩ := Record.sbCloseRun hwt rfl hF hB (r.sb d).program hws
    (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d) (r.sbReading₀ d) pr₆ x' t' hcl hmatch hits
    (Record.sb_stub_lt hI d)
    ⟨_, hp₆⟩ A₆.nodes (K₆.found hF₅) (by rw [A₆.faces]; exact hfl₅) hpipeS hx₆
  have run₁' : MgItemsRun Cat s (.tensor xB xD) (tB ++ tD) (r.sbRead₂ d ++ r.sbRead₁ d) ss₁ x' t' (r.sbMergedRot d) := by
    rw [Record.sbRead₂_split, List.append_assoc]
    exact run₁
  have ez : Record.nodeTagged Cat K s ((r.sbPipe d ops).contentOf 0) = z := by
    rw [hpipe]; exact nodeTagged_of_plusAt Cat K hz.1
  refine ⟨ss₁, ss₂, v, ?_, by rw [hpipe]; exact hz.2, hnone, hkeys, fun st hst => ?_, hpair⟩
  · rw [eB, eD, ez]; exact run₁'.append run₂
  · obtain ⟨e, he, h1, h2, tt, h3, p₀, h4, h5, h6⟩ := hinfo st hst
    exact ⟨e, he, h1, h2, tt, h3, p₀, h4, h5, by rw [hpipe₆]; exact h6⟩

end SymPlGH.Paper.Section14Record
