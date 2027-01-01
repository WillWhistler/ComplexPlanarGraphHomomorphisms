module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivMapTop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivData
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivBareRuns

/-!
# The runs of the stored forms after the subdivision (Lemma 14.8)

The record `v` with the program of the subdivision (`Record.m2SubProg`) keeps the invariant of the expansion
(`plusInv_extend`). A stored form of the subdivision is an old form, whose node and map expand as before, renamed, or
the form of the top of the cups, whose node and map expand to the old ones, renamed, with the same chain of placed cups
(`m2Subdiv_tagged_top'`, `m2Subdiv_tagged_map`); so its runs follow those of its node (`formRunsE_chainE`,
`m2Subdiv_formsRun`), given that the placed cups have no occurrence of a shared leaf and the shared leaves stay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable {v rs r₁ : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

/-- **The runs of the stored forms after the subdivision.** -/
theorem m2Subdiv_formsRun (hcore : m2Core v d = some r₁) (hC₁ : RunInvCore K r₁) (hI : RunInvCore K v)
    (hP : PlusInv Cat K v) (hCI : v.ContentItems K)
    (hl : Cat.WordsListed v.program) (hold : Cat.OldWords v.program)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {fa : ℕ} (hfa : fa < v.faces.length) (hraIn : v.m2Ra d ∈ (v.faces[fa]).1)
    (hraNot : ∀ g (hg : g < v.faces.length), g ≠ fa → v.m2Ra d ∉ (v.faces[g]).1)
    {Pre Rest : List RItem} (hread : Record.faceReading (v.faces[fa]) = Pre ++ Rest)
    (hpos : itemLetters v.program Pre = v.m2Pos d)
    (hCW : ∀ f ∈ v.faces, (nodeValue K v f.2.2).tgt = (Record.faceReading f).flatMap v.itemWord)
    (hCF : ∀ f ∈ v.faces, ∃ fm ∈ v.forms, fm.node = f.2.2)
    (hsh : ∀ q, Record.SharedLeaf K rs q ↔ Record.SharedLeaf K (Record.m2SubProg v rs) q)
    (hQsh : ∀ tgt s, v.exprLegs K (v.faces[fa]).2.2 = some ([], tgt) → splitItems v.program (v.m2Pos d) tgt = some s →
      ∀ x ∈ Cat.cupDatas rs.program s (v.m2Pn d) (v.m2Pn d).length, ∀ q,
        Record.SharedLeaf K (Record.m2SubProg v rs) q → ∀ p y,
        ¬ OccLetter (Cat.plusProgram rs.program) (Cat.cupStepM rs.program x.1 x.2.1 x.2.2) (Cat.flatAddr rs.program q) p y) :
    Record.FormsRun Cat K rs := by
  set vg := Record.m2SubProg v rs with hvg
  have hGI : Record.GrowInv K v :=
    ⟨hI.backward, hI.typed, hI.exprsBelow, hI.exprBackward, hI.treesBelow, hI.itemsOfTrees, hCI⟩
  have hPg := plusInv_extend Cat K hCat hNew hK hGI (m2SubProg_grow hs) hP
  have FR := hPg.forms
  have hcov := hP.covered
  have hext := m2SubProg_extends hs
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  -- the tags of the old nodes
  have tagG : ∀ c < v.exprs.length, Record.nodeTagged Cat K vg c = renameP (extRen Cat v rs) (Record.nodeTagged Cat K v c) :=
    fun c hc => nodeTagged_extendOf hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov hext hc
  have tagS : ∀ c < v.exprs.length, Record.nodeTagged Cat K rs c = Record.nodeTagged Cat K vg c := fun c hc => by
    rw [m2Subdiv_tagged_old hs hCat hK hI hcov hc, tagG c hc]
  -- the markers
  have hexprs : rs.exprs = v.exprs ++ (cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d)
      v.exprs.length ++ cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2Form d).map (v.m2Pos d)
        (v.exprs.length + (v.m2Pn d).length)) := by
    rw [m2Subdiv_exprs hs, List.append_assoc]
  have hes : ∀ e ∈ cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d) v.exprs.length ++
      cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2Form d).map (v.m2Pos d) (v.exprs.length + (v.m2Pn d).length),
      e.NoLegs := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, a', i', rfl⟩ := cupChain_placeCup _ _ _ _ _ e he; trivial
    · obtain ⟨p, a', i', rfl⟩ := cupChain_placeCup _ _ _ _ _ e he; trivial
  obtain ⟨ml₁, rs₁, ma₁⟩ := markers_noLegs (Cat := Cat) (K := K) hK hI.backward hI.exprsBelow hm hexprs hes
  obtain ⟨ml₂, rs₂, ma₂⟩ := markers_noLegs (Cat := Cat) (K := K) (s := vg) (es := []) hK hI.backward hI.exprsBelow hm
    (by simp [hvg, Record.m2SubProg]) (fun e he => absurd he List.not_mem_nil)
  have hml : Record.markerLeaf Cat rs = Record.markerLeaf Cat vg := ml₁.trans ml₂.symm
  have hrs : Record.runStarts Cat K rs = Record.runStarts Cat K vg := rs₁.trans rs₂.symm
  have hma : Record.markerAux Cat K rs = Record.markerAux Cat K vg := ma₁.trans ma₂.symm
  have hlenF : rs.faces.length = v.faces.length := m2Subdiv_faces_length hs
  have hcv : ∀ f < v.faces.length, Record.faceContent v f < v.exprs.length := fun f hf => content_lt_core hI hf
  -- the contents of the faces away from `ra`
  have hcO : ∀ f (hf : f < v.faces.length), f ≠ fa → Record.faceContent rs f = Record.faceContent v f := by
    intro f hf hne
    rw [m2Subdiv_faceContent hs hf, if_neg (hraNot f hf hne), faceContent_getElem hf]
  have hcnd := hI.contentsFree.1
  have hcne : ∀ f (hf : f < v.faces.length), f ≠ fa → Record.faceContent v f ≠ Record.faceContent v fa := by
    intro f hf hne e
    rw [faceContent_getElem hf, faceContent_getElem hfa] at e
    have := (List.Nodup.getElem_inj_iff (l := v.faces.map fun f => f.2.2) hcnd
      (i := f) (j := fa) (hi := by simpa using hf) (hj := by simpa using hfa)).mp (by simpa using e)
    exact hne this
  -- every face of the subdivision has the markers of the face of the record with the grown program
  have hMk : ∀ f' (hf' : f' < v.faces.length), markers (Record.nodeTagged Cat K rs (Record.faceContent rs f')) =
      markers (Record.nodeTagged Cat K vg (Record.faceContent vg f')) := by
    intro f' hf'
    by_cases hfa' : f' = fa
    · subst hfa'
      by_cases hps : intervalPieces (v.m2Fz d) = []
      · have hpn : v.m2Pn d = [] := by unfold Record.m2Pn; rw [hps]; rfl
        have hc : Record.faceContent rs f' = Record.faceContent v f' := by
          rw [m2Subdiv_faceContent hs hf', faceContent_getElem hf', hpn]; split_ifs <;> rfl
        rw [hc, tagS _ (hcv f' hf')]; rfl
      · obtain ⟨tgt, s, -, -, htagA, -, -⟩ := m2Subdiv_top_data hs hcore hC₁ hI hcov hCI hCW hl hold hCat hK hps hf'
          hraIn hread hpos
        have e1 : Record.nodeTagged Cat K rs (Record.faceContent rs f') = Record.tagF Cat K rs f' := rfl
        rw [e1, htagA, PlusCatalogue.markers_chainE, tagF_m2Relab]
        show _ = markers (Record.nodeTagged Cat K vg (Record.faceContent v f'))
        rw [tagG _ (hcv f' hf')]
    · rw [hcO f' hf' hfa', tagS _ (hcv f' hf')]; rfl
  -- the transfer of a form whose node and map are old, through no cups
  have oldForm : ∀ fm ∈ v.forms, ∀ f (hf : f < v.faces.length), Record.faceContent v f = fm.node →
      (∀ f' (hf' : f' < v.faces.length), Record.faceContent rs f' ≠ fm.node → Record.faceContent v f' ≠ fm.node) →
      Record.FormRuns Cat K rs fm := by
    intro fm hfm f hf hcf hne
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := FR fm hfm f hf hcf
    obtain ⟨src, tgt, hln, hlm⟩ := hI.formItems fm hfm
    refine formRunsE_chainE H rs.program [] rfl (by rw [tagS _ (lt_of_exprLegs_some hlm)]; rfl)
      (by rw [tagS _ (lt_of_exprLegs_some hln)]; rfl) hml hrs hma hsh (fun s hs' => absurd hs' List.not_mem_nil) ?_
    intro f' hf' hne'
    rw [hlenF] at hf'
    exact ⟨f', hf', hne f' hf' hne', hMk f' hf'⟩
  intro fm' hfm' f hf hcf
  rw [hlenF] at hf
  rw [m2Subdiv_forms hs] at hfm'
  by_cases hpn : v.m2Pn d = []
  · rw [if_pos hpn] at hfm'
    have hc : ∀ g (hg : g < v.faces.length), Record.faceContent rs g = Record.faceContent v g := by
      intro g hg
      rw [m2Subdiv_faceContent hs hg, faceContent_getElem hg, hpn]
      split_ifs <;> rfl
    exact oldForm fm' hfm' f hf (by rw [← hc f hf]; exact hcf) fun f' hf' h => by rw [← hc f' hf']; exact h
  · rw [if_neg hpn] at hfm'
    have hps : intervalPieces (v.m2Fz d) ≠ [] := by
      intro h; apply hpn; unfold Record.m2Pn; rw [h]; rfl
    have hpos0 : 0 < (v.m2Pn d).length := List.length_pos_iff.mpr hpn
    have hmem : v.faces[fa] ∈ v.faces := List.getElem_mem hfa
    have hcf' : v.m2CupFace d = v.faces[fa] := m2CupFace_eq hI hmem hraIn
    have hca : Record.faceContent v fa = (v.m2CupFace d).2.2 := by rw [hcf', faceContent_getElem hfa]
    have htopA : Record.faceContent rs fa = cupChainTop (v.m2Pn d) (v.m2CupFace d).2.2 v.exprs.length := by
      rw [m2Subdiv_faceContent hs hfa, if_pos hraIn, hcf']
    have htopGe : v.exprs.length ≤ Record.faceContent rs fa := by
      rw [htopA]; unfold cupChainTop; rw [if_neg hpn]; omega
    rcases List.mem_append.mp hfm' with hfo | hfn
    · obtain ⟨hfo, hne⟩ := List.mem_filter.mp hfo
      have hne' : fm'.node ≠ (v.m2CupFace d).2.2 := by simpa using hne
      obtain ⟨src, tgt, hln, -⟩ := hI.formItems fm' hfo
      have hnl := lt_of_exprLegs_some hln
      have hffa : f ≠ fa := by
        rintro rfl; rw [← hcf] at hnl; omega
      refine oldForm fm' hfo f hf (by rw [← hcO f hf hffa]; exact hcf) fun f' hf' h => ?_
      by_cases hfa' : f' = fa
      · subst hfa'; rw [hca]; exact Ne.symm hne'
      · rw [← hcO f' hf' hfa']; exact h
    · rw [List.mem_singleton] at hfn
      subst hfn
      -- the form of the content of `fa`
      have hform : ∃ fm ∈ v.forms, fm.node = (v.m2CupFace d).2.2 := by
        obtain ⟨fm, h1, h2⟩ := hCF _ hmem; exact ⟨fm, h1, by rw [hcf']; exact h2⟩
      obtain ⟨hfmm, hfmn⟩ := m2Form_mem hform
      obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := FR (v.m2Form d) hfmm fa hfa (by rw [hfmn]; exact hca)
      obtain ⟨tgt, s, hlc, hsp, htagA, -, -⟩ := m2Subdiv_top_data hs hcore hC₁ hI hcov hCI hCW hl hold hCat hK hps hfa
        hraIn hread hpos
      have hcut : ∀ tgt', v.exprLegs K (v.m2CupFace d).2.2 = some ([], tgt') →
          ∃ s, splitItems v.program (v.m2Pos d) tgt' = some s := by
        intro tgt' h'
        rw [hcf'] at h'
        rw [h'] at hlc
        obtain rfl : tgt' = tgt := (Prod.mk.inj (Option.some.inj hlc)).2
        exact ⟨s, hsp⟩
      obtain ⟨srcm, tgtm, hlm⟩ := hI.formItems (v.m2Form d) hfmm
      have hsomeM := Record.plusFrom_some (Cat := Cat) hl hold hI.typed hcov hlm.2
      obtain ⟨srcm', tgt', s', hlc', -, hsp', hmapT⟩ := m2Subdiv_tagged_map hs hcore hCat hK hI hcov
        ⟨_, hmem, hraIn⟩ hform hcut hC₁.wordsNonempty hpn hsomeM
      rw [hcf'] at hlc'
      rw [hlc] at hlc'
      obtain rfl : tgt = tgt' := (Prod.mk.inj (Option.some.inj hlc')).2
      rw [hsp] at hsp'
      obtain rfl : s = s' := Option.some.inj hsp'
      have hmapl := lt_of_exprLegs_some hlm.2
      refine formRunsE_chainE H rs.program (Cat.cupDatas rs.program s (v.m2Pn d) (v.m2Pn d).length) rfl ?_ ?_ hml hrs hma
        hsh (fun x hx q hq p y => hQsh tgt s hlc hsp x hx q hq p y) ?_
      · show Record.nodeTagged Cat K rs (cupChainTop (v.m2Pn d) (v.m2Form d).map (v.exprs.length + (v.m2Pn d).length)) = _
        have e : cupChainTop (v.m2Pn d) (v.m2Form d).map (v.exprs.length + (v.m2Pn d).length) =
            v.exprs.length + (v.m2Pn d).length + ((v.m2Pn d).length - 1) := by
          unfold cupChainTop; rw [if_neg hpn]; omega
        rw [e, hmapT, tagG _ hmapl]
      · show Record.nodeTagged Cat K rs (cupChainTop (v.m2Pn d) (v.m2CupFace d).2.2 v.exprs.length) = _
        rw [← htopA]
        have e1 : Record.nodeTagged Cat K rs (Record.faceContent rs fa) = Record.tagF Cat K rs fa := rfl
        rw [e1, htagA, tagF_m2Relab, hfmn, ← hca, tagG _ (hcv fa hfa)]
      · intro f' hf' hne
        rw [hlenF] at hf'
        refine ⟨f', hf', ?_, hMk f' hf'⟩
        have hfa' : f' ≠ fa := by
          rintro rfl; exact hne (by rw [htopA])
        show Record.faceContent v f' ≠ (v.m2Form d).node
        rw [hfmn, ← hca]
        exact hcne f' hf' hfa'

end SymPlGH.Paper.Section14Record
