module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWUnrotRest
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeFactsHold

/-!
# The runs of the shaded doubled leaf: the two faces of the record after the box away from the final digon (proof of
Lemma 14.23, Lemma 14.40)

Away from the final digon the record after the box has the faces of the record, with `W` reading the far sides of the
fresh crossings and then `S_h M'`, and the box face last, reading `C_r` and the near sides of the fresh crossings
backwards. Both are tracked (`slBoxRec_trackW_nonfinal`, `slBoxRec_trackD_nonfinal`), and the record keeps the cover
of its faces: the box face and a rotated `W` read the ports of their target items by identity leaves, an unrotated
`W` is covered through the face `W` after the rotations (`slBoxRec_W_unrot_cover_nonfinal`), and the other faces are
the faces after the re-rooting, on keys that the box keeps (`Record.slBox_otherCover`). This is the statement
`SLBoxedTracksNonfinal` (`slBoxedTracksNonfinal_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The tracks of the two faces of the record after the box and the cover of its faces, away from the final
digon** (see the head of the file). -/
theorem slBoxedTracksNonfinal_holds : SLBoxedTracksNonfinal D Cat K Kt letters decs PM ops test scale := by
  intro hCat hNew hK htr hF hWL hOW laws hBF x r r' d N hH hA hPG _ hFCG hop hH' hcov' hfin hN
  set SB := r.slBoxRec ops scale r' d N with hSB
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hSh : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  have hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length := hWE.W_lt
  have hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup := Record.slPreBox_keys_nodup ops r' hI hSh
  have hNV := Record.slNV_prog ops scale test hop hN
  obtain ⟨nm', Dt', _, _, e', st', ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inl hfin)
  obtain ⟨-, hc₀, -, -, -⟩ := h.tu₀_facts
  obtain ⟨m₂, hm₂⟩ := Record.slRf₂_prog_ex ops r d
  have hVB : ∀ z ∈ r.slV d, z.1 < (r.slBoxR ops scale d N).1.program.length := fun z hz => by
    obtain ⟨mb, hmb⟩ := (Record.slBoxR_ext_rf₂ ops scale r d N).program
    rw [hmb, List.length_append, hm₂, List.length_append]
    have := hc₀ z (List.mem_of_mem_take hz); omega
  -- the two faces
  obtain ⟨tB, htB, hlgB⟩ := slBoxRec_trackW_nonfinal D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF
    hWL hOW x r r' d N hH hA hPG hFCG hop hH' hcov' hfin hP hNV hVB
  obtain ⟨tD, htD, hpD⟩ := slBoxRec_trackD_nonfinal D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF
    hWL hOW laws hBF x r r' d N hH hA hPG hFCG hop hH' hcov' hfin hN hP
  refine ⟨⟨tB, htB⟩, ⟨tD, htD⟩, ?_⟩
  -- the cover of the faces
  obtain ⟨s₂, F₂, hsh₂, hfl₂, -, -, hoth₂, -⟩ := slRotStage_holds D Cat K Kt letters decs PM ops test scale hCat hNew
    hK htr hF hWL hOW x r r' d hH hA hPG hFCG hop hH' hcov'
  have hs₂p : s₂.program = r'.program := by rw [hsh₂]; rfl
  have hs₂e : s₂.exprs = r'.exprs := by rw [hsh₂]; rfl
  have hs₂tr : s₂.trees = (r.slRr r' d).trees := by rw [hsh₂]; rfl
  refine (faceCover_iff_at _).mpr fun f hf => ?_
  rw [Record.slBoxRec_faces_length] at hf
  by_cases hfD : f = r.faces.length
  · subst hfD
    exact htD.faceCoverAt hI'.typed hpD
  by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
  · subst hfW
    by_cases hYA : r.slY₀ d = [] ∧ r.slA d = []
    · exact slBoxRec_W_unrot_cover_nonfinal D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
        x r r' d N hH hA hPG hFCG hop hH' hcov' hfin hN hYA.1 hYA.2
    · have hYA' : r.slY₀ d ≠ [] ∨ r.slA d ≠ [] := by tauto
      have hcon : Record.faceContent SB (Section14Record.faceOf r (r.graph.L d)) = (r.slRf₂ ops d).2.node :=
        Record.slBoxRec_content_W ops scale r r' d N hW
      have hpo := Record.slBoxRec_W_portsOut (Cat := Cat) ops scale r r' d N (hWL _) (hOW _) hI'.typed hcov'
        (Record.slRf₂_extends_out ops test scale hop) hYA' hlgB
      rw [← hcon] at hpo
      exact htB.faceCoverAt hI'.typed hpo
  · exact Record.slBox_otherCover ops scale hde hu hI hA hfin r' N F₂.cover hs₂tr hs₂p hs₂e hfl₂ hoth₂ hP f
      (by omega) hfW

end Holds

end SymPlGH.Paper.Section14Record
