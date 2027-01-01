module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedBoxEmpty
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxTreeFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFields

/-!
# The runs of the shaded doubled leaf: the two faces of the record after the box in the final digon (proof of
Lemma 14.23)

In the final digon the record after the box has the two faces `W` and the box face. `W` reads the far sides of the
fresh crossings and then `S_h M'` (`slBoxRec_trackW_final`), the box face `C_r` and the near sides of the fresh crossings
backwards (`Record.slBoxRec_trackD`, `slBoxRec_trackD_empty`), and both are covered (`slBoxRec_tracks_final`).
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

/-- **The two faces of the record after the box in the final digon are tracked, and the record keeps the cover of its
faces** when `W` is rotated, or when its unrotated face is covered. -/
theorem slBoxRec_tracks_final (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hc : r.slY₀ d = [] → r.slA d = [] → FaceCoverAt (Cat := Cat) (K := K) (r.slBoxRec ops scale r' d N) 0) :
    (∃ tB, Record.FaceTrack K (r.slBoxRec ops scale r' d N) 0
      (slFarIts (r.slBoxPs ops scale r' d N) ++ (r.slBoxSg d ++ r.slBoxM d)) tB) ∧
    (∃ tD, Record.FaceTrack K (r.slBoxRec ops scale r' d N) 1
      (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse) tD) ∧
    FaceCover Cat K (r.slBoxRec ops scale r' d N) := by
  set SB := r.slBoxRec ops scale r' d N with hSB
  have hI := hH.1
  have hI' := hH'.1
  obtain ⟨hflen, hW0⟩ := sl_final_shape ops test scale hH hA hop hH' hfin
  have hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length := by rw [hW0, hflen]; omega
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hSh : SLShape r d := slShape_of_denotes hde hu hI hA
  have hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup := Record.slPreBox_keys_nodup ops r' hI hSh
  have hNV := Record.slNV_prog ops scale test hop hN
  have hext := Record.slBoxR_ext_out ops scale test hop hN
  obtain ⟨nm', Dt', _, _, e', st', ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inr hside)
  obtain ⟨-, hc₀, -, -, -⟩ := h.tu₀_facts
  obtain ⟨m₂, hm₂⟩ := Record.slRf₂_prog_ex ops r d
  have hV : ∀ z ∈ r.slV d, z.1 < (r.slRf₂ ops d).1.program.length := fun z hz => by
    rw [hm₂, List.length_append]; have := hc₀ z (List.mem_of_mem_take hz); omega
  have hCf : ∀ z ∈ r.slCfine d, z.1 < (r.slRf₂ ops d).1.program.length := fun z hz => by
    rw [hm₂, List.length_append]; have := (Record.sl_cfineString hI d).1 z hz; omega
  have hVB : ∀ z ∈ r.slV d, z.1 < (r.slBoxR ops scale d N).1.program.length := fun z hz => by
    obtain ⟨mb, hmb⟩ := (Record.slBoxR_ext_rf₂ ops scale r d N).program
    rw [hmb, List.length_append]; have := hV z hz; omega
  -- the face `W`
  obtain ⟨tB, htB, hlgB⟩ := slBoxRec_trackW_final D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d N hH hA hPG hFCG hop hH' hcov' hfin hside hP hNV hVB
  -- the box face
  have hboxD : ∃ tD, Record.FaceTrack K SB r.faces.length
        (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse) tD ∧
      PortsOut Cat SB.program (Record.nodeTagged Cat K SB (Record.faceContent SB r.faces.length))
        (Cat.ports SB.program tD) := by
    by_cases hcs : (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse = []
    · have hC : r.slCfine d = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hcs).1
      have hV0 : r.slV d = [] := List.reverse_eq_nil_iff.mp (List.append_eq_nil_iff.mp hcs).2
      exact slBoxRec_trackD_empty D Cat K Kt letters decs PM ops test scale hWL hOW laws hBF x r r' d N hH hA hop hH'
        hcov' hside hN hC hV0
    · obtain ⟨-, -, -, Fp⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
        x r r' d hH hA hPG hFCG hop hH' hcov'
      exact Record.slBoxRec_trackD ops scale r r' d N (hWL _) (hOW _) hI'.typed hcov' hext hNV hV hCf hW Fp.keyed
        (slBoxRec_Cr_words_final D K Kt letters decs PM ops test scale x r r' d N hH hA hop hfin hside hP) hcs
  obtain ⟨tD, htD, hpD⟩ := hboxD
  rw [hflen] at htD hpD
  refine ⟨⟨tB, htB⟩, ⟨tD, htD⟩, ?_⟩
  refine (faceCover_iff_at _).mpr fun f hf => ?_
  rw [Record.slBoxRec_faces_length, hflen] at hf
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
  · by_cases hYA : r.slY₀ d = [] ∧ r.slA d = []
    · exact hc hYA.1 hYA.2
    · have hYA' : r.slY₀ d ≠ [] ∨ r.slA d ≠ [] := by tauto
      have hcon : Record.faceContent SB 0 = (r.slRf₂ ops d).2.node := by
        have := Record.slBoxRec_content_W ops scale r r' d N hW; rw [hW0] at this; exact this
      have hpo := Record.slBoxRec_W_portsOut (Cat := Cat) ops scale r r' d N (hWL _) (hOW _) hI'.typed hcov'
        (Record.slRf₂_extends_out ops test scale hop) hYA' hlgB
      rw [← hcon] at hpo
      exact htB.faceCoverAt hI'.typed hpo
  · exact htD.faceCoverAt hI'.typed hpD

end Holds

end SymPlGH.Paper.Section14Record
