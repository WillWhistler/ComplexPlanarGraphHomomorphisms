module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSideWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedBoxEmpty

/-!
# The runs of the shaded doubled leaf: the box face away from the final digon (proof of Lemma 14.23)

The box face reads the items `C_r` and the near sides of the fresh crossings backwards. Along a nonempty output list
of the box of the leaf it is tracked and reads the ports of its target items by identity leaves, the items `C_r`
reading the strings of the output list on both sides of the leaf (`Record.slBoxRec_Cr_words`). With an empty output
list the strings of the stretches are empty, so `C_r` is empty on both sides of the leaf (`Record.slBoxCr_nil`), and
the box face with an empty block `V` reads nothing (`slBoxRec_trackD_empty_any`). So the box face is tracked and reads
the ports of its target items by identity leaves (`slBoxRec_trackD_nonfinal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The near sides of a stretch with the empty string are empty. -/
theorem sbStretchNear_nil_of_contour : ∀ (ws : WordProgram) (fs : List (Bool × RTree)) (ks : List ℕ),
    stretchContour fs = [] → sbStretchNear fs ks (leftNodes ws fs).1 = []
  | _, [], _, _ => rfl
  | ws, f :: fs, ks, hc => by
    have hc' : f.2.contour = [] ∧ stretchContour fs = [] := by
      simpa [stretchContour] using hc
    by_cases hf : f.1 = true
    · rw [leftNodes_cons_right_sw ws f fs hf]
      simp only [sbStretchNear, hf, ↓reduceIte]
      rw [RTree.ritems_nil_of_contour hc'.1, sbStretchNear_nil_of_contour ws fs ks hc'.2]; rfl
    · have hf' : f.1 = false := by simpa using hf
      rw [leftNodes_cons_left_sw ws f fs hf', hc'.1]
      simp only [sbStretchNear, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      exact sbStretchNear_nil_of_contour ws fs ks.tail hc'.2

/-- The far sides of the crossings of a stretch whose trees of the left side have the empty string are empty. -/
theorem sbStretchFar_nil_of_contour : ∀ (ws : WordProgram) (fs : List (Bool × RTree)) (ks : List ℕ),
    stretchContour (fs.filter fun f => !f.1) = [] → sbStretchFar fs ks (leftNodes ws fs).1 = []
  | _, [], _, _ => rfl
  | ws, f :: fs, ks, hc => by
    by_cases hf : f.1 = true
    · rw [leftNodes_cons_right_sw ws f fs hf]
      simp only [sbStretchFar, hf, ↓reduceIte]
      exact sbStretchFar_nil_of_contour ws fs ks (by simpa [hf] using hc)
    · have hf' : f.1 = false := by simpa using hf
      have hc' : f.2.contour = [] ∧ stretchContour (fs.filter fun f => !f.1) = [] := by
        simpa [stretchContour, hf'] using hc
      rw [leftNodes_cons_left_sw ws f fs hf', hc'.1]
      simp only [sbStretchFar, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      exact sbStretchFar_nil_of_contour ws fs ks.tail hc'.2

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **With an empty output list the items `C_r` are empty**, on both sides of the leaf. -/
theorem slBoxCr_nil (hI : RunInv K r) (h : SLShape r d) (hC : r.slCfine d = []) : r.slBoxCr d = [] := by
  cases hs : r.graph.slSide d
  · have hCf : r.slCfine d = stretchContour (r.sbParts d).I ++
        dualList (stretchContour ((r.sbJI d).filter fun f => !f.1)) := by
      unfold Record.slCfine; rw [hs]; rfl
    rw [hC] at hCf
    have h1 := (List.append_eq_nil_iff.mp hCf.symm)
    have hI0 : stretchContour (r.sbParts d).I = [] := h1.1
    have hL0 : stretchContour ((r.sbJI d).filter fun f => !f.1) = [] := by
      have := h1.2; unfold dualList at this; simpa using this
    obtain ⟨hBI, hokJ, hBJ, hokI, hsL, hJe, hLe⟩ := sl_strings_facts hI h
    have hJlen := slLeftJ_eq (r := r) (d := d) hI
    have hdrop : (r.sbParts d).sL.1.drop (r.slLeftJ d) =
        (leftNodes (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I).1 := by
      rw [hsL, hJlen, List.drop_left]
    have hN : r.slNearI d = [] := by
      unfold slNearI; rw [hdrop]; exact sbStretchNear_nil_of_contour _ _ _ hI0
    have hF : r.slFarL d = [] := by
      unfold slFarL
      have hsL' : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 (r.sbJI d) := rfl
      rw [hsL']; exact sbStretchFar_nil_of_contour _ _ _ hL0
    unfold Record.slBoxCr; rw [hs]
    simp [hN, hF]
  · have hCf : r.slCfine d = stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) ++
        dualList (stretchContour (r.sbParts d).I) := by
      unfold Record.slCfine; rw [hs]; rfl
    rw [hC] at hCf
    have h1 := (List.append_eq_nil_iff.mp hCf.symm)
    have hIc : stretchContour (r.sbParts d).I = [] := by
      have := h1.2; unfold dualList at this; simpa using this
    have hsI : (r.sbParts d).sI.1 = none := by
      show (stringNode r.program (stretchContour (r.sbParts d).I)).1 = none
      rw [hIc]; rfl
    have hL : r.sbLeftItems d = [] := by
      unfold Record.sbLeftItems
      refine List.flatMap_eq_nil_iff.mpr fun f hf => ?_
      obtain ⟨hf₁, hf₂⟩ := List.mem_filter.mp hf
      have h2 : f.2.contour = [] := by
        unfold stretchContour at h1
        exact List.flatMap_eq_nil_iff.mp h1.1 f (List.mem_filter.mpr ⟨hf₁, hf₂⟩)
      exact RTree.ritems_nil_of_contour h2
    have h2 : r.sbSide2b d true = [] := by unfold Record.sbSide2b; rw [hsI]
    unfold Record.slBoxCr; rw [hs]
    simp [hL, h2]

end Record

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The box face with an empty output list and an empty block reads nothing and is tracked and covered**, outside
the final digon or with the tip on the shore `R`. -/
theorem slBoxRec_trackD_empty_any (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hC : r.slCfine d = []) (hV : r.slV d = []) :
    ∃ tD, Record.FaceTrack K (r.slBoxRec ops scale r' d N) r.faces.length
        (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse) tD ∧
      PortsOut Cat (r.slBoxRec ops scale r' d N).program
        (Record.nodeTagged Cat K (r.slBoxRec ops scale r' d N)
          (Record.faceContent (r.slBoxRec ops scale r' d N) r.faces.length))
        (Cat.ports (r.slBoxRec ops scale r' d N).program tD) := by
  set SB := r.slBoxRec ops scale r' d N with hSB
  have hI := hH.1
  have hI' := hH'.1
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA hcase
  obtain ⟨-, -, -, -, -, hit, -, hne, hdw, -⟩ := h.leaf_box laws hBF hN
  obtain ⟨-, hc₀, -, -, hmine⟩ := h.tu₀_facts
  -- the contour of the closed tree of the leaf is empty
  obtain ⟨-, hCs⟩ := Record.sl_cfineString hI d
  rw [hC] at hCs
  have hdrop : (r.slTu₀ d).contour.drop (r.slCntU d) = [] := by
    have h0 : itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d)) = [] := by
      have := congrArg List.length hCs
      rw [dualWord_length] at this
      exact List.length_eq_zero_iff.mp (by simpa [itemsString] using this.symm)
    refine itemsString_nil_of_ne h0 fun z hz => ?_
    exact (sl_prog_ne_on hI d h.on z.1 (hc₀ z (List.mem_of_mem_drop hz))).1
  have hcont : (r.slTu₀ d).contour = [] := by
    have e₀ : (r.slTu₀ d).contour = (r.slTu₀ d).contour.take (r.slCntU d) ++ (r.slTu₀ d).contour.drop (r.slCntU d) :=
      (List.take_append_drop _ _).symm
    have hV' : (r.slTu₀ d).contour.take (r.slCntU d) = [] := hV
    rw [e₀, hV', hdrop]; rfl
  have hcs : (r.slTu₀ d).clearStubs.contour = [] := by
    have := Record.RTree.clearStubs_contour_le_sl (r.slTu₀ d)
    rw [hcont] at this
    exact List.length_eq_zero_iff.mp (by simpa using this)
  have hdead : (r.slTu₀ d).deadCross = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun z hz => ?_
    obtain ⟨b, hb⟩ := RTree.deadCross_contour _ hz
    rw [hcont] at hb; cases hb
  have hcups : ∀ ws, slStubCups ws (r.slTu₀ d) (r.slStubs d) = [] := by
    intro ws
    unfold slStubCups
    simp only [hmine, hdead, List.mergeSort_nil, List.map_nil]
  -- the box is the bare box
  have eB : r.slBoxR ops scale d N =
      slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 := by
    unfold Record.slBoxR
    rw [hV, hC, hcs, hcups]
    simp [slRegroupOut, slRegroup, slCupChain]
  have hext := Record.slBoxR_ext_out ops scale test hop hN
  rw [eB] at hext
  obtain ⟨-, xb, tb, hxb, hlb⟩ := Record.slBoxOf_expAt (Cat := Cat) (K := K) ops scale _ _ N _ (hWL _) (hOW _) hI'.typed
    hcov' hext
  have hdual : ∀ l, (r.slLeafTree d).items = some l → dualItems l = [] := by
    intro l hl
    rw [hit] at hl
    cases hl
    rw [hcs] at hdw
    exact itemsWord_nil_of_ne (by rw [hdw]; rfl) fun z hz => (hne z hz).2
  have htb := slBoxOf_tgt_nil (K := K) ops scale _ _ N _ hdual hext hlb
  subst htb
  -- the box face reads nothing
  have hPS : r.slBoxPs ops scale r' d N = [] := by
    have := Record.slBoxPs_snd ops scale r r' d N
    rw [Record.slNV, hV] at this
    simpa [slRegroupNodes] using this
  have hCr : r.slBoxCr d = [] := Record.slBoxCr_nil hI h.slShape hC
  have hcon := Record.slBoxRec_content_box ops scale r r' d N
  rw [eB] at hcon
  have hlg : SB.exprLegs K (Record.faceContent SB r.faces.length) = some ([], []) := by rw [hcon]; exact hlb
  refine ⟨[], ⟨by rw [Record.slBoxRec_faces_length]; omega, Record.slBoxRec_reading_box ops scale r r' d N, hlg,
    by rw [hCr, hPS]; rfl, by rw [hCr, hPS]; simp [slNearIts]⟩, ?_⟩
  have hpo := portsOut_nil_of_legs (Cat := Cat) (hWL _) (hOW _) hI'.typed hcov' hlb
  rw [hcon]
  exact hpo

/-- **Away from the final digon the box face is tracked and reads the ports of its target items by identity
leaves** (see the head of the file). -/
theorem slBoxRec_trackD_nonfinal (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = false)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup) :
    ∃ tD, Record.FaceTrack K (r.slBoxRec ops scale r' d N) r.faces.length
        (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse) tD ∧
      PortsOut Cat (r.slBoxRec ops scale r' d N).program
        (Record.nodeTagged Cat K (r.slBoxRec ops scale r' d N)
          (Record.faceContent (r.slBoxRec ops scale r' d N) r.faces.length))
        (Cat.ports (r.slBoxRec ops scale r' d N).program tD) := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hSh : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  have hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length := hWE.W_lt
  by_cases hcs : (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse = []
  · have hC : r.slCfine d = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hcs).1
    have hV0 : r.slV d = [] := List.reverse_eq_nil_iff.mp (List.append_eq_nil_iff.mp hcs).2
    exact slBoxRec_trackD_empty_any D Cat K Kt letters decs PM ops test scale hWL hOW laws hBF x r r' d N hH hA hop
      hH' hcov' (.inl hfin) hN hC hV0
  · have hNV := Record.slNV_prog ops scale test hop hN
    have hext := Record.slBoxR_ext_out ops scale test hop hN
    obtain ⟨nm', Dt', _, _, e', st', ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inl hfin)
    obtain ⟨-, hc₀, -, -, -⟩ := h.tu₀_facts
    obtain ⟨m₂, hm₂⟩ := Record.slRf₂_prog_ex ops r d
    have hV : ∀ z ∈ r.slV d, z.1 < (r.slRf₂ ops d).1.program.length := fun z hz => by
      rw [hm₂, List.length_append]; have := hc₀ z (List.mem_of_mem_take hz); omega
    have hCf : ∀ z ∈ r.slCfine d, z.1 < (r.slRf₂ ops d).1.program.length := fun z hz => by
      rw [hm₂, List.length_append]; have := (Record.sl_cfineString hI d).1 z hz; omega
    obtain ⟨-, -, -, Fp⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
      x r r' d hH hA hPG hFCG hop hH' hcov'
    have hRL := sl_prog_sL D K Kt letters decs PM ops test scale x r r' d hH hop
    exact Record.slBoxRec_trackD ops scale r r' d N (hWL _) (hOW _) hI'.typed hcov' hext hNV hV hCf hW Fp.keyed
      (Record.slBoxRec_Cr_words ops scale r' N hI hSh hP hRL) hcs

end Holds

end SymPlGH.Paper.Section14Record
