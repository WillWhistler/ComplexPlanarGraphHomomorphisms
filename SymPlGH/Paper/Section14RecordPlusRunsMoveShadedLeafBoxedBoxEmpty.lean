module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs
public import SymPlGH.Paper.Section14RecordMoveShadedLeafSize

/-!
# The runs of the shaded doubled leaf: the box face with an empty output list (proof of Lemma 14.23)

When the output list of the box of the leaf and the block `V` are empty, the closed tree of the leaf has an empty
contour: the output list reads the dual of the string of the contour after `V`, and the strings of the program of the
normal forms are not empty. So the regroupings and the cups do nothing, the box of the leaf is the bare box of a tree
whose items have no duals, and it has no target items (`slBoxOf_tgt_nil`). The box face reads nothing, and is tracked
and covered (`slBoxRec_trackD_empty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

theorem itemsWord_nil_of_ne {ws : WordProgram} : ∀ {l : List Item}, itemsWord ws l = [] →
    (∀ x ∈ l, x.word ws ≠ []) → l = []
  | [], _, _ => rfl
  | x :: l, h, hne => by
    exfalso
    simp only [itemsWord, List.flatMap_cons, List.append_eq_nil_iff] at h
    exact hne x List.mem_cons_self h.1

theorem itemsString_nil_of_ne {ws : WordProgram} : ∀ {l : List (ℕ × Bool)}, itemsString ws l = [] →
    (∀ x ∈ l, ws.word x.1 ≠ []) → l = []
  | [], _, _ => rfl
  | x :: l, h, hne => by
    exfalso
    simp only [itemsString, List.flatMap_cons, List.append_eq_nil_iff] at h
    have h1 := h.1
    unfold crossWord at h1
    split at h1
    · have := congrArg List.length h1; rw [dualWord_length] at this
      exact hne x List.mem_cons_self (List.length_eq_zero_iff.mp this)
    · exact hne x List.mem_cons_self h1

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The box face with an empty output list and an empty block reads nothing and is tracked and covered** (see the
head of the file). -/
theorem slBoxRec_trackD_empty (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hside : r.graph.slSide d = true)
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
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inr hside)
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
  have hJI : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false → f.2.ritems = [] := by
    intro f hf hf1
    have h1 : stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) = [] := by
      have : r.slCfine d = stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) ++
          dualList (stretchContour (r.slParts d).I) := by
        unfold Record.slCfine; rw [hside, if_pos rfl]
      rw [hC] at this
      exact (List.append_eq_nil_iff.mp this.symm).1
    have h2 : f.2.contour = [] := by
      unfold stretchContour at h1
      exact List.flatMap_eq_nil_iff.mp h1 f (List.mem_filter.mpr ⟨hf, by simp [hf1]⟩)
    have := RTree.ritems_length_contour f.2
    rw [h2] at this
    exact List.length_eq_zero_iff.mp this
  have hIc : stretchContour (r.sbParts d).I = [] := by
    have : r.slCfine d = stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) ++
          dualList (stretchContour (r.slParts d).I) := by
      unfold Record.slCfine; rw [hside, if_pos rfl]
    rw [hC] at this
    have h2 := (List.append_eq_nil_iff.mp this.symm).2
    unfold dualList at h2
    have h3 : stretchContour (r.slParts d).I = [] := by simpa using h2
    exact h3
  have hsI : (r.sbParts d).sI.1 = none := by
    show (stringNode r.program (stretchContour (r.sbParts d).I)).1 = none
    rw [hIc]; rfl
  have hCr : r.slBoxCr d = [] := by
    unfold Record.slBoxCr
    rw [hside, if_pos rfl]
    have hL : r.sbLeftItems d = [] := by
      unfold Record.sbLeftItems
      refine List.flatMap_eq_nil_iff.mpr fun f hf => ?_
      obtain ⟨hf₁, hf₂⟩ := List.mem_filter.mp hf
      exact hJI f hf₁ (by simpa using hf₂)
    have h2 : r.sbSide2b d true = [] := by unfold Record.sbSide2b; rw [hsI]
    rw [hL, h2]; rfl
  have hcon := Record.slBoxRec_content_box ops scale r r' d N
  rw [eB] at hcon
  have hlg : SB.exprLegs K (Record.faceContent SB r.faces.length) = some ([], []) := by rw [hcon]; exact hlb
  refine ⟨[], ⟨by rw [Record.slBoxRec_faces_length]; omega, Record.slBoxRec_reading_box ops scale r r' d N, hlg,
    by rw [hCr, hPS]; rfl, by rw [hCr, hPS]; simp [slNearIts]⟩, ?_⟩
  have hpo := portsOut_nil_of_legs (Cat := Cat) (hWL _) (hOW _) hI'.typed hcov' hlb
  rw [hcon]
  exact hpo

end Holds

end SymPlGH.Paper.Section14Record
