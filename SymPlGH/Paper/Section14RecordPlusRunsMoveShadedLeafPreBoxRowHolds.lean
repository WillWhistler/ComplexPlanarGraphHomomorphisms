module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAssembly
public import SymPlGH.Paper.Section14RecordPlusRunsMoveProgramPrefix

/-!
# The runs of the shaded doubled leaf: the row up to the record before the box, at a record of the run (proof of
Lemma 14.23, Lemma 14.39(d))

At a record of the run where the shaded doubled leaf applies at the dart where it is read, from the record of the
start of the row with the expressions of the record after the move and of the cups, the row of operations leads to the
record before the box (`slPreBoxRow_holds`), and the record before the box has the facts of the row
(`Record.slPreBox_wrapFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

theorem sbItemsLen_map_relabel (ws : WordProgram) (B : ℕ) (N : List ℕ) (l : List RItem) :
    sbItemsLen ws (l.map (relabel B N)) = sbItemsLen ws l := by
  unfold sbItemsLen
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun it _ => by simp [relabel_node]

theorem sbItemsLen_app (ws : WordProgram) (a b : List RItem) :
    sbItemsLen ws (a ++ b) = sbItemsLen ws a + sbItemsLen ws b := by
  simp [sbItemsLen]

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The row up to the record before the box, with the facts of the row there**, at a record of the run. -/
theorem slPreBox_row_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slRrE (r.slCupR ops r' d) d :: rs) ∧
      rs.getLastD (r.slRrE (r.slCupR ops r' d) d) = r.slPreBox ops r' d ∧
      Record.WrapFacts Cat K (r.slPreBox ops r' d) := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := hA.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact hA.2.1
  obtain ⟨hsF, hsT⟩ := Record.sl_stretch_sides (r := r) (d := d) hRL hFF
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hMsMem : ∀ it, it ∈ r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d → it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    have : it ∈ Ms ++ r.slY₀ d := by rw [hMs]; exact hit
    simp only [List.mem_append] at this ⊢; tauto
  have hBA : ∀ it ∈ r.slBs d ++ r.slA d, it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    rcases List.mem_append.mp hit with hit | hit
    · have : it ∈ Ms ++ r.slY₀ d := by rw [hMs]; simp [hit]
      simp only [List.mem_append] at this ⊢; tauto
    · simp [hit]
  have hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems := by
    intro it hit
    apply hBA
    have e : stretchItemsOf (r.sbJI d) = stretchItemsOf (r.sbParts d).J ++ stretchItemsOf (r.sbParts d).I := by
      simp [stretchItemsOf, List.flatMap_append]
    rw [e] at hit
    cases hs : r.graph.slSide d
    · obtain ⟨e1, e2⟩ := hsF hs; rw [e1, e2]; simp only [List.mem_append] at hit ⊢; tauto
    · obtain ⟨e1, e2⟩ := hsT hs; rw [e1, e2]; simp only [List.mem_append] at hit ⊢; tauto
  -- the record after the move
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hPE : Cat.ProgExt r.program (r.slProgram d) := by
    rw [hms]; exact ⟨hCat _ ms hI.backward, ⟨ms, rfl⟩, hI.backward⟩
  have hcovr : Record.Covered Cat K r := fun e he =>
    PlusCatalogue.nodeCovered_prefix Cat hPE K hK e (hI.exprsBelow e he) (hPG.covered e he)
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  obtain ⟨-, -, -, ⟨mLL, hmLL⟩⟩ := Record.sb_sLL_spec hI d
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hRpL : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more :=
    ⟨mLL ++ mh ++ mp ++ m₂, by
      rw [hm₂]; show (r.slProgram d) ++ m₂ = _; rw [hmp, hmh, hmLL]; simp⟩
  -- the cuts of the target items
  obtain ⟨T₁, T₂, hlT, hT₁, hT₂, htin⟩ := Record.slRf₂_cut ops hK hI hWE hI'.typed hI'.wordsNonempty hR₂
  have hfwd := Record.sbIPieces_letters (r := r) (d := d) hI (ws := r'.program)
    (by obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d; obtain ⟨m, hm⟩ := hRpL; exact ⟨mI ++ m, by rw [hm, hmI]; simp⟩)
  have hdual : (itemsWord r'.program (dualRevItems (r.sbIPieces d))).length =
      (itemsWord r'.program (fwdItems (r.sbIPieces d))).length := by
    rw [itemsWord_dualRevItems', dualWord_length]
  have hside : ∀ c, sbItemsLen r'.program (r.sbSide2b d c) = sbItemsLen r'.program (stretchItemsOf (r.sbParts d).I) := by
    intro c
    unfold Record.sbSide2b
    cases hsI : (r.sbParts d).sI.1 with
    | none =>
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have := length_stretchItemsOf (r.sbParts d).I
      rw [hc] at this
      rw [List.length_eq_zero_iff.mp this]
    | some p =>
      simp only [sbItemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Record.sI_word_letters hI
        (by obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d; obtain ⟨m, hm⟩ := hRpL; exact ⟨mI ++ m, by rw [hm, hmI]; simp⟩) hsI
  obtain ⟨hfold, hsideF, hfarF, hnearF, hnot, hsideK⟩ := Record.slFlip_blocks hI h hJI
  -- the pieces
  have hpcs : ∀ q ∈ r.sbIPieces d, q < (r.sbParts d).sI.2.length := by
    intro q hq
    have hlb : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
    have hF2 := pushAllPieces_forall₂ hI.backward _ hlb (ws' := (r.sbParts d).sI.2) ⟨[], by rw [List.append_nil]; rfl⟩
    rw [Record.sbIPieces_eq] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact (List.forall₂_iff_get.mp hF2).2 i hi (by rw [← (List.forall₂_iff_get.mp hF2).1]; exact hi) |>.1
  have hpcsL : ∀ q ∈ r.sbLeftPieces d, q < (r.sbParts d).sL.2.length := by
    intro q hq
    obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
    have hbL : ∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
        x.1 < (r.sbParts d).sI.2.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      have := RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_filter.mp hf).1).1 x hx
      rw [e₁, List.length_append]; omega
    have hF2 := leftPieces_forall₂ _ hB₁ hbL (ws' := (r.sbParts d).sL.2) ⟨[], by rw [List.append_nil]; rfl⟩
    rw [Record.sbLeftPieces_eq] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact (List.forall₂_iff_get.mp hF2).2 i hi (by rw [← (List.forall₂_iff_get.mp hF2).1]; exact hi) |>.1
  -- the cover of the faces at the start of the row
  have hRp : ∃ more, (r.slCupR ops r' d).program = r.slProgram d ++ more := ⟨_, hm₂⟩
  have hRe : ∃ new, (r.slCupR ops r' d).exprs = r.exprs ++ new := by
    obtain ⟨n₂, hn₂⟩ := (slExt_trans hE₀₂ hR₂).exprs
    obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
      ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
    exact ⟨n₂ ++ n₃, by show (r.slCupExprs ops r' d).1 = _; rw [hn₃, hn₂, List.append_assoc]; rfl⟩
  obtain ⟨-, hFC₀, -⟩ := Record.slHead_links (Cat := Cat) hI h hCat hNew hK htr (Record.slGrow_growInv hK hI hon d)
    hPG hFCG hRp hRe hI'.backward (lt_of_le_of_lt (Nat.zero_le _) hWE.W_lt)
  -- the two sides
  cases hs : r.graph.slSide d
  · obtain ⟨eB, eA⟩ := hsF hs
    have hpos : r.slPosI r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d) ∧
        r.slPosL r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d) := by
      simp [Record.slPosI, Record.slPosL, hs]
    refine Record.slPreBox_row_core ops (Cat := Cat) hCat hNew hK hF hWL hOW hI h hWE hJI hcovr hI' hcov' hR₂ hRpL hFC₀
      (loI := false) (loL := true) (Pre := (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (Mid := (r.slSegR d ++ r.slRho d ++ r.slA d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (Post := [])
      (Q₁ := (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
      (Q₂ := (r.slSegR d ++ r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (Q₃ := r.sbSide2b d false)
      (AI := T₁ ++ T₂) (BI := []) (AL := T₁)
      (BL := T₂ ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d))
      ?_ ?_ (by simpa using hlT) ?_ ?_ (by simp) ?_ ?_ (by simpa using htin) hpcs hpcsL ?_ ?_
    · rw [eB]; simp [cupInOld]
    · rw [eA]
      unfold cupInNewOpt
      cases hsI : (r.sbParts d).sI.1 with
      | none =>
        have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
        have hI0 : stretchItemsOf (r.sbParts d).I = [] := by
          have := length_stretchItemsOf (r.sbParts d).I
          rw [hc] at this; exact List.length_eq_zero_iff.mp this
        have hs0 : ∀ c, r.sbSide2b d c = [] := fun c => by unfold Record.sbSide2b; rw [hsI]
        have hI0' : (r.sbParts d).I.flatMap (fun f => f.2.ritems) = [] := hI0
        simp [cupInOld, slLeftRead, hI0', hs0, stretchItemsOf, List.flatMap_append]
      | some p =>
        have hs1 : ∀ c, r.sbSide2b d c = [⟨2 * r.sbKeyBound, some c, p⟩] := fun c => by
          unfold Record.sbSide2b; rw [hsI]
        simp [cupInNew, slLeftRead, hs1, stretchItemsOf, List.flatMap_append]
    · rw [itemsWord_append_cc, List.length_append, hT₁, hT₂, hpos.1]
      simp only [sbItemsLen_app]; omega
    · rw [itemsWord_append_cc, List.length_append, hT₁, hT₂]
      simp only [cupInSite, Bool.false_eq_true, ↓reduceIte, sbItemsLen_app, sbItemsLen_map_relabel, List.map_append,
        eB]
      all_goals omega
    · rw [hT₁, hpos.2]
    · rw [hT₁]
      simp only [slLeftSite, ↓reduceIte, sbItemsLen_app, sbItemsLen_map_relabel, hside, eB]
      simp [sbItemsLen]
    · rw [Record.slPreRead_x r d hs]
      simp only [Record.slPreP, Record.slPreQ, List.map_append, slLeftRead, ↓reduceIte, List.append_nil]
      rw [hsideF, hsideF, hfarF, hnearF]
      have hU : ((r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hSR : ((r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hRho : ((r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hLI : ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hJI it (by
          unfold Record.sbLeftItems at hit
          obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hit
          exact List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hg'⟩))
      rw [hU, hSR, hRho, hLI]
      simp
    · intro it hit hk
      simp only [List.mem_append] at hit
      rcases hit with ((hit | hit) | hit) | hit
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp [hi₀])) hk
      · simp [hit]
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp only [List.mem_append] at hi₀ ⊢; tauto)) hk
      · simp [hit]
  · obtain ⟨eB, eA⟩ := hsT hs
    have hpos : r.slPosI r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d) ∧
        r.slPosL r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d) +
          2 * sbItemsLen r'.program (r.slA d) := by
      simp [Record.slPosI, Record.slPosL, hs]
    refine Record.slPreBox_row_core ops (Cat := Cat) hCat hNew hK hF hWL hOW hI h hWE hJI hcovr hI' hcov' hR₂ hRpL hFC₀
      (loI := true) (loL := false) (Pre := (r.slSegU d ++ r.slBs d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (Mid := (r.slSegR d ++ r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (Post := [])
      (Q₁ := (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (Q₂ := r.sbSide2b d false ++ (r.slSegR d ++ r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        r.sbSide2b d true) (Q₃ := [])
      (AI := T₁) (BI := T₂) (AL := T₁ ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ T₂) (BL := [])
      ?_ ?_ hlT ?_ ?_ (by simp) ?_ ?_ htin hpcs hpcsL ?_ ?_
    · rw [eA]; simp [cupInOld]
    · rw [eB]
      unfold cupInNewOpt
      cases hsI : (r.sbParts d).sI.1 with
      | none =>
        have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
        have hI0 : stretchItemsOf (r.sbParts d).I = [] := by
          have := length_stretchItemsOf (r.sbParts d).I
          rw [hc] at this; exact List.length_eq_zero_iff.mp this
        have hs0 : ∀ c, r.sbSide2b d c = [] := fun c => by unfold Record.sbSide2b; rw [hsI]
        have hI0' : (r.sbParts d).I.flatMap (fun f => f.2.ritems) = [] := hI0
        simp [cupInOld, slLeftRead, hI0', hs0, stretchItemsOf, List.flatMap_append]
      | some p =>
        have hs1 : ∀ c, r.sbSide2b d c = [⟨2 * r.sbKeyBound, some c, p⟩] := fun c => by
          unfold Record.sbSide2b; rw [hsI]
        simp [cupInNew, slLeftRead, hs1, stretchItemsOf, List.flatMap_append]
    · rw [hT₁, hpos.1]
    · rw [hT₁]; simp only [cupInSite, ↓reduceIte, sbItemsLen_map_relabel]
    · simp only [itemsWord_append_cc, List.length_append]
      rw [hT₁, hT₂, hdual, hfwd, hpos.2, ← eA]
      simp only [sbItemsLen_app]; omega
    · simp only [itemsWord_append_cc, List.length_append]
      rw [hT₁, hT₂, hdual, hfwd]
      simp only [slLeftSite, Bool.false_eq_true, ↓reduceIte, sbItemsLen_app, sbItemsLen_map_relabel, hside,
        List.append_nil, stretchItemsOf, List.flatMap_append, List.map_append]
      rw [show (r.sbParts d).J.flatMap (fun f => f.2.ritems) = stretchItemsOf (r.sbParts d).J from rfl,
        show (r.sbParts d).I.flatMap (fun f => f.2.ritems) = stretchItemsOf (r.sbParts d).I from rfl, ← eB, ← eA]
      simp only [sbItemsLen_app] at *; omega
    · rw [Record.slPreRead_y r d hs]
      simp only [Record.slPreP, Record.slPreQ, List.map_append, slLeftRead, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      rw [hsideF, hsideF, hfarF, hnearF]
      have hU : ((r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hSR : ((r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hRho : ((r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hLI : ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hJI it (by
          unfold Record.sbLeftItems at hit
          obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hit
          exact List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hg'⟩))
      rw [hU, hSR, hRho, hLI]
      simp
    · intro it hit hk
      simp only [List.mem_append, List.not_mem_nil, or_false] at hit
      rcases hit with hit | ((hit | hit) | hit)
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp [hi₀])) hk
      · simp [hit]
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp only [List.mem_append] at hi₀ ⊢; tauto)) hk
      · simp [hit]

/-- **The row up to the record before the box** (the statement `SLPreBoxRow`). -/
theorem slPreBoxRow_holds : SLPreBoxRow D Cat K Kt letters decs PM ops test scale := by
  intro hCat hNew hK htr hF hWL hOW x r r' d hH hA _ hPG hFCG hop hH' hcov'
  obtain ⟨rs, hch, hl, -⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  exact ⟨rs, hch, hl⟩

end Holds

end SymPlGH.Paper.Section14Record
