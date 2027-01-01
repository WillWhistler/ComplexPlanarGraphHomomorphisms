module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSideWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedCommonTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWFace
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWDigon
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFacts

/-!
# The runs of the shaded doubled leaf: the face `W` after the box away from the final digon (proof of Lemma 14.23)

At any valid case of the move the block `S_u B` of `W`, item by item, merges to the entries `V` of the closed tree of
the leaf (`SlAt.slBlockCoarse_of`; for the digon of the leaf at `y` through its reading). Away from the final digon,
after the two rotations `W` reads `S_u B S_h ρ A` and holds the rotated content of `W` (`slRotStage_holds`). After the
box `W` reads the far sides of the fresh crossings, then `S_h M'`, with `M' = ρ 2b⁻` for the leaf at `y` and
`M' = ρ near(J)` for the leaf at `x`. The target items of the rotated content keep their words: `S_u B` merges to the
entries of `V`, which the far sides of the fresh crossings read (`Record.slBoxRec_far_string`); the items of `S_h` and
`ρ` are old items of trees kept by the box (`Record.slBox_sideAgree`); and `A` reads what the end of `M'` reads
(`Record.slBoxRec_A_words`). So `W` is tracked after the box (`slBoxRec_trackW_nonfinal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The block `S_u B` of `W` merges to the entries `V` of the closed tree of the leaf**, at every valid case. -/
theorem slBlockCoarse_of (h : SlAt Kt K letters decs PM r d nm e st ds c y k) : r.SLBlockCoarse d := by
  have hs := h.stageInv
  have ha : Applies r .shadedLeaf (e y).val := by rw [h.dart]; exact h.applies
  rw [← h.dart]
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lxo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | ly pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lyo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lyd pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, -, hmem, -⟩ :=
      sl_W_core_digon h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.toBL dat.piece
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))

end SlAt

theorem take_two_less_sl {α : Type} (a : α) (M : List α) (x y : α) :
    (a :: M ++ [x, y]).take ((a :: M ++ [x, y]).length - 2) = a :: M := by
  simp

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- The program of the record after the move extends the program of the strings of the trees of the left side. -/
theorem sl_prog_sL (x : Input D) (r r' : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (hop : shadedLeafOpAt ops test scale r d = some r') :
    ∃ more, r'.program = (r.sbParts d).sL.2 ++ more := by
  have hI := hH.1
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  obtain ⟨-, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  exact ⟨mL ++ mh ++ mp ++ m₂, by
    show r'.program = _
    rw [show r'.program = r.slProgram d ++ m₂ from hm₂, hmp, hmh, hmL]; simp only [List.append_assoc]⟩

/-- **Away from the final digon `W` is tracked after the box** (see the head of the file): the rotated content of
`W` has target items with the words of the far sides of the fresh crossings, then of `S_h M'`. -/
theorem slBoxRec_trackW_nonfinal (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = false)
    (hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup)
    (hNV : ∃ more, r'.program = (r.slNV ops scale d N).2 ++ more)
    (hVB : ∀ x ∈ r.slV d, x.1 < (r.slBoxR ops scale d N).1.program.length) :
    ∃ tB, Record.FaceTrack K (r.slBoxRec ops scale r' d N) (Section14Record.faceOf r (r.graph.L d))
      (slFarIts (r.slBoxPs ops scale r' d N) ++ (r.slBoxSg d ++ r.slBoxM d)) tB ∧
      (r'.exprLegs K (r.slRf₂ ops d).2.node = some ([], tB)) := by
  set SB := r.slBoxRec ops scale r' d N with hSB
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hSh : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  have hFS := slFaceShape_of_denotes hde hu hI hA hfin
  have hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length := hWE.W_lt
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := hA.1
  have hRLd : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact hA.2.1
  -- the face `W` after the rotations
  obtain ⟨s₂, F₂, hsh₂, hfl₂, hrd₂, hcon₂, -, -⟩ := slRotStage_holds D Cat K Kt letters decs PM ops test scale hCat hNew
    hK htr hF hWL hOW x r r' d hH hA hPG hFCG hop hH' hcov'
  have hs₂p : s₂.program = r'.program := by rw [hsh₂]; rfl
  have hs₂e : s₂.exprs = r'.exprs := by rw [hsh₂]; rfl
  have hs₂t : s₂.rtrees = (r.slRr r' d).rtrees := by rw [hsh₂]; rfl
  have hs₂tr : s₂.trees = (r.slRr r' d).trees := hs₂t
  obtain ⟨t, hlt, hwt⟩ := F₂.words _ (by rw [hfl₂]; exact hW)
  rw [hcon₂] at hlt
  rw [hrd₂] at hwt
  have hlt' : r'.exprLegs K (r.slRf₂ ops d).2.node = some ([], t) := by
    rw [← hlt]; unfold Record.exprLegs; rw [hs₂p, hs₂e]
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  have hRr : ∃ more, r'.program = r.program ++ more :=
    (slExt_trans (slExt_trans (program_extends' r (r.slProgram d) (Record.slProgram_extends hI d)) hE₀₂) hR₂).program
  have hRs : ∃ more, r'.program = r.slProgram d ++ more := (slExt_trans hE₀₂ hR₂).program
  have hs₂iw : ∀ it ∈ r.allItems, s₂.itemWord (rl it) = r.itemWord it := by
    intro it hit
    have e' : s₂.itemWord (rl it) = (r.slRr r' d).itemWord (rl it) := by
      rw [Record.itemWord_eq, Record.itemWord_eq, hs₂t, hs₂p]; rfl
    rw [e']
    exact Record.slRr_itemWord hI hSh hRr hit
  -- the items of `W`
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hMsMem : ∀ it, it ∈ r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d → it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    have : it ∈ Ms ++ r.slY₀ d := by rw [hMs]; exact hit
    simp only [List.mem_append] at this ⊢; tauto
  have hAMem : ∀ it ∈ r.slA d, it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    simp only [List.mem_append]; tauto
  -- the block `S_u B` and the far sides of the fresh crossings
  obtain ⟨nm', Dt', _, _, e', st', ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inl hfin)
  obtain ⟨-, hc₀, -, -, -⟩ := h.tu₀_facts
  have hcoarse := SlAt.slBlockCoarse_of h
  have hE1 : (r.slSegU d ++ r.slBs d).flatMap r.itemWord = itemsString r'.program (r.slV d) := by
    obtain ⟨B, hB₁, hB₂⟩ := hcoarse
    have key := congrArg List.flatten hB₁
    rw [List.flatten_flatten, hB₂] at key
    rw [List.flatMap_def, List.map_congr_left (g := fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
      (r.slItemFlag it).2) ?_, ← key]
    · unfold itemsString
      rw [List.flatMap_def]
      congr 1
      refine List.map_congr_left fun z hz => ?_
      exact (crossWord_ext_sl hRs (hc₀ z (List.mem_of_mem_take hz)) _).symm
    · intro it hit
      have hit' : it ∈ r.allItems := hMsMem it (by simp only [List.mem_append] at hit ⊢; tauto)
      rw [itemWord_eq_flag, slItemFlag_fst]
      exact (crossWord_ext_sl (Record.slProgram_extends hI d) (Record.item_node_lt hI hit') _).symm
  -- the white corner of the hub and the rest `ρ`: old items of trees kept by the box
  have hsplit := Record.sl_W_split hI hFS hRR hdc
  have hSegR_S : ∀ it ∈ r.slSegR d, it ∈ r.slS d := fun it hit =>
    Record.mem_slS_W (r := r) (d := d) hW List.mem_cons_self (List.mem_append_right _ hit)
  have hRho_S : ∀ it ∈ r.slRho d, it ∈ r.slS d := by
    intro it hit
    unfold Record.slRho at hit
    rw [hsplit, take_two_less_sl] at hit
    obtain ⟨en, hen, hi⟩ := List.mem_flatten.mp hit
    rcases List.mem_cons.mp (List.mem_reverse.mp hen) with rfl | hen'
    · exact Record.mem_slS_W (r := r) (d := d) hW List.mem_cons_self
        (List.mem_append_left _ (List.mem_append_left _ hi))
    · exact Record.mem_slS_W (r := r) (d := d) hW (List.mem_cons_of_mem _ hen') hi
  have hkeep : ∀ it, it ∈ r.slSegR d ∨ it ∈ r.slRho d → SB.itemWord (rl it) = r.itemWord it := by
    intro it hit
    have hS : it ∈ r.slS d := by rcases hit with h1 | h1; exact hSegR_S it h1; exact hRho_S it h1
    have hall : it ∈ r.allItems := hMsMem it (by simp only [List.mem_append]; tauto)
    rw [(Record.slBox_sideAgree ops scale hde hu hI hA hfin r' N hs₂tr hs₂p hP hS hall).2, hs₂iw it hall]
  have hE2 : (r.slBoxSg d).flatMap SB.itemWord = (r.slSegR d).flatMap r.itemWord := by
    unfold Record.slBoxSg
    rw [flatMap_map_sl]
    exact List.flatMap_congr fun it hit => hkeep it (.inl hit)
  have hE3 : ((r.slRho d).map rl).flatMap SB.itemWord = (r.slRho d).flatMap r.itemWord := by
    rw [flatMap_map_sl]
    exact List.flatMap_congr fun it hit => hkeep it (.inr hit)
  -- the stretch `A` and the end of `M'`
  have hRL := sl_prog_sL D K Kt letters decs PM ops test scale x r r' d hH hop
  have hE4 := Record.slBoxRec_A_words ops scale r' N hI hSh hP hRL hRLd hFF
  have hkl := Record.slLeftKeys_length (r := r) (d := d) hI hSh
  have hX2 : (if r.graph.slSide d then r.sbSide2b d false else r.slNearJ d).map rl =
      (if r.graph.slSide d then r.sbSide2b d false else r.slNearJ d) := by
    refine Record.map_slRl_id fun it hit => ?_
    cases hs : r.graph.slSide d <;> rw [hs] at hit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hit
    · exact Record.slNear_id hI hSh (fun f hf => List.mem_append_left _ hf) (Record.slLeftKeys_ge hI hSh) hkl it hit
    · exact Record.slSide2b_id hI hSh false it hit
  have hM : r.slBoxM d = (r.slRho d).map rl ++ (if r.graph.slSide d then r.sbSide2b d false else r.slNearJ d) := by
    unfold Record.slBoxM
    rw [List.map_append]
    congr 1
  -- the words of the rotated content
  have hwt' : itemsWord r'.program t =
      ((r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d ++ r.slA d).flatMap r.itemWord := by
    rw [← hs₂p, hwt, flatMap_map_sl]
    refine List.flatMap_congr fun it hit => hs₂iw it ?_
    simp only [List.mem_append] at hit
    rcases hit with (((h1 | h1) | h1) | h1) | h1
    · exact hMsMem it (by simp [h1])
    · exact hMsMem it (by simp [h1])
    · exact hMsMem it (by simp [h1])
    · exact hMsMem it (by simp [h1])
    · exact hAMem it h1
  obtain ⟨-, -, -, Fp⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW x r r' d
    hH hA hPG hFCG hop hH' hcov'
  have hnd := Record.slBox_nd ops scale r r' d N hW Fp.keyed
  rw [List.map_append] at hnd
  refine ⟨t, ⟨by rw [Record.slBoxRec_faces_length]; omega, Record.slBoxRec_reading_W ops scale r r' d N hW, ?_, ?_,
    (List.nodup_append.mp hnd).1⟩, hlt'⟩
  · rw [Record.slBoxRec_content_W ops scale r r' d N hW]; exact hlt'
  · show itemsWord r'.program t = _
    rw [hwt', hM]
    simp only [List.flatMap_append]
    have hE1' : (r.slSegU d).flatMap r.itemWord ++ (r.slBs d).flatMap r.itemWord = itemsString r'.program (r.slV d) := by
      rw [← List.flatMap_append]; exact hE1
    rw [hE1', Record.slBoxRec_far_string ops scale r r' d N hVB hNV, hE2, hE3, ← hE4]
    simp only [List.append_assoc]

end Holds

end SymPlGH.Paper.Section14Record
