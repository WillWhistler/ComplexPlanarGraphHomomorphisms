module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsReroot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsHead
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf

/-!
# The runs of the shaded doubled leaf: the head of the row (Lemma 14.39(d))

The row of the runs of the shaded doubled leaf starts at the record with the program of the normal forms
(`Record.slGrow`): the program grows to that of the record `R` after the move (`Record.slR`, `Record.ExtOK`), the two
vertex trees of the bigon are re-rooted (`Record.slRr`, `Record.RerootItems`), and the expressions grow to those of `R`
(`Record.slRrE`, `Record.sameDiagram_grow`). Along the head the runs of the diagram and the cover of the faces stay
(`Record.slHead_links`), and a face of the record is tracked at the start of the row (`Record.slRrE_track`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Head

variable {r R : Record} {d : ℕ}

theorem Record.slRrE_faceContent (f : ℕ) : Record.faceContent (r.slRrE R d) f = Record.faceContent r f := by
  unfold Record.faceContent
  show ((r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), f.2.2)).getD f
    ([], [], 0)).2.2 = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? <;> rfl

theorem Record.slRrE_getD {i : ℕ} (hi : i < r.faces.length) :
    (r.slRrE R d).faces.getD i ([], [], 0) = ((r.faces.getD i ([], [], 0)).1,
      (r.faces.getD i ([], [], 0)).2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))),
      (r.faces.getD i ([], [], 0)).2.2) := by
  show (r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), f.2.2)).getD i _ = _
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

set_option maxHeartbeats 1000000 in
/-- **The head of the row of the runs of the shaded doubled leaf**: from the record with the program of the normal
forms to the record after the re-rooting with the program and the expressions of `R`, keeping the runs of the
diagram; the faces stay covered. -/
theorem Record.slHead_links (hI : RunInv K r) (h : SLShape r d) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (htr : Cat.TransColour) (hG : Record.GrowInv K (r.slGrow d))
    (hP : PlusInv Cat K (r.slGrow d)) (hFC : FaceCover Cat K (r.slGrow d))
    (hRp : ∃ more, R.program = r.slProgram d ++ more) (hRe : ∃ new, R.exprs = r.exprs ++ new)
    (hRB : Backward R.program) (hfl : 0 < r.faces.length) :
    List.IsChain (Record.RunLink Cat K) [r.slGrow d, r.slR R, r.slRr R d, r.slRrE R d] ∧
      FaceCover Cat K (r.slRrE R d) ∧ PlusInv Cat K (r.slRr R d) := by
  obtain ⟨m, hm⟩ := hRp
  obtain ⟨new, hnew⟩ := hRe
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  -- the growth of the program
  have hgrow : Record.ProgGrow (r.slGrow d) (r.slR R) := ⟨⟨m, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K (r.slGrow d) (r.slR R) := ⟨hCat, hNew, hK, hG, hP.covered, hgrow⟩
  have hPR : PlusInv Cat K (r.slR R) := plusInv_extend Cat K hCat hNew hK hG hgrow hP
  have hFR : FaceCover Cat K (r.slR R) := faceCover_extend hCat hNew hK hG hgrow hP hFC
  -- the re-rooting
  have hRI := Record.slRr_rerootItems hI h R
  have hPRr : PlusInv Cat K (r.slRr R d) := plusInv_reroot Cat K hRI hPR
  have hFRr : FaceCover Cat K (r.slRr R d) := faceCover_reroot hRI hFR
  -- the growth of the expressions
  have hErr : r.Extends (r.slRr R d) :=
    ⟨⟨m₀ ++ m, by show R.program = _; rw [hm, hm₀, List.append_assoc]⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTrr : (r.slRr R d).WellTyped K :=
    wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hErr
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hbelow : ∀ e ∈ (r.slRr R d).exprs, e.NodesBelow (r.slRr R d).program.length := fun e he =>
    ENode.nodesBelow_mono (by show r.program.length ≤ R.program.length; rw [hm, hm₀]; simp)
      e (hI.exprsBelow e he)
  have hlt : ∀ f, Record.faceContent (r.slRr R d) f < (r.slRr R d).exprs.length := by
    intro f
    have e : Record.faceContent (r.slRr R d) f = Record.faceContent r f := by
      unfold Record.faceContent
      rw [hRI.face_getD]
      rfl
    rw [e]
    show Record.faceContent r f < r.exprs.length
    by_cases hf : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hf)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact this
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hfl)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]
      show 0 < _; omega
  have hSD : Record.SameDiagram Cat K (r.slRr R d) (r.slRrE R d) :=
    Record.sameDiagram_grow htr hCat hK hRB hTrr hbelow hI.exprBackward hPRr.covered rfl
      (by show R.exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  have hlegs : ∀ f, (r.slRrE R d).exprLegs K (Record.faceContent (r.slRrE R d) f) =
      (r.slRr R d).exprLegs K (Record.faceContent (r.slRr R d) f) := by
    intro f
    have hE2 : (r.slRr R d).Extends (r.slRrE R d) :=
      ⟨⟨[], by rw [List.append_nil]; rfl⟩, ⟨new, by show R.exprs = r.exprs ++ new; exact hnew⟩⟩
    exact exprLegs_extend (K := K) (r := r.slRr R d) (r' := r.slRrE R d) hK hE2 hRB hbelow
      (itemsOn_of_wellTyped hTrr) (Record.faceContent (r.slRr R d) f) (hlt f)
  have hFE : FaceCover Cat K (r.slRrE R d) := hSD.face_cover hlegs hFRr
  exact ⟨.cons_cons (Record.RunLink.extend E) (.cons_cons (Record.RunLink.reroot hRI)
    (.cons_cons (Record.RunLink.same hSD) (.singleton _))), hFE, hPRr⟩

end Head

/-! ## A face at the start of the row -/

section Track

variable {r R : Record} {d : ℕ}

/-- **A face of the record is tracked at the start of the row**, read through the re-rooting. -/
theorem Record.slRrE_track (hI : RunInv K r) (h : SLShape r d) (hK : K.DetachedLocal) (hEr : r.Extends R)
    {i : ℕ} (hi : i < r.faces.length) :
    ∃ ta : List Item, Record.FaceTrack K (r.slRrE R d) i
      ((Record.faceReading (r.faces.getD i ([], [], 0))).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta := by
  set f := r.faces.getD i ([], [], 0) with hf
  have hm : f ∈ r.faces := by rw [hf, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  obtain ⟨its, hl, -⟩ := hI.contentItems f hm
  have hc : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  obtain ⟨src, tgt, hlg, -, ht, hon⟩ := hI.typed f.2.2 hc
  rw [hl] at hlg
  cases hlg
  have hEs : r.Extends (r.slRrE R d) := ⟨hEr.program, hEr.exprs⟩
  obtain ⟨more, hmore⟩ := hEs.program
  have hcontent : Record.faceContent (r.slRrE R d) i = f.2.2 := by
    rw [Record.slRrE_faceContent]; rfl
  refine ⟨its.flatten, ⟨by show i < (r.faces.map _).length; rw [List.length_map]; exact hi, ?_, ?_, ?_, ?_⟩⟩
  · rw [Record.slRrE_getD hi, faceReading_mapItems]
  · rw [hcontent, exprLegs_extend hK hEs hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hc, hl]
  · rw [hmore, itemsWord_append_prog _ _ _ (fun it hit => hon it (by simpa using hit)), ht,
      hI.contentWord f hm, List.flatMap_map]
    refine (List.flatMap_congr fun it hit => ?_).symm
    show (r.slRr R d).itemWord _ = _
    exact Record.slRr_itemWord hI h hEr.program (List.mem_flatMap.mpr ⟨f, hm, (faceReading_mem_iff _ _).mp hit⟩)
  · have hnd := vac_pairs_face hI.keyed hm
    have hlt : ∀ it ∈ Record.faceReading f, it.key < r.sbKeyBound := fun it hit =>
      key_lt_of_allItems' (List.mem_flatMap.mpr ⟨f, hm, (faceReading_mem_iff _ _).mp hit⟩)
    rw [List.map_map]
    refine (hnd.of_map _).map_on fun a ha b hb e => ?_
    exact List.inj_on_of_nodup_map hnd ha hb (relabel_vacPair_inj (hlt a ha) (hlt b hb) e)

end Track

end SymPlGH.Paper.Section14Record
