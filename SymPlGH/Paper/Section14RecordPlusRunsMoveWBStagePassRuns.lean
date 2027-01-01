module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassLeaves
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassFlip
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# A pass by a new crossing keeps the runs of the diagram and the cover of the faces (Theorem 14.10, Lemma 14.23)

The grown record has the facts of the row (`passGrown_wrapFacts`), and the record of the placed cup of the pass has
the hypotheses of a placed cup with its crossing (`passGrown_cupWrapHyps`), the nodes written for the string of the
pieces counting as new. So the runs of the diagram and the cover of the faces go from the record before the pass to
the record of the placed cup (`Record.cupWrap_link`, `Record.cupWrap_facts`) and on to the record after the pass
(`passTail`, `passRec_runsCover_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- The nodes written for the string of the pieces count as new. -/
def passDelay (r : Record) (k : ℕ) (q : ℕ) : ℕ :=
  if r.program.length ≤ q then (r.passGrown k).program.length else 0

theorem passDelay_old {q : ℕ} (h : q + passDelay r k q < (r.passGrown k).program.length) : q < r.program.length := by
  unfold passDelay at h; split at h <;> omega

theorem passDelay_new {q : ℕ} (h : (r.passGrown k).program.length ≤ q + passDelay r k q)
    (hq : q < (r.passGrown k).program.length) : r.program.length ≤ q := by
  unfold passDelay at h; split at h
  · assumption
  · omega

theorem passDelay_of_old {q : ℕ} (h : q < r.program.length) (hle : r.program.length ≤ (r.passGrown k).program.length) :
    q + passDelay r k q < (r.passGrown k).program.length := by
  unfold passDelay; rw [if_neg (by omega)]; omega

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

theorem passGrown_wellTyped (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hK : K.DetachedLocal) :
    (r.passGrown k).WellTyped K :=
  fun i hi => passRec_wellTyped hS hs hform hK i hi

/-- **The grown record has the facts of the row.** -/
theorem passGrown_wrapFacts (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hSP : StageInv K letters (r.passRec k)) (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.WrapFacts Cat K (r.passGrown k) := by
  obtain ⟨-, hFg, hCg⟩ := passGrown_head htr hCat hNew hK hS hs hSP hP
  have hle := passGrown_lenLe hS hs hf
  refine
    { backward := passGrown_backward hS hs hf
      exprsBelow := passRec_exprsBelow hS hs
      typed := passGrown_wellTyped hS hs hf hform hK
      covered := hCg
      words := fun f hf' => ?_
      keyed := passGrown_keyed hS hs
      crossLt := fun κ p h => lt_of_lt_of_le (Record.ProgGrow.crossNode hS.growInv
        (⟨⟨[], (List.append_nil _).symm⟩, rfl, rfl, rfl, rfl, rfl⟩ : Record.ProgGrow r r) h) hle
      readLt := fun κ p d h => lt_of_lt_of_le (Record.ProgGrow.readNode hS.growInv
        (⟨⟨[], (List.append_nil _).symm⟩, rfl, rfl, rfl, rfl, rfl⟩ : Record.ProgGrow r r) h) hle
      cover := hFg }
  have hf'' : f < r.faces.length := hf'
  have hmem : r.faces[f]'hf'' ∈ r.faces := List.getElem_mem hf''
  obtain ⟨its, hl, -⟩ := hS.contentItems _ hmem
  have hc : (r.faces[f]'hf'').2.2 < r.exprs.length := lt_of_exprLegs_some hl
  obtain ⟨src', tgt', he, -, hw, hon⟩ := hS.typed _ hc
  rw [hl] at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨⟨more, hm⟩, hE⟩ := passRec_extends hS hs
  have hct : Record.faceContent (r.passGrown k) f = (r.faces[f]'hf'').2.2 := by
    show (r.faces.getD f ([], [], 0)).2.2 = _
    rw [List.getD_eq_getElem _ _ hf'']
  refine ⟨its.flatten, ?_, ?_⟩
  · rw [hct, exprLegs_congr (s := r.passRec k) (V := r.passGrown k) rfl rfl,
      exprLegs_extend hK (passRec_extends hS hs) hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc, hl]
  · rw [passGrown_program, hm, itemsWord_append_prog _ _ _ (fun it hit => hon it (List.mem_append_right _ hit)), hw,
      hS.contentWord _ hmem, ← List.getD_eq_getElem _ _ hf'']
    exact List.flatMap_congr fun it hit =>
      (passGrown_itemWord hS hs (faceReading_mem_allItems (t := r) (f := f) hit)).symm


/-- **The data of the placed cup of a pass by a new crossing**: the readings, the hypotheses of a placed cup with its
crossing at the grown record, the facts of the row, and the items and words of the top of the chain of cups. -/
theorem passWrap_data (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hWL : Cat.WordsListed (r.passRec k).program) (hOW : Cat.OldWords (r.passRec k).program)
    (hSP : StageInv K letters (r.passRec k)) (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)
    (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    ∃ (fa fW : ℕ) (Pre Rest Pw Qw : List RItem) (sp : List Item × List Item) (hfa : fa < r.faces.length),
      r.PassReadings k fa fW (Pre ++ r.passMoved k ++ [⟨r.passKey k, some false, r.passNode k⟩] ++ Rest)
        (Pw ++ [⟨r.passKey k, some true, r.passNode k⟩] ++ Qw)
        (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) ∧
      k ∈ (r.faces[fa]).1 ∧
      Record.CupWrapHyps Cat K (r.passGrown k) fa fW Pre Rest Pw (r.passMoved k) Qw
        (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) (r.passKey k) (r.passNode k) sp (r.passPn k)
        (passDelay r k) ∧
      Record.WrapFacts Cat K (r.passGrown k) ∧
      (r.passGrown k).exprLegs K (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) =
        some ([], sp.1 ++ fwdItems (r.passPn k) ++ dualRevItems (r.passPn k) ++ sp.2) ∧
      itemsWord (r.passGrown k).program sp.1 = Pre.flatMap (r.passGrown k).itemWord ∧
      itemsWord (r.passGrown k).program sp.2 = Rest.flatMap (r.passGrown k).itemWord ∧
      itemsWord (r.passGrown k).program (fwdItems (r.passPn k)) = (r.passMoved k).flatMap (r.passGrown k).itemWord ∧
      splitItems (r.passGrown k).program (r.passPos k) (sp.1 ++ sp.2) = some sp := by
  obtain ⟨fa, fW, Pre, Rest, Pw, Qw, hfa, hfW, hk, haW, hrA, hrW, hpos, H⟩ := passReadings_of hS hs hf hkW
  obtain ⟨hRg, hFg, hCg⟩ := passGrown_head htr hCat hNew hK hS hs hSP hP
  have hT := passGrown_wellTyped hS hs hf hform hK
  obtain ⟨sp, hlegs, htag, hA, hs1, hs2, htop, hspl⟩ :=
    passGrown_top hK hS hs hform hWL hOW hCg hT hfa hk hrA hpos
  have F := passGrown_wrapFacts hS hs hf htr hCat hNew hK hSP hform hP
  have hle := passGrown_lenLe hS hs hf
  obtain ⟨hcrK, hrdK, hitK, hinvK⟩ := passGrown_freshKey hS hs hf
  have hYlt : r.passNode k < (r.passGrown k).program.length := by
    rw [passGrown_program, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.2.1
  -- the target items of the content are old items
  have hmem : r.faces[fa] ∈ r.faces := List.getElem_mem hfa
  obtain ⟨its, hl, -⟩ := hS.contentItems _ hmem
  have hc : (r.faces[fa]).2.2 < r.exprs.length := lt_of_exprLegs_some hl
  obtain ⟨src', tgt', he, -, -, hon⟩ := hS.typed _ hc
  have hsp_old : ∀ it ∈ sp.1 ++ sp.2, it.InProgram r.program := by
    intro it hit
    have hl' := hlegs
    have hct : Record.faceContent (r.passGrown k) fa = (r.faces[fa]).2.2 := by
      show (r.faces.getD fa ([], [], 0)).2.2 = _
      rw [List.getD_eq_getElem _ _ hfa]
    rw [hct, exprLegs_congr (s := r.passRec k) (V := r.passGrown k) rfl rfl,
      exprLegs_extend hK (passRec_extends hS hs) hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc,
      he] at hl'
    simp only [Option.some.injEq, Prod.mk.injEq] at hl'
    rw [← hl'.2] at hit
    exact hon it (List.mem_append_right _ hit)
  have hpnw : itemsWord (r.passGrown k).program (fwdItems (r.passPn k)) =
      (r.passMoved k).flatMap (r.passGrown k).itemWord := by
    rw [itemsWord_fwdItems', passGrown_program, passRec_program hs.fz_ne, passPn_words hS hs,
      ← passY_word hS hs hf]
    obtain ⟨-, -, -, hYw, -⟩ := passWy_facts hS hs
    rw [passGrown_program_fresh hS hs hf, passNode_fresh hS hs hf]
    show _ = (r.passWy k).1.word (r.passWy k).2
    rw [hYw, flatten_map_pieceWord]
  have hshared' : ∀ q < (r.passGrown k).program.length,
      (Record.SharedLeaf K ((r.passGrown k).cupWrap fa fW
        (Pre ++ r.passMoved k ++ [⟨r.passKey k, some false, r.passNode k⟩] ++ Rest)
        (Pw ++ [⟨r.passKey k, some true, r.passNode k⟩] ++ Qw)
        (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) (r.passKey k) (r.passNode k)) q ↔
        Record.SharedLeaf K (r.passGrown k) q) := by
    intro q hq
    have hperm := Record.cupWrap_allItems (r := r.passGrown k) (c' := cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length)
      (K₀ := r.passKey k) (Y := r.passNode k) H.hne hfa hfW hrA hrW
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun P hP hR => h2 P ?_ hR⟩
      rw [mem_itemNodes] at hP ⊢
      rcases hP with hP | ⟨κ, hκ⟩ | ⟨κ, d, hκ⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hP
        exact .inl (List.mem_map.mpr ⟨it, hperm.mem_iff.mpr (List.mem_append_left _ hit), rfl⟩)
      · exact .inr (.inl ⟨κ, (Record.cupWrap_cross _ _ _ _ _ _ _ _ _).mpr (.inr hκ)⟩)
      · exact .inr (.inr ⟨κ, d, by rw [Record.cupWrap_reads]; exact hκ⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun P hP hR => ?_⟩
      obtain ⟨c0, o0, hlet, -, -⟩ := h1
      have hletq : (r.passGrown k).program.getD q .empty = .letter c0 o0 := hlet
      -- the node `Y` and the nodes of the moved items
      have hY : ∀ {P : ℕ}, P = r.passNode k → ProgReach (r.passGrown k).program P q → False := by
        rintro P rfl hR
        obtain ⟨it, hit, hR'⟩ := passY_reach hS hs hf hletq hR
        exact h2 _ (passMoved_itemNode hS hs hf hit) hR'
      rw [mem_itemNodes] at hP
      rcases hP with hP | ⟨κ, hκ⟩ | ⟨κ, d, hκ⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hP
        rcases List.mem_append.mp (hperm.mem_iff.mp hit) with hit' | hit'
        · exact h2 _ (mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, hit', rfl⟩))) hR
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit'
          rcases hit' with rfl | rfl <;> exact hY rfl hR
      · rcases (Record.cupWrap_cross _ _ _ _ _ _ _ _ _).mp hκ with he | hκ'
        · cases he; exact hY rfl hR
        · exact h2 P (mem_itemNodes.mpr (.inr (.inl ⟨κ, hκ'⟩))) hR
      · rw [Record.cupWrap_reads] at hκ
        exact h2 P (mem_itemNodes.mpr (.inr (.inr ⟨κ, d, hκ⟩))) hR
  have Hy : Record.CupWrapHyps Cat K (r.passGrown k) fa fW Pre Rest Pw (r.passMoved k) Qw
      (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) (r.passKey k) (r.passNode k) sp (r.passPn k)
      (passDelay r k) :=
    { hne := H.hne
      hfa := hfa
      hfW := hfW
      hrA := hrA
      hrW := hrW
      hlegs := hlegs
      hA := hA
      htag := htag
      hY := hYlt
      hLY := passY_len hS hs hf hF
      hLM := passMoved_slots hS hs hf
      hcrK := hcrK
      hrdK := hrdK
      hitK := hitK
      hinvK := hinvK
      coverC := fun q hq => passCoverC hS hs hf hF hrW (passDelay_old hq) _
      movedCup := fun q hq hpos κ c sd m hso hm => by
        by_cases hqo : q < r.program.length
        · exact passMovedCup hS hs hf hF hfW hrW hqo hpos m hso hm
        · exact absurd hso (passGrown_newSide hS hs hf hF (by omega) hq κ c sd)
      ycatL := fun q hq L₀ w R₀ kd' hW hk => passY_catL hS hs hf hF hq hW hk
      ycatR := fun q hq kd hk => passY_catR hS hs hf hF (passDelay_old hq) hk
      hshared := hshared'
      oldLetter := fun q hq => passDelay_of_old (passGrown_oldLetter hS hs hf hq) hle
      newO := fun f hf' q hnew hq _ B =>
        passGrown_newO hS hs hCat hNew hK hP.1.covered hf' (passDelay_new hnew hq) hq B
      newW := fun q hnew hq w hw => passGrown_newW hS hs hf hF (passDelay_new hnew hq) hq hsp_old w hw
      newSide := fun q hnew hq κ c kd => passGrown_newSide hS hs hf hF (passDelay_new hnew hq) hq κ c kd
      newY := fun q hnew hq kd hk kd' hk' => passY_new hS hs hf hF (passDelay_new hnew hq) hq hk hk' }
  exact ⟨fa, fW, Pre, Rest, Pw, Qw, sp, hfa, H, hk, Hy, F, htop, hs1, hs2, hpnw, hspl⟩

/-- **A pass by a new crossing keeps the runs of the diagram and the cover of the faces.** -/
theorem passRec_runsCover_fresh (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hWL : Cat.WordsListed (r.passRec k).program) (hOW : Cat.OldWords (r.passRec k).program)
    (hSP : StageInv K letters (r.passRec k)) (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)
    (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusRunInvW Cat K (r.passRec k) ∧ FaceCover Cat K (r.passRec k) := by
  obtain ⟨fa, fW, Pre, Rest, Pw, Qw, sp, hfa, H, hk, Hy, F, htop, hs1, hs2, hpnw, -⟩ :=
    passWrap_data hS hs hf hF htr hCat hNew hK hWL hOW hSP hform hkW hP
  obtain ⟨hRg, -, -⟩ := passGrown_head htr hCat hNew hK hS hs hSP hP
  have hlink := Record.cupWrap_link F hK hWL hOW Hy
  have hR2 := hlink.plusRunInvW hRg
  have F2 := Record.cupWrap_facts F hK hWL hOW Hy htop hs1 hs2 hpnw (passY_word hS hs hf)
  exact passTail hS hs hSP hf H (passGrown_freshKey hS hs hf).2.2.2 ⟨hR2, F2.cover⟩

end Fresh

end SymPlGH.Paper.Section14Record
