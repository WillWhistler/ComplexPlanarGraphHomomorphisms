module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBVacRot
public import SymPlGH.Paper.Section14RecordWiringSeriesWBVacAdd

/-!
# The second rotation and the merge of the vacuum step send the old occurrences back (Lemma 14.39 (b))

The second rotation of the content beyond (`Record.RotContent`, `Record.vacTrack₄_occBack`) and the end of the row,
a merge of the crossing above the leaf with the crossing by `M` on the new concatenation and a record with the same
diagram (`Record.vacTrack₄_vacFull_occBack`), send every occurrence of an old node back to one of the same letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

variable {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The second rotation sends the old occurrences back.** -/
theorem Record.vacTrack₄_occBack (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {fm fm₂ : BVForm} {N : ℕ} (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hR₃ : PlusRunInvW Cat K (r.vacTrack₃ ops i N fm fm₂)) (F₃ : Record.WrapFacts Cat K (r.vacTrack₃ ops i N fm fm₂)) :
    ∀ N' ≤ (r.vacTrack₃ ops i N fm fm₂).program.length,
      Record.OccBack Cat K N' (r.vacTrack₃ ops i N fm fm₂) (r.vacTrack₄ ops i N fm fm₂) := by
  unfold Record.vacTrack₄
  split_ifs with hY
  · exact fun N' _ => Record.OccBack.refl N' _
  set Y₁ := (r.vacSplit i (K.wire N)).1 with hY₁
  set Y₂ := (r.vacSplit i (K.wire N)).2 with hY₂
  set fB := r.vacFaceIdx (r.graph.vacKb i) with hfB
  set fD := r.vacFaceIdx i with hfD
  set rfJ := r.vacJ ops i N fm fm₂ with hrfJ
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hYn, -, -, -, -⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  have hne : fB ≠ fD := fun h => C.site.ne h.symm
  have hfBl : fB < r.faces.length := C.site.fj_lt
  have hget : s₃.faces.getD fB ([], [], 0) = ((r.faces.getD fB ([], [], 0)).1, [Y₂ ++ Y₁ ++ [r.vacMM i]], rfJ.2.node) := by
    show (r.faces.mapIdx (r.vacFace₃ ops i N fm fm₂)).getD fB ([], [], 0) = _
    rw [List.getD_eq_getElem _ _ (by simpa using hfBl), List.getElem_mapIdx, ← List.getD_eq_getElem _ _ hfBl]
    unfold Record.vacFace₃
    rw [if_neg hne, if_pos rfl]
  have hcB : Record.faceContent s₃ fB = rfJ.2.node := by unfold Record.faceContent; rw [hget]
  have hrB : Record.faceReading (s₃.faces.getD fB ([], [], 0)) = Y₂ ++ (Y₁ ++ [r.vacMM i]) := by
    rw [hget, faceReading_single, List.append_assoc]
  -- the rotation node
  set ch := dualChain r rfJ.1.program.length Y₂ with hch
  have heq := vacRotStep_eq ops r hY rfJ
  have hrotE : (vacRotStep ops r Y₂ rfJ).1.exprs[rfJ.1.exprs.length + 4]? =
      some (.rotate rfJ.2.node (itemsLetters' r Y₂)) := by
    rw [heq]; exact pushExprs_getElem? (rfJ.1.vacPushWords ch.1) _ 4 _ rfl
  have hnodeE : (vacRotStep ops r Y₂ rfJ).2.node = rfJ.1.exprs.length + 4 := by rw [heq]; rfl
  have hfr : r.vacFull ops i = vacBeyondStep ops r N r.program.length fB fm₂ Y₁ Y₂ (r.vacDiskRec ops i N fm) :=
    vacFull_eq ops hfm hL hfm₂
  have hext : (vacRotStep ops r Y₂ rfJ).1.Extends (r.vacFull ops i) := by
    rw [hfr]; unfold vacBeyondStep
    exact (vacExt_setContent _ _ _).vacTrans (vacExt_setForm _ _ _)
  obtain ⟨new, hnew⟩ := hext.exprs
  have hFrot : s₃.exprs[rfJ.1.exprs.length + 4]? = some (.rotate rfJ.2.node (itemsLetters' r Y₂)) := by
    show (r.vacFull ops i).exprs[_]? = _
    rw [hnew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hrotE).1]
    exact hrotE
  have hJlt : rfJ.2.node < rfJ.1.exprs.length := by
    obtain ⟨he, -, -, -, h2⟩ := vacJuxtStep_eq ops N r.program.length
      (vacRotStep ops r Y₁ (r.vacDiskRec ops i N fm, fm₂))
    show (vacJuxtStep _ _ _ _).2.node < (vacJuxtStep _ _ _ _).1.exprs.length
    rw [h2, he, List.length_append]; simp [vacJuxtNodes, juxtNodes]
  have hpre : ∃ more, s₃.program = r.program ++ more := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
    exact hEF.program
  have hn : itemsLetters' r Y₂ = (Y₂.flatMap s₃.itemWord).length :=
    itemsLetters'_congr (fun it hit => hYn it (List.mem_append_right _ hit)) hpre
  have hfi : fB < s₃.faces.length := by show fB < (r.faces.mapIdx _).length; simpa using hfBl
  obtain ⟨hlink, F₄, Yr, Cr, hrc⟩ := Record.rotWrap_link (c'' := (vacRotStep ops r Y₂ rfJ).2.node) F₃ (hWL _) (hOW _) hfi hrB
    (by rw [hnodeE, hcB]; exact hFrot) (by rw [hcB, hnodeE]; omega) hn
  have e : (Y₁ ++ [r.vacMM i]) ++ Y₂ = Y₁ ++ [r.vacMM i] ++ Y₂ := rfl
  exact fun N' hN' => hrc.occBack hN'

/-- **The end of the row when a crossing stood above the leaf sends the old occurrences back.** -/
theorem Record.vacTrack₄_vacFull_some_occBack (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hP : PlusInv Cat K r) {fm fm₂ : BVForm} {N : ℕ}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv))
    (hR₄ : PlusRunInvW Cat K (r.vacTrack₄ ops i N fm fm₂)) (F₄ : Record.WrapFacts Cat K (r.vacTrack₄ ops i N fm fm₂)) :
    Record.OccBack Cat K r.program.length (r.vacTrack₄ ops i N fm fm₂) (r.vacFull ops i) := by
  have hS := C.stage
  have hinv := vacCross_false C hc
  subst hinv
  set n := r.program.length with hn
  set n₀ := r.exprs.length with hn₀
  set fi := r.vacFaceIdx i with hfi
  set fj := r.vacFaceIdx (r.graph.vacKb i) with hfj
  set Y₁ := (r.vacSplit i (K.wire N)).1 with hY₁
  set Y₂ := (r.vacSplit i (K.wire N)).2 with hY₂
  set κQ := r.vacFreshKey with hκQ
  set F := r.vacFull ops i with hFdef
  set s₄ := r.vacTrack₄ ops i N fm fm₂ with hs₄
  set s₅ := r.vacTrack₅ ops i N fm fm₂ κ with hs₅
  set c₄ := (vacRotStep ops r Y₂ (r.vacJ ops i N fm fm₂)).2.node with hc₄
  have hfil : fi < r.faces.length := C.site.fi_lt
  have hfjl : fj < r.faces.length := C.site.fj_lt
  have hne : fi ≠ fj := C.site.ne
  obtain ⟨hp₄, he₄, hfo₄, ht₄, hl₄, hg₄⟩ := Record.vacTrack₄_parts C ops N fm fm₂
  have hsF := vacSame_full ops hfm hL
  rw [← hFdef] at hsF
  have hfr : F = vacBeyondStep ops r N n fj fm₂ Y₁ Y₂
      (vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))) := vacFull_eq ops hfm hL hfm₂
  -- the trees, split at the tree of `φ i`
  obtain ⟨L, R, o, T, h₀, h₁, -, hT, hcT⟩ := vac_trees_lists C (K.wire N)
  have hTe : T = .crossing κ p false (.corner kb) := by
    rcases hT with rfl | ⟨κ', p', rfl⟩
    · rw [hc] at hcT; simp [RTree.crossAt] at hcT
    · rw [hc] at hcT
      simp [RTree.crossAt, RTree.cornerName?] at hcT
      obtain ⟨h1, h2⟩ := hcT
      rw [h1, h2]
  set Lc := L.flatMap RTree.crossT with hLc
  set Oc := o.elim [] RForest.crossT with hOc
  set Rc := R.flatMap RTree.crossT with hRc
  have hXr : r.trees.flatMap RTree.crossT = Lc ++ (κ, p, false) :: (Oc ++ Rc) := by
    rw [h₀, hTe]; simp [List.flatMap_append, vacWrap_crossT, RTree.crossT, hLc, hOc, hRc]
  have hXF : (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT = Lc ++ (κQ, n + 1, false) :: (Oc ++ Rc) := by
    rw [h₁, hc]; simp [List.flatMap_append, vacWrap_crossT, vacTop, vacNode, RTree.crossT, hLc, hOc, hRc, hn, hκQ]
  have hRd : (r.vacTrees i (K.wire N)).trees.flatMap RTree.readoutsKND = r.trees.flatMap RTree.readoutsKND := by
    rw [h₀, h₁, hTe]; simp [List.flatMap_append, vacWrap_readouts, vacTop, RTree.readoutsKND]
  -- the keys
  have hkeys : (r.trees.flatMap RTree.crossingKeys).Nodup :=
    (List.nodup_append.mp ((flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup)).1
  have hXk : ((r.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [List.map_flatMap]; simp only [RTree.vacCrossT_keys]; exact hkeys
  have hlt : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < κQ := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.vacCrossT_keys]; exact List.mem_map_of_mem hct
    exact Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKeys_sub_keys t _ h1⟩)
  have hnode : ∀ c ∈ r.trees.flatMap RTree.crossT, c.2.1 < n := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : (c.1, c.2.1) ∈ t.crossingsKN := by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct
    exact RTree.crossKN_below t (hS.treesBelow t ht) _ h1
  have hrk : ∀ x ∈ Record.readoutItems r, x.1 < κQ ∧ x.1 ≠ κ := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have h1 : x.1 ∈ t.readoutKeys := by rw [← RTree.vacReadouts_keys]; exact List.mem_map_of_mem hxt
    have h2 : x.1 ∈ r.readoutKeys := List.mem_flatMap.mpr ⟨t, ht, h1⟩
    refine ⟨Record.key_lt_vacFreshKey ((flatMap_keys_perm_split r.rtrees).mem_iff.mpr
      (List.mem_append_right _ h2)), fun e => (vacCross_key C hc).2 (e ▸ h2)⟩
  have hrn : ∀ x ∈ Record.readoutItems r, x.2.1 < n := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    exact RTree.readKND_below t (hS.treesBelow t ht) _ hxt
  have hκm : (κ, p, false) ∈ r.trees.flatMap RTree.crossT := by rw [hXr]; simp
  have hκlt : κ < κQ := hlt _ hκm
  have hpn : p < n := hnode _ hκm
  have hside : ∀ c ∈ Lc ++ (Oc ++ Rc), c.1 ≠ κ := by
    have h := hXk
    rw [hXr, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at h
    intro c hcm e
    have hm : κ ∈ (Lc ++ (Oc ++ Rc)).map Prod.fst := e ▸ List.mem_map_of_mem hcm
    exact h.1 hm
  have hmemX : ∀ c, c ∈ r.trees.flatMap RTree.crossT ↔ c ∈ Lc ∨ c = (κ, p, false) ∨ c ∈ Oc ++ Rc := by
    intro c; rw [hXr]; simp [or_comm]
  have hmemF : ∀ c, c ∈ (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT ↔
      c ∈ Lc ∨ c = (κQ, n + 1, false) ∨ c ∈ Oc ++ Rc := by
    intro c; rw [hXF]; simp [or_comm]
  -- the records
  have hkM : r.vacKM i = κQ + 1 := by simp [Record.vacKM, hc, hκQ]
  have hσ₃ : (r.vacState₃ i).cross = r.trees.flatMap RTree.crossT ++ [(κQ + 1, n, false)] := by
    simp only [Record.vacState₃, hkM]; rfl
  have hσ₅ : (r.vacState₅ i κ).cross = (κQ, n + 1, false) :: (r.vacState₃ i).cross.filter
      (fun c => decide (c.1 ≠ κ) && decide (c.1 ≠ κQ + 1)) := rfl
  have hcr₄ : Record.crossingItems s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.1) := by
    unfold Record.crossingItems; rw [ht₄]; simp [NState.tree_crossingsKN]
  have hci₄ : Record.crossingInvs s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.2) := by
    unfold Record.crossingInvs; rw [ht₄]; simp [NState.tree_crossingsKI]
  have hrd₄ : Record.readoutItems s₄ = Record.readoutItems r := by
    unfold Record.readoutItems; rw [ht₄]; simp [NState.tree_readouts]; rfl
  have hcr₅ : Record.crossingItems s₅ = (r.vacState₅ i κ).cross.map fun c => (c.1, c.2.1) :=
    Record.withState_cross _ _ _
  have hci₅ : Record.crossingInvs s₅ = (r.vacState₅ i κ).cross.map fun c => (c.1, c.2.2) :=
    Record.withState_invs _ _ _
  have hrd₅ : Record.readoutItems s₅ = Record.readoutItems r := Record.withState_reads _ _ _
  have htF : F.trees = (r.vacTrees i (K.wire N)).trees := by
    simp only [Record.trees, hsF.vertexTrees, hsF.stretches]
  have hcrF : Record.crossingItems F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
    rw [vac_crossingItems_eq, htF]
  have hciF : Record.crossingInvs F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
    rw [vac_crossingInvs_eq, htF]
  have hrdF : Record.readoutItems F = Record.readoutItems r := by
    unfold Record.readoutItems; rw [htF, hRd]
  -- the keys of the states
  have hσ₃k : ((r.vacState₃ i).cross.map Prod.fst).Nodup := by
    rw [hσ₃, List.map_append, List.nodup_append]
    refine ⟨hXk, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp ha
    have := hlt c hcm; omega
  have hmem₃ : ∀ c, c ∈ (r.vacState₃ i).cross ↔ c ∈ r.trees.flatMap RTree.crossT ∨ c = (κQ + 1, n, false) := by
    intro c; rw [hσ₃]; simp
  have hmem₅ : ∀ c, c ∈ (r.vacState₅ i κ).cross ↔ c ∈ (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT := by
    intro c
    rw [hσ₅, hmemF, List.mem_cons, List.mem_filter, hmem₃, hmemX]
    constructor
    · rintro (h | ⟨(h | h | h) | h, hd⟩)
      · exact .inr (.inl h)
      · exact .inl h
      · subst h; simp at hd
      · exact .inr (.inr h)
      · subst h; simp at hd
    · rintro (h | h | h)
      · refine .inr ⟨.inl (.inl h), ?_⟩
        have := hside c (List.mem_append_left _ h)
        have := hlt c (by rw [hXr]; exact List.mem_append_left _ h)
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · exact .inl h
      · refine .inr ⟨.inl (.inr (.inr h)), ?_⟩
        have := hside c (List.mem_append_right _ h)
        have := hlt c (by rw [hXr]; simp [h])
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hFk : (((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    have h := hXk
    rw [hXr, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at h
    rw [hXF, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append]
    refine ⟨fun hm => ?_, h.2⟩
    obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
    have := hlt c (by rw [hXr]; rcases List.mem_append.mp hcm with h' | h' <;> simp [h'])
    simp only at e; omega
  have hσ₅k : ((r.vacState₅ i κ).cross.map Prod.fst).Nodup := by
    rw [hσ₅, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, (hσ₃k.sublist ((List.filter_sublist).map Prod.fst))⟩
    obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
    rcases (hmem₃ c).mp (List.mem_filter.mp hcm).1 with h' | rfl
    · have := hlt c h'; simp only at e; omega
    · simp only at e; omega
  -- the program
  set r₂ := vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N)) with hr₂
  obtain ⟨hp₂, -, hfa₂⟩ := vacDiskStep_parts ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))
  have e₂ : r₂.Extends F := by rw [hfr]; exact vacExt_beyondStep ops r N n fj fm₂ Y₁ Y₂ r₂
  obtain ⟨more, hmore⟩ := e₂.program
  have hW : s₄.program = r.program ++ ([.letter (K.wire N).1 (K.wire N).2, .cat n p] ++
      ([.dual n] ++ fm.right.toList.map fun b => .letter (K.wire b).1 (K.wire b).2) ++ more) := by
    rw [hp₄, hmore, hp₂, vacTrees_program, hc]; simp [vacNodes, hn]
  have hWl : n + 3 ≤ s₄.program.length := by rw [hW]; simp [hn]
  have gP : s₄.program.getD (n + 1) .empty = .cat n p := by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, Nat.add_sub_cancel_left]; rfl
  have hqW : n + 1 < s₄.program.length := by omega
  -- the readings
  obtain ⟨hlenT, hparts, hother, ⟨A, hA₀, hA₁, hAw⟩, ⟨B, hB₂, hBr, hBt, hBw⟩⟩ := vac_readings C (K.wire N)
  have hON : r.vacOldNear i = [⟨κ, some false, p⟩] := by simp [Record.vacOldNear, hc]
  have hOF : r.vacOldFar i = [⟨κ, some true, p⟩] := by simp [Record.vacOldFar, hc]
  have hNear : r.vacNear i = ⟨κQ, some false, n + 1⟩ := by simp [Record.vacNear, hc, vacNode, hκQ, hn]
  have hFar : r.vacFar i = ⟨κQ, some true, n + 1⟩ := by simp [Record.vacFar, hc, vacNode, hκQ, hn]
  have hNM : r.vacNM i = ⟨κQ + 1, some false, n⟩ := by simp [Record.vacNM, hkM, hn]
  have hMM : r.vacMM i = ⟨κQ + 1, some true, n⟩ := by simp [Record.vacMM, hkM, hn]
  rw [hON] at hA₀
  rw [hNear] at hA₁
  rw [hOF] at hB₂ hBr
  rw [hFar] at hBt
  have gmem : ∀ k < r.faces.length, r.faces.getD k ([], [], 0) ∈ r.faces := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  have keyLt : ∀ k < r.faces.length, ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)), it.key < κQ :=
    fun k hk it hit => Record.item_lt_vacFreshKey (gmem k hk) ((faceReading_mem_iff _ _).mp hit)
  have awayK : ∀ it, r.VacAway i it → it.key ≠ κ := fun it h => h.2 _ (by rw [hc]; rfl)
  have freeA : ∀ it ∈ A, it.key ≠ κ ∧ it.key < κQ := fun it h =>
    ⟨awayK it (hAw it h), keyLt fi hfil it (by rw [hA₀]; exact List.mem_append_left _ h)⟩
  have freeY : ∀ it ∈ Y₁ ++ B, it.key ≠ κ ∧ it.key < κQ := fun it h => ⟨awayK it (hBw it h), keyLt fj hfjl it (by
    rw [hBr]; rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ h')
    · exact List.mem_append_right _ h')⟩
  have freeO : ∀ k < r.faces.length, k ≠ fi → k ≠ fj → ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)),
      it.key ≠ κ ∧ it.key < κQ := fun k hk h1 h2 it h => ⟨awayK it ((hother k hk h1 h2).2 it h), keyLt k hk it h⟩
  have notouch : ∀ it : RItem, it.key ≠ κ → it.key < κQ → ¬ MergeTouch κ (κQ + 1) it := by
    intro it h1 h2 ht; rcases ht.1 with e | e <;> omega
  have hfreeApp : ∀ l : List RItem, (∀ it ∈ l, it.key ≠ κ ∧ it.key < κQ) → (r.vacStep κ).applyItems l = l :=
    fun l h => applyItems_merge_free fun it hit => notouch it (h it hit).1 (h it hit).2
  have hVF : ∀ f : List ℕ × List (List RItem) × ℕ, r.vacFaceOf i f =
      (f.1, f.2.1.map (List.map (RItem.vacRename κ κQ (vacNode n (r.vacCross i)))), f.2.2) := vacFaceOf_some hc
  have hrdT : ∀ k, (r.vacTrees i (K.wire N)).faces.getD k ([], [], 0) = r.vacFaceOf i (r.faces.getD k ([], [], 0)) := by
    intro k; rw [vacTrees_faces_eq]; exact getD_map_self _ _ _ (by rw [hVF]; rfl) k
  have hunm : (A ++ [(⟨κQ, some false, n + 1⟩ : RItem)]).flatMap (r.vacUnmerge i) =
      A ++ [⟨κ, some false, p⟩, ⟨κQ + 1, some false, n⟩] := by
    rw [List.flatMap_append, vac_flatMap_id fun x hx => ?_]
    · simp [Record.vacUnmerge, hNear, hON, hNM]
    · unfold Record.vacUnmerge
      rw [vac_if_neg]
      intro e; rw [hNear] at e
      have := (freeA x hx).2; rw [e] at this; simp at this
  have rd₄ : ∀ k < r.faces.length, Record.faceReading (s₄.faces.getD k ([], [], 0)) =
      if k = fi then A ++ [⟨κ, some false, p⟩, ⟨κQ + 1, some false, n⟩]
      else if k = fj then Y₁ ++ [⟨κQ + 1, some true, n⟩, ⟨κ, some true, p⟩] ++ B
      else Record.faceReading (r.faces.getD k ([], [], 0)) := by
    intro k hk
    rw [hg₄ k hk]
    unfold Record.vacFace₄
    by_cases h1 : k = fi
    · subst h1
      rw [vac_if_pos rfl, vac_if_pos rfl, vac_reading_flatMap, ← hrdT, hA₁, hunm]
    · by_cases h2 : k = fj
      · subst h2
        rw [vac_if_neg h1, vac_if_pos rfl, vac_if_neg h1, vac_if_pos rfl, faceReading_single, hMM, hB₂]; simp [hY₁]
      · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2]
  have rdF : ∀ k < r.faces.length, Record.faceReading (F.faces.getD k ([], [], 0)) =
      if k = fi then A ++ [⟨κQ, some false, n + 1⟩]
      else if k = fj then Y₁ ++ ⟨κQ, some true, n + 1⟩ :: B
      else Record.faceReading (r.faces.getD k ([], [], 0)) := by
    intro k hk
    have e : Record.faceReading (F.faces.getD k ([], [], 0)) =
        Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD k ([], [], 0)) := by
      unfold Record.faceReading; rw [vac_getD_snd_of_map hsF.faces]
    rw [e]
    by_cases h1 : k = fi
    · subst h1; rw [vac_if_pos rfl, hA₁]
    · by_cases h2 : k = fj
      · subst h2; rw [vac_if_neg h1, vac_if_pos rfl, hBt]
      · rw [vac_if_neg h1, vac_if_neg h2, (hother k hk h1 h2).1]
  have hl₅ : s₅.faces.length = r.faces.length := by
    show (stepFaces _ s₄.faces).length = _; unfold stepFaces; rw [List.length_map, hl₄]
  have hlF : F.faces.length = r.faces.length := by
    have := congrArg List.length hsF.faces; simp only [List.length_map] at this; rw [this, hlenT]
  have g₅ : ∀ k, s₅.faces.getD k ([], [], 0) =
      ((s₄.faces.getD k ([], [], 0)).1, (s₄.faces.getD k ([], [], 0)).2.1.map (r.vacStep κ).applyItems,
        (s₄.faces.getD k ([], [], 0)).2.2) := fun k => getD_map_self _ _ _ rfl k
  have rd₅ : ∀ k, Record.faceReading (s₅.faces.getD k ([], [], 0)) =
      (r.vacStep κ).applyItems (Record.faceReading (s₄.faces.getD k ([], [], 0))) := fun k => by
    rw [g₅]; exact vac_reading_step _ _ (vac_merge_filterMap _ _ _ _ _ _)
  have hread : ∀ k, Record.faceReading (F.faces.getD k ([], [], 0)) =
      Record.faceReading (s₅.faces.getD k ([], [], 0)) := by
    intro k
    by_cases hk : k < r.faces.length
    · have app : ∀ u v : List RItem, (r.vacStep κ).applyItems (u ++ v) =
          (r.vacStep κ).applyItems u ++ (r.vacStep κ).applyItems v := fun u v =>
        vac_merge_append r.vacFreshKey κ (r.vacFreshKey + 1) 0 0 (r.program.length + 1) u v
      rw [rd₅, rd₄ k hk, rdF k hk]
      by_cases h1 : k = fi
      · rw [vac_if_pos h1, vac_if_pos h1, app, hfreeApp A freeA]
        simp [Record.vacStep, NormStep.applyItems, ← hκQ, ← hn, show κQ + 1 ≠ κ by omega]
      · by_cases h2 : k = fj
        · rw [vac_if_neg h1, vac_if_pos h2, vac_if_neg h1, vac_if_pos h2, app, app,
            hfreeApp Y₁ (fun it h => freeY it (List.mem_append_left _ h)),
            hfreeApp B (fun it h => freeY it (List.mem_append_right _ h))]
          simp [Record.vacStep, NormStep.applyItems, ← hκQ, ← hn, show κQ + 1 ≠ κ by omega]
        · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2, hfreeApp _ (freeO k hk h1 h2)]
    · rw [List.getD_eq_default _ _ (by rw [hlF]; omega), List.getD_eq_default _ _ (by rw [hl₅]; omega)]
  -- the contents
  have hcF : ∀ k < r.faces.length, Record.faceContent F k =
      if k = fi then vacDiskNode n₀ fm.right else if k = fj then c₄ else Record.faceContent r k := by
    intro k hk
    have hrf := vacRotStep_parts ops r Y₂ (vacJuxtStep ops N n (vacRotStep ops r Y₁ (r₂, fm₂)))
    have hjf := vacJuxtStep_parts ops N n (vacRotStep ops r Y₁ (r₂, fm₂))
    have h1f := vacRotStep_parts ops r Y₁ (r₂, fm₂)
    have hFf : F.faces = (r₂.faces).modify fj (fun f => (f.1, f.2.1, c₄)) := by
      rw [hfr]; unfold vacBeyondStep
      simp only [Record.vacSetForm, Record.vacSetContent]
      rw [hrf.1, hjf.1, h1f.1]; rfl
    have hl₂ : r₂.faces.length = r.faces.length := by rw [hfa₂, List.length_modify, hlenT]
    unfold Record.faceContent
    rw [hFf, vac_getD_modify (by rw [hl₂]; exact hk), hfa₂, vac_getD_modify (by rw [hlenT]; exact hk)]
    by_cases h2 : k = fj
    · rw [h2]; simp [Ne.symm hne]
    · by_cases h1 : k = fi
      · rw [h1]; simp [hne]; rfl
      · simp only [h1, h2, ↓reduceIte]; exact (hparts k).2.1
  have hc₅ : ∀ k, Record.faceContent s₅ k = Record.faceContent F k := by
    intro k
    by_cases hk : k < r.faces.length
    · have e : Record.faceContent s₅ k = Record.faceContent s₄ k := by unfold Record.faceContent; rw [g₅]
      rw [e, hcF k hk]
      unfold Record.faceContent; rw [hg₄ k hk]; unfold Record.vacFace₄
      by_cases h1 : k = fi
      · rw [vac_if_pos h1, vac_if_pos h1]
      · by_cases h2 : k = fj
        · rw [vac_if_neg h1, vac_if_pos h2, vac_if_neg h1, vac_if_pos h2]
        · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2]
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by rw [hl₅]; omega), List.getD_eq_default _ _ (by rw [hlF]; omega)]
  -- the merge
  have hκ₃ : (κ, p, false) ∈ (r.vacState₃ i).cross := (hmem₃ _).mpr (.inl hκm)
  have hM₃ : (κQ + 1, n, false) ∈ (r.vacState₃ i).cross := (hmem₃ _).mpr (.inr rfl)
  have look₁ : (Record.crossingInvs s₄).lookup κ = some false := by
    rw [hci₄]; exact lookup_of_mem_cross hσ₃k hκ₃
  have look₂ : (Record.crossingInvs s₄).lookup (κQ + 1) = some false := by
    rw [hci₄]; exact lookup_of_mem_cross hσ₃k hM₃
  have lookK : (Record.crossingInvs s₅).lookup κQ = some false := by
    rw [hci₅, hσ₅]; simp
  have hO := mergeOcc_same (Cat := Cat) (r := s₄) (r' := s₅) (key := κQ) (k₁ := κ) (k₂ := κQ + 1) (p₁ := p) (p₂ := n) (P := n + 1) hFC F₄.backward
    false ⟨by omega, by omega, hqW⟩ (by rw [gP]; rfl) look₁ look₂ lookK
  have hfree := Record.vacFull_free C hF ops hCat hNew hK hFR hP.covered hfm hL hfm₂ hc (R := s₄) hp₄ he₄
    F₄.backward
  have hfl : r.faces ≠ [] := fun h => by rw [h] at hfil; simp at hfil
  have hcross₄ : ∀ x ∈ Record.crossingItems s₄, x.2 < n + 1 := by
    intro x hx
    rw [hcr₄] at hx
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
    rcases (hmem₃ c).mp hcm with h | rfl
    · have := hnode c h; simp only; omega
    · simp
  have habs : (∀ p' x, ¬ Record.WOcc Cat K s₄ (n + 1) p' x) ∧ ∀ X, ¬ Record.WBlockAt Cat K s₄ (n + 1) X := by
    refine Record.absent_of_ports (fun f hf => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · rw [hl₄] at hf
      have e : Record.faceContent s₄ f = (r.vacFace₄ ops i N fm fm₂ f).2.2 := by
        unfold Record.faceContent; rw [hg₄ f hf]
      rw [e]
      unfold Record.vacFace₄
      by_cases h1 : f = fi
      · rw [vac_if_pos h1]; exact hfree.2.1.tagged hqW
      · by_cases h2 : f = fj
        · rw [vac_if_neg h1, vac_if_pos h2]; exact hfree.2.2.tagged hqW
        · rw [vac_if_neg h1, vac_if_neg h2]
          have hlt' : Record.faceContent r f < n₀ := (stageInv_faceContent_lt hS f).resolve_right hfl
          exact (hfree.1 _ hlt').tagged hqW
    · exact (hFC s₄.program F₄.backward x.2 (by have := hcross₄ x hx; omega) (n + 1) hqW).2.2 (hcross₄ x hx)
    · rw [hrd₄] at hx
      have := hrn x hx
      exact (hFC s₄.program F₄.backward x.2.1 (by omega) (n + 1) hqW).2.2 (by omega)
  have hseg : ∀ f ∈ s₄.faces, ∀ its ∈ f.2.1, MergeSegs κ (κQ + 1) p n its := by
    intro f hf its hits
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    have hk' : k < r.faces.length := by rw [← hl₄]; exact hk
    rw [← List.getD_eq_getElem _ ([], [], 0) hk, hg₄ k hk'] at hits
    unfold Record.vacFace₄ at hits
    by_cases h1 : k = fi
    · subst h1
      rw [vac_if_pos rfl] at hits
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hits
      refine ⟨e.map (r.vacUnmerge i), rfl, fun g hg => ?_⟩
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hg
      have hr : it ∈ A ++ [⟨κQ, some false, n + 1⟩] := by
        rw [← hA₁, hrdT]; exact (faceReading_mem_iff _ _).mpr (List.mem_flatten.mpr ⟨e, he, hit⟩)
      rcases List.mem_append.mp hr with hA | hQ
      · have e' : r.vacUnmerge i it = [it] := by
          unfold Record.vacUnmerge; rw [vac_if_neg]
          intro h; rw [hNear] at h
          have := (freeA it hA).2; rw [h] at this; simp at this
        rw [e']
        refine .inl fun x hx => ?_
        rw [List.mem_singleton] at hx; subst hx
        exact notouch x (freeA x hA).1 (freeA x hA).2
      · rw [List.mem_singleton] at hQ; subst hQ
        refine .inr (.inl ?_)
        simp [Record.vacUnmerge, hNear, hON, hNM]
    · by_cases h2 : k = fj
      · rw [vac_if_neg h1, vac_if_pos h2, List.mem_singleton] at hits
        subst hits
        refine ⟨[Y₁, [⟨κQ + 1, some true, n⟩, ⟨κ, some true, p⟩], B], ?_, fun g hg => ?_⟩
        · rw [hMM, hB₂]; simp [hY₁]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact .inl fun it h => notouch it (freeY it (List.mem_append_left _ h)).1
              (freeY it (List.mem_append_left _ h)).2
          · exact .inr (.inr rfl)
          · exact .inl fun it h => notouch it (freeY it (List.mem_append_right _ h)).1
              (freeY it (List.mem_append_right _ h)).2
      · rw [vac_if_neg h1, vac_if_neg h2] at hits
        refine ⟨[its], by simp, fun g hg => ?_⟩
        rw [List.mem_singleton] at hg; subst hg
        refine .inl fun it h => ?_
        have hr : it ∈ Record.faceReading (r.faces.getD k ([], [], 0)) :=
          (faceReading_mem_iff _ _).mpr (List.mem_flatten.mpr ⟨_, hits, h⟩)
        exact notouch it (freeO k hk' h1 h2 it hr).1 (freeO k hk' h1 h2 it hr).2
  have hMI : Record.MergeItems Cat K s₄ s₅ κQ κ (κQ + 1) 0 0 p n (n + 1) (n + 1) :=
    { program := hp₄.symm
      exprs := he₄.symm
      forms := hfo₄.symm
      faces := rfl
      segs := hseg
      ne₁ := by omega
      ne₂ := by omega
      ne₁₂ := by omega
      itemFresh := fun it hit => by
        obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading s₄ it).mp hit
        rw [hl₄] at hg
        rw [rd₄ g hg] at hg'
        split_ifs at hg' with h1 h2
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with h | rfl | rfl
          · have := (freeA it h).2; omega
          · show κ ≠ κQ; omega
          · show κQ + 1 ≠ κQ; omega
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with (h | rfl | rfl) | h
          · have := (freeY it (List.mem_append_left _ h)).2; omega
          · show κQ + 1 ≠ κQ; omega
          · show κ ≠ κQ; omega
          · have := (freeY it (List.mem_append_right _ h)).2; omega
        · have := keyLt g hg it hg'; omega
      crossFresh := fun p' hp' => by
        rw [hcr₄] at hp'
        obtain ⟨c, hcm, e⟩ := List.mem_map.mp hp'
        rcases (hmem₃ c).mp hcm with h | rfl
        · have h1 := hlt c h
          have h2 := congrArg Prod.fst e
          simp only at h2; omega
        · simp at e
      readFresh := fun κ' p' d h => by
        rw [hrd₄] at h
        obtain ⟨h1, h2⟩ := hrk _ h
        simp only at h1 h2
        exact ⟨by omega, h2, by omega⟩
      cross₁ := by rw [hcr₄]; exact List.mem_map.mpr ⟨_, hκ₃, rfl⟩
      cross₂ := by rw [hcr₄]; exact List.mem_map.mpr ⟨_, hM₃, rfl⟩
      uniq₁ := fun p' hp' => by
        rw [hcr₄] at hp'
        obtain ⟨⟨k, q, v⟩, hcm, e⟩ := List.mem_map.mp hp'
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hσ₃k hcm hκ₃ rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      uniq₂ := fun p' hp' => by
        rw [hcr₄] at hp'
        obtain ⟨⟨k, q, v⟩, hcm, e⟩ := List.mem_map.mp hp'
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hσ₃k hcm hM₃ rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      crossings := fun x => by
        rw [hcr₅, hcr₄, hσ₅]
        simp only [List.map_cons, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩
        · rintro (rfl | ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩)
          · exact .inl rfl
          · exact .inr ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩
      readouts := fun x => by rw [hrd₄, hrd₅]
      invs := fun κ' h0 h1 h2 => by
        rw [hci₅, hci₄, hσ₅]
        simp only [List.map_cons, List.lookup]
        rw [show (κ' == κQ) = false by simpa using h0]
        exact lookup_filter fun c _ hc' => by simp [hc', h1, h2]
      inProg := ⟨by omega, by omega, hqW, hqW⟩
      lenP := hO.lenP
      nodeP := ⟨n, p, gP⟩
      nodeD := .inl rfl
      reachP := fun q hq _ => by
        rw [progReach_cat_iff gP]
        simp only [hq, false_or]
        exact or_comm
      occNear := hO.occNear
      occFar := hO.occFar
      newAbsent := fun q hq => by rcases hq with rfl | rfl <;> exact habs
      newKey := hO.newKey }
  have hR₅ : PlusRunInvW Cat K s₅ := (Record.RunLink.merge hMI).plusRunInvW hR₄
  have hC₅ : FaceCover Cat K s₅ := faceCover_merge hMI F₄.cover
  have SD : Record.SameDiagramM Cat K s₅ F := Record.vacSameDiagramM rfl rfl (by rw [hlF, hl₅])
    (fun f => (hc₅ f).symm) hread
    (fun x => by
      rw [hcrF, hcr₅]
      simp only [List.mem_map]
      constructor
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem₅ c).mpr hc', rfl⟩
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem₅ c).mp hc', rfl⟩)
    (fun x => by rw [hrdF, hrd₅])
    (fun κ' => by rw [hciF, hci₅]; exact vacLookup_mem hFk hσ₅k (fun c => (hmem₅ c).symm) κ')
  have hlen₄ : r.program.length < s₄.program.length := by
    by_contra hc'
    rw [List.getD_eq_default _ _ (by omega)] at gP
    cases gP
  have o1 : Record.OccBack Cat K r.program.length s₄ s₅ :=
    ((runIso_merge hMI).oldOccBack fun q hq => ⟨by omega, by omega, by omega⟩).1
  exact o1.trans (SD.occBack _) hR₅ (by rw [hMI.program]; omega)

/-- **The end of the row when no crossing stood above the leaf sends the old occurrences back.** -/
theorem Record.vacTrack₄_vacFull_none_occBack (C : VacCtx K letters r i kb kz ps)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {fm fm₂ : BVForm} {N : ℕ}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hc : r.vacCross i = none)
    (hR₄ : PlusRunInvW Cat K (r.vacTrack₄ ops i N fm fm₂)) (F₄ : Record.WrapFacts Cat K (r.vacTrack₄ ops i N fm fm₂)) :
    ∀ N' : ℕ, Record.OccBack Cat K N' (r.vacTrack₄ ops i N fm fm₂) (r.vacFull ops i) := by
  have hS := C.stage
  set n := r.program.length with hn
  set n₀ := r.exprs.length with hn₀
  set fi := r.vacFaceIdx i with hfi
  set fj := r.vacFaceIdx (r.graph.vacKb i) with hfj
  set Y₁ := (r.vacSplit i (K.wire N)).1 with hY₁
  set Y₂ := (r.vacSplit i (K.wire N)).2 with hY₂
  set κQ := r.vacFreshKey with hκQ
  set F := r.vacFull ops i with hFdef
  set s₄ := r.vacTrack₄ ops i N fm fm₂ with hs₄
  set c₄ := (vacRotStep ops r Y₂ (r.vacJ ops i N fm fm₂)).2.node with hc₄
  have hfil : fi < r.faces.length := C.site.fi_lt
  have hfjl : fj < r.faces.length := C.site.fj_lt
  have hne : fi ≠ fj := C.site.ne
  obtain ⟨hp₄, he₄, -, ht₄, hl₄, hg₄⟩ := Record.vacTrack₄_parts C ops N fm fm₂
  have hsF := vacSame_full ops hfm hL
  rw [← hFdef] at hsF
  have hfr : F = vacBeyondStep ops r N n fj fm₂ Y₁ Y₂
      (vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))) := vacFull_eq ops hfm hL hfm₂
  obtain ⟨L, R, o, T, h₀, h₁, -, hT, hcT⟩ := vac_trees_lists C (K.wire N)
  have hTe : T = .corner kb := by
    rcases hT with rfl | ⟨κ', p', rfl⟩
    · rfl
    · rw [hc] at hcT; simp [RTree.crossAt, RTree.cornerName?] at hcT
  set Lc := L.flatMap RTree.crossT with hLc
  set Oc := o.elim [] RForest.crossT with hOc
  set Rc := R.flatMap RTree.crossT with hRc
  have hXr : r.trees.flatMap RTree.crossT = Lc ++ (Oc ++ Rc) := by
    rw [h₀, hTe]; simp [List.flatMap_append, vacWrap_crossT, RTree.crossT, hLc, hOc, hRc]
  have hXF : (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT = Lc ++ (κQ, n, false) :: (Oc ++ Rc) := by
    rw [h₁, hc]; simp [List.flatMap_append, vacWrap_crossT, vacTop, vacNode, RTree.crossT, hLc, hOc, hRc, hn, hκQ]
  have hRd : (r.vacTrees i (K.wire N)).trees.flatMap RTree.readoutsKND = r.trees.flatMap RTree.readoutsKND := by
    rw [h₀, h₁, hTe]; simp [List.flatMap_append, vacWrap_readouts, vacTop, RTree.readoutsKND]
  have hkeys : (r.trees.flatMap RTree.crossingKeys).Nodup :=
    (List.nodup_append.mp ((flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup)).1
  have hXk : ((r.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [List.map_flatMap]; simp only [RTree.vacCrossT_keys]; exact hkeys
  have hlt : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < κQ := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.vacCrossT_keys]; exact List.mem_map_of_mem hct
    exact Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKeys_sub_keys t _ h1⟩)
  have hkM : r.vacKM i = κQ := by simp [Record.vacKM, hc, hκQ]
  have hσ₃ : (r.vacState₃ i).cross = r.trees.flatMap RTree.crossT ++ [(κQ, n, false)] := by
    simp only [Record.vacState₃, hkM]; rfl
  have hmem : ∀ c, c ∈ (r.vacState₃ i).cross ↔ c ∈ (r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT := by
    intro c; rw [hσ₃, hXF, hXr]; simp only [List.mem_append, List.mem_cons]; tauto
  have hσ₃k : ((r.vacState₃ i).cross.map Prod.fst).Nodup := by
    rw [hσ₃, List.map_append, List.nodup_append]
    refine ⟨hXk, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp ha
    have := hlt c hcm; omega
  have hFk : (((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [hXF, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append]
    rw [hXr] at hXk hlt
    refine ⟨fun hm => ?_, hXk⟩
    obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
    have := hlt c hcm; simp only at e; omega
  have hcr₄ : Record.crossingItems s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.1) := by
    unfold Record.crossingItems; rw [ht₄]; simp [NState.tree_crossingsKN]
  have hci₄ : Record.crossingInvs s₄ = (r.vacState₃ i).cross.map fun c => (c.1, c.2.2) := by
    unfold Record.crossingInvs; rw [ht₄]; simp [NState.tree_crossingsKI]
  have hrd₄ : Record.readoutItems s₄ = Record.readoutItems r := by
    unfold Record.readoutItems; rw [ht₄]; simp [NState.tree_readouts]; rfl
  have htF : F.trees = (r.vacTrees i (K.wire N)).trees := by
    simp only [Record.trees, hsF.vertexTrees, hsF.stretches]
  have hcrF : Record.crossingItems F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
    rw [vac_crossingItems_eq, htF]
  have hciF : Record.crossingInvs F = ((r.vacTrees i (K.wire N)).trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
    rw [vac_crossingInvs_eq, htF]
  have hrdF : Record.readoutItems F = Record.readoutItems r := by
    unfold Record.readoutItems; rw [htF, hRd]
  -- the readings
  obtain ⟨hlenT, hparts, hother, -, ⟨B, hB₂, -, hBt, -⟩⟩ := vac_readings C (K.wire N)
  have hOF : r.vacOldFar i = [] := by simp [Record.vacOldFar, hc]
  have hMM : r.vacMM i = r.vacFar i := by simp [Record.vacMM, Record.vacFar, hkM, hc, vacNode, hκQ]
  have hunm : ∀ x, r.vacUnmerge i x = [x] := by
    intro x
    unfold Record.vacUnmerge
    split_ifs with h
    · subst h; simp [Record.vacOldNear, Record.vacNM, Record.vacNear, hc, hkM, vacNode, hκQ]
    · rfl
  have hrdT : ∀ k, (r.vacTrees i (K.wire N)).faces.getD k ([], [], 0) = r.vacFaceOf i (r.faces.getD k ([], [], 0)) := by
    intro k; rw [vacTrees_faces_eq]
    exact getD_map_self _ _ _ (by rw [vacFaceOf_none hc]; exact vacInsert_of_not_mem _ _ _ _ (by simp) (by simp)) k
  have hreadF : ∀ k, Record.faceReading (F.faces.getD k ([], [], 0)) =
      Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD k ([], [], 0)) := fun k => by
    unfold Record.faceReading; rw [vac_getD_snd_of_map hsF.faces]
  have hlF : F.faces.length = r.faces.length := by
    have := congrArg List.length hsF.faces; simp only [List.length_map] at this; rw [this, hlenT]
  have hread : ∀ k, Record.faceReading (F.faces.getD k ([], [], 0)) =
      Record.faceReading (s₄.faces.getD k ([], [], 0)) := by
    intro k
    rw [hreadF]
    by_cases hk : k < r.faces.length
    · rw [hg₄ k hk]
      unfold Record.vacFace₄
      by_cases h1 : k = fi
      · subst h1
        rw [vac_if_pos rfl, vac_reading_flatMap, vac_flatMap_id fun x _ => hunm x, hrdT]
      · by_cases h2 : k = fj
        · subst h2
          rw [vac_if_neg h1, vac_if_pos rfl, faceReading_single, hBt, hMM, hB₂, hOF]; simp
        · rw [vac_if_neg h1, vac_if_neg h2, (hother k hk h1 h2).1]
    · rw [List.getD_eq_default _ _ (by rw [hlenT]; omega), List.getD_eq_default _ _ (by rw [hl₄]; omega)]
  -- the contents
  set r₂ := vacDiskStep ops ops.unitTag n fi fm (r.vacTrees i (K.wire N)) with hr₂
  obtain ⟨-, -, hfa₂⟩ := vacDiskStep_parts ops ops.unitTag n fi fm (r.vacTrees i (K.wire N))
  have hcF : ∀ k < r.faces.length, Record.faceContent F k =
      if k = fi then vacDiskNode n₀ fm.right else if k = fj then c₄ else Record.faceContent r k := by
    intro k hk
    have hrf := vacRotStep_parts ops r Y₂ (vacJuxtStep ops N n (vacRotStep ops r Y₁ (r₂, fm₂)))
    have hjf := vacJuxtStep_parts ops N n (vacRotStep ops r Y₁ (r₂, fm₂))
    have h1f := vacRotStep_parts ops r Y₁ (r₂, fm₂)
    have hFf : F.faces = (r₂.faces).modify fj (fun f => (f.1, f.2.1, c₄)) := by
      rw [hfr]; unfold vacBeyondStep
      simp only [Record.vacSetForm, Record.vacSetContent]
      rw [hrf.1, hjf.1, h1f.1]; rfl
    have hl₂ : r₂.faces.length = r.faces.length := by rw [hfa₂, List.length_modify, hlenT]
    unfold Record.faceContent
    rw [hFf, vac_getD_modify (by rw [hl₂]; exact hk), hfa₂, vac_getD_modify (by rw [hlenT]; exact hk)]
    by_cases h2 : k = fj
    · rw [h2]; simp [Ne.symm hne]
    · by_cases h1 : k = fi
      · rw [h1]; simp [hne]; rfl
      · simp only [h1, h2, ↓reduceIte]; exact (hparts k).2.1
  have hc₄' : ∀ k, Record.faceContent F k = Record.faceContent s₄ k := by
    intro k
    by_cases hk : k < r.faces.length
    · rw [hcF k hk]
      unfold Record.faceContent; rw [hg₄ k hk]; unfold Record.vacFace₄
      by_cases h1 : k = fi
      · rw [vac_if_pos h1, vac_if_pos h1]
      · by_cases h2 : k = fj
        · rw [vac_if_neg h1, vac_if_pos h2, vac_if_neg h1, vac_if_pos h2]
        · rw [vac_if_neg h1, vac_if_neg h2, vac_if_neg h1, vac_if_neg h2]
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by rw [hlF]; omega), List.getD_eq_default _ _ (by rw [hl₄]; omega)]
  have SD : Record.SameDiagramM Cat K s₄ F := Record.vacSameDiagramM hp₄.symm he₄.symm (by rw [hlF, hl₄]) hc₄' hread
    (fun x => by
      rw [hcrF, hcr₄]
      simp only [List.mem_map]
      constructor
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem c).mpr hc', rfl⟩
      · rintro ⟨c, hc', rfl⟩; exact ⟨c, (hmem c).mp hc', rfl⟩)
    (fun x => by rw [hrdF, hrd₄])
    (fun κ' => by rw [hciF, hci₄]; exact vacLookup_mem hFk hσ₃k (fun c => (hmem c).symm) κ')
  have hlegs : ∀ f, F.exprLegs K (Record.faceContent F f) = s₄.exprLegs K (Record.faceContent s₄ f) := by
    intro f; rw [hc₄' f]; unfold Record.exprLegs; rw [hp₄, he₄]
  exact fun N' => SD.occBack N'

/-- **The end of the row of the vacuum step sends the old occurrences back.** -/
theorem Record.vacTrack₄_vacFull_occBack (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hP : PlusInv Cat K r) {fm fm₂ : BVForm} {N : ℕ}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hR₄ : PlusRunInvW Cat K (r.vacTrack₄ ops i N fm fm₂)) (F₄ : Record.WrapFacts Cat K (r.vacTrack₄ ops i N fm fm₂)) :
    Record.OccBack Cat K r.program.length (r.vacTrack₄ ops i N fm fm₂) (r.vacFull ops i) := by
  rcases h : r.vacCross i with _ | ⟨κ, p, inv⟩
  · exact Record.vacTrack₄_vacFull_none_occBack C ops hfm hL hfm₂ h hR₄ F₄ _
  · exact Record.vacTrack₄_vacFull_some_occBack C hF ops hCat hNew hK hFC hFR hP hfm hL hfm₂ h hR₄ F₄

end SymPlGH.Paper.Section14Record
