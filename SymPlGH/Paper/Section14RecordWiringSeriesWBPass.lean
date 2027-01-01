module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageClearRec
public import SymPlGH.Paper.Section14RecordWiringSeriesOccs
public import SymPlGH.Paper.Section14RecordWiringSeriesWrap

/-!
# The passes of the clearing of the unshaded bigon send the old occurrences back (Lemma 14.39 (b))

A pass by a new crossing (Theorem 14.10, `Clearing`) writes its program, places a cup with its crossing on the
grown record, exchanges the sides of the new crossing and lists the trees in order; along this row every occurrence
of a node of the program before the pass has an occurrence of the same letter before it (`passRec_occBack_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

/-- **A pass by a new crossing sends the old occurrences back** (Lemma 14.39 (b)), under the hypotheses of
`passRec_runsCover_fresh`. -/
theorem passRec_occBack_fresh (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hWL : Cat.WordsListed (r.passRec k).program)
    (hOW : Cat.OldWords (r.passRec k).program) (hSP : StageInv K letters (r.passRec k))
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccBack Cat K r.program.length r (r.passRec k) := by
  obtain ⟨fa, fW, Pre, Rest, Pw, Qw, sp, hfa, H, hk, Hy, F, -⟩ :=
    passWrap_data hS hs hf hF htr hCat hNew hK hWL hOW hSP hform hkW hP
  obtain ⟨hRg, -, -⟩ := passGrown_head htr hCat hNew hK hS hs hSP hP
  have hlink := Record.cupWrap_link F hK hWL hOW Hy
  have hR2 := hlink.plusRunInvW hRg
  have hle := passGrown_lenLe hS hs hf
  -- the growth of the program and the same diagram with the expressions of the pass
  obtain ⟨⟨more, hm⟩, ⟨new, hnew⟩⟩ := passRec_extends hS hs
  have hgrow : Record.ProgGrow r (r.passGrownP k) := ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.passGrownP k) := ⟨hCat, hNew, hK, hS.growInv, hP.1.covered, hgrow⟩
  have hPa : PlusInv Cat K (r.passGrownP k) := plusInv_extend Cat K hCat hNew hK hS.growInv hgrow hP.1
  have hlenP : r.program.length ≤ (r.passGrownP k).program.length := by
    show r.program.length ≤ (r.passRec k).program.length; rw [hm]; simp
  have hEa : r.Extends (r.passGrownP k) := ⟨⟨more, hm⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTa : (r.passGrownP k).WellTyped K :=
    wellTyped_extend ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hEa
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hbelow : ∀ e ∈ (r.passGrownP k).exprs, e.NodesBelow (r.passGrownP k).program.length := fun e he =>
    ENode.nodesBelow_mono hlenP e (hS.exprsBelow e he)
  have hfl0 : ∀ f, Record.faceContent r f < r.exprs.length ∨ r.faces.length ≤ f := by
    intro f
    by_cases hf' : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf')
      left
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf']; exact this
    · exact .inr (by omega)
  have hlt : ∀ f, Record.faceContent (r.passGrownP k) f < (r.passGrownP k).exprs.length := by
    intro f
    show Record.faceContent r f < r.exprs.length
    rcases hfl0 f with h | h
    · exact h
    · obtain ⟨c, hc, -⟩ := hs.face_k
      obtain ⟨its, hl, -⟩ := hS.contentItems c hc
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ h]; show 0 < _; omega
  have hSD : Record.SameDiagram Cat K (r.passGrownP k) (r.passGrown k) :=
    Record.sameDiagram_grow htr hCat hK hSP.backward hTa hbelow hS.exprBackward hPa.covered rfl
      (by show (r.passRec k).exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  -- the exchange of the sides of the new crossing and the trees listed in order
  have hK₀ := (passGrown_freshKey hS hs hf).2.2.2
  have hFI := passFlipped_flip (s := r.passGrown k) (fa := fa) (fW := fW)
    (Ra := Pre ++ r.passMoved k ++ [⟨r.passKey k, some false, r.passNode k⟩] ++ Rest)
    (Rw := Pw ++ [⟨r.passKey k, some true, r.passNode k⟩] ++ Qw)
    (c' := cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) (Y := r.passNode k) hK₀
  have hR3 := (Record.FlipItems.runLink (Cat := Cat) (K := K) hFI).plusRunInvW hR2
  have hM := passFlipped_sameDiagramM (Cat := Cat) (K := K) hS hs hSP hf H
  -- the row
  have hold : ∀ q < r.program.length, q + passDelay r k q < (r.passGrown k).program.length :=
    fun q hq => passDelay_of_old hq hle
  have h1 : Record.OccBack Cat K r.program.length r (r.passGrownP k) := (E.oldOccBack le_rfl).1
  have h2 : Record.OccBack Cat K r.program.length (r.passGrownP k) (r.passGrown k) := hSD.occBack _
  have h3 := (Record.cupWrap_oldOccBack F hK hWL hOW Hy hRg hold).1
  have h4 := ((runIso_flip (Cat := Cat) (K := K) hFI).oldOccBack (N := r.program.length) fun _ _ => trivial).1
  have h5 : Record.OccBack Cat K r.program.length _ (r.passRec k) := hM.occBack _
  exact (((h1.trans h2 hPa.runs hlenP).trans h3 hRg hle).trans h4 hR2 hle).trans h5 hR3 hle

end Fresh

/-- **The record with the corner leaf set apart has the diagram of `r`.** -/
theorem passHidden_sameDiagramM : Record.SameDiagramM Cat K r (r.passHidden k) := by
  have hsh : ∀ q, Record.SharedLeaf K (r.passHidden k) q ↔ Record.SharedLeaf K r q := by
    intro q
    unfold Record.SharedLeaf Record.itemNodes
    rw [passHidden_crossingItems, passHidden_readoutItems, passHidden_allItems]; rfl
  exact
    { program := rfl
      len := rfl
      tag := fun _ => rfl
      slots := fun _ => rfl
      crossings := fun κ p => by rw [passHidden_crossingItems]
      readouts := fun κ p d => by rw [passHidden_readoutItems]
      sideDualEq := by funext κ c; unfold Record.sideDual; rw [passHidden_crossingInvs]
      leaf := fun _ _ _ _ => rfl
      starts := fun _ _ _ _ => rfl
      aux := fun _ _ _ _ => rfl
      shared := fun q h => (hsh q).mp h }

/-- **The parts of the pass below a crossing**, from a record that reads the pass by a new crossing: the merging of
the crossing with the new one (`Record.MergeItems`), and the renaming of the merged key (`Record.KeySwap`), with the
invariant of the expansion and the cover of the faces at the merged record. -/
theorem passRec_of_fresh_parts (hF : Cat.FlatCat) (hS : StageInv K letters r) (hs : PassSpot r k) {κ p : ℕ}
    {inv : Bool} (hfd : r.passFound k = some (κ, p, inv)) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    (B : Record) (P₂ : ℕ) (hB : PlusInv Cat K B ∧ FaceCover Cat K B)
    (hprog : B.program = (r.passRec k).program) (hexpr : B.exprs = (r.passRec k).exprs)
    (hforms : B.forms = (r.passRec k).forms)
    (hfaces : B.faces = r.faces.map fun f => (f.1, f.1.map (r.passFreshE k P₂ f),
      if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2))
    (hcross : ∀ c, c ∈ B.trees.flatMap RTree.crossT ↔ c ∈ r.trees.flatMap RTree.crossT ∨ c = (r.keyBound, P₂, inv))
    (hkB : ((B.trees.flatMap RTree.crossT).map Prod.fst).Nodup)
    (hreads : ∀ x, x ∈ Record.readoutItems B ↔ x ∈ Record.readoutItems r)
    (hnode : B.program.getD (r.passNode k) .empty = if inv then .cat p P₂ else .cat P₂ p)
    (hP₂ : P₂ < r.passNode k) (hpn : p < r.passNode k) (hnl : r.passNode k < B.program.length)
    (hBack : Backward B.program)
    (habs : (∀ q x, ¬ Record.WOcc Cat K B (r.passNode k) q x) ∧ ∀ X, ¬ Record.WBlockAt Cat K B (r.passNode k) X) :
    ∃ (C : Record) (σ : ℕ → ℕ),
      Record.MergeItems Cat K B C (r.keyBound + 1) κ r.keyBound 0 0 p P₂ (r.passNode k) (r.passNode k) ∧
      Record.KeySwap Cat K C (r.passRec k) σ ∧ (PlusInv Cat K C ∧ FaceCover Cat K C) := by
  set K' := r.keyBound with hK'
  set n := r.passNode k with hn
  set C := B.passOldMerged (K' + 1) κ K' n inv with hC
  obtain ⟨-, -, -, -, -, -, -, hfr, hkey, -⟩ := passWs_facts hS hs
  have hκ : r.passKey k = κ := hkey κ p inv hfd
  have hfresh : r.passFresh k = false := by rw [hfr, hfd]; rfl
  -- the crossings of `r`
  set rX := r.trees.flatMap RTree.crossT with hrX
  have hkeys : (r.trees.flatMap RTree.crossingKeys).Nodup :=
    (List.nodup_append.mp ((flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup)).1
  have rXnd : (rX.map Prod.fst).Nodup := by
    rw [hrX, List.map_flatMap]; simp only [RTree.passCrossT_keys]; exact hkeys
  have rXk : ∀ c ∈ rX, c.1 < K' := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.passCrossT_keys]; exact List.mem_map_of_mem hct
    exact lt_keyBound_of_tree r ht (RTree.crossingKeys_sub_keys t _ h1)
  have hκm : (κ, p, inv) ∈ rX := by
    obtain ⟨v, hv, hcc, -, -⟩ := passFound_spec hS hfd
    exact List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hv),
      RTree.cornerCrossing_mem_crossT _ _ hcc⟩
  have hκK : κ < K' := rXk _ hκm
  have rdk : ∀ x ∈ Record.readoutItems r, x.1 < K' ∧ x.1 ≠ κ := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have h1 : x.1 ∈ t.readoutKeys := by rw [← RTree.passReadouts_keys]; exact List.mem_map_of_mem hxt
    have h2 : x.1 ∈ r.trees.flatMap RTree.readoutKeys := List.mem_flatMap.mpr ⟨t, ht, h1⟩
    refine ⟨lt_keyBound_of_mem r ?_, fun e => ?_⟩
    · simp only [Record.usedKeys, List.mem_append]
      exact Or.inl ((flatMap_keys_perm_split r.rtrees).mem_iff.mpr (List.mem_append_right _ h2))
    · have hnd := (flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup
      exact (List.nodup_append.mp hnd).2.2 _ (kappa_crossKey hS hs hfd) _ h2 e.symm
  -- the crossings of `B`
  have hBκ : (κ, p, inv) ∈ B.trees.flatMap RTree.crossT := (hcross _).mpr (.inl hκm)
  have hBK : (K', P₂, inv) ∈ B.trees.flatMap RTree.crossT := (hcross _).mpr (.inr rfl)
  have lookκ : (Record.crossingInvs B).lookup κ = some inv := by rw [crossingInvs_crossT]; exact lookup_of_mem_cross hkB hBκ
  have lookK : (Record.crossingInvs B).lookup K' = some inv := by rw [crossingInvs_crossT]; exact lookup_of_mem_cross hkB hBK
  have hσC : (B.passOldState (K' + 1) κ K' n inv).cross = (K' + 1, n, inv) ::
      (B.trees.flatMap RTree.crossT).filter (fun c => decide (c.1 ≠ κ) && decide (c.1 ≠ K')) := rfl
  have hcrC : Record.crossingItems C = (B.passOldState (K' + 1) κ K' n inv).cross.map fun c => (c.1, c.2.1) :=
    Record.withState_cross _ _ _
  have hciC : Record.crossingInvs C = (B.passOldState (K' + 1) κ K' n inv).cross.map fun c => (c.1, c.2.2) :=
    Record.withState_invs _ _ _
  have hrdC : Record.readoutItems C = Record.readoutItems B := Record.withState_reads _ _ _
  have lookC : (Record.crossingInvs C).lookup (K' + 1) = some inv := by rw [hciC, hσC]; simp [List.lookup]
  have hO := mergeOcc_same (Cat := Cat) (r := B) (r' := C) (key := K' + 1) (k₁ := κ) (k₂ := K') hF hBack inv
    ⟨hpn, hP₂, hnl⟩ (by rw [hnode]) lookκ lookK lookC
  have hBf : ∀ x ∈ B.trees.flatMap RTree.crossT, x.1 ≠ K' + 1 := by
    intro x hx e
    rcases (hcross x).mp hx with h | rfl
    · have := rXk x h; omega
    · simp at e
  -- the merge
  have hfacesB : ∀ g ∈ B.faces, ∃ f ∈ r.faces, g = (f.1, f.1.map (r.passFreshE k P₂ f),
      if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2) := by
    intro g hg; rw [hfaces] at hg; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact ⟨f, hf, rfl⟩
  have hitemsB : ∀ it ∈ B.allItems, it.key < K' ∨ (it.key = K' ∧ it.side.isSome = true ∧ it.node = P₂) := by
    intro it hit
    obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨f, hf, rfl⟩ := hfacesB g hg
    obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hits
    exact passFreshE_keys hS hs hkW P₂ hf hi it hit
  have hMI : Record.MergeItems Cat K B C (K' + 1) κ K' 0 0 p P₂ n n :=
    { program := rfl
      exprs := rfl
      forms := rfl
      faces := rfl
      segs := by
        intro g hg its hits
        obtain ⟨f, hf, rfl⟩ := hfacesB g hg
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hits
        exact passFreshE_segs hS hs hfd hkW P₂ hf hi
      ne₁ := by omega
      ne₂ := by omega
      ne₁₂ := by omega
      itemFresh := fun it hit => by rcases hitemsB it hit with h | h <;> omega
      crossFresh := fun q hq => by
        rw [crossingItems_crossT] at hq
        obtain ⟨c, hcm, e⟩ := List.mem_map.mp hq
        exact hBf c hcm (congrArg Prod.fst e)
      readFresh := fun κ' q d h => by
        obtain ⟨h1, h2⟩ := rdk _ ((hreads _).mp h)
        simp only at h1 h2
        exact ⟨by omega, h2, by omega⟩
      cross₁ := by rw [crossingItems_crossT]; exact List.mem_map.mpr ⟨_, hBκ, rfl⟩
      cross₂ := by rw [crossingItems_crossT]; exact List.mem_map.mpr ⟨_, hBK, rfl⟩
      uniq₁ := fun q hq => by
        rw [crossingItems_crossT] at hq
        obtain ⟨⟨a, q', v⟩, hcm, e⟩ := List.mem_map.mp hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hkB hcm hBκ rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      uniq₂ := fun q hq => by
        rw [crossingItems_crossT] at hq
        obtain ⟨⟨a, q', v⟩, hcm, e⟩ := List.mem_map.mp hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hkB hcm hBK rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      crossings := fun x => by
        rw [hcrC, crossingItems_crossT, hσC]
        simp only [List.map_cons, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩
        · rintro (rfl | ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩)
          · exact .inl rfl
          · exact .inr ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩
      readouts := fun x => by rw [hrdC]
      invs := fun κ' h0 h1 h2 => by
        rw [hciC, crossingInvs_crossT, hσC]
        simp only [List.map_cons, List.lookup]
        rw [show (κ' == K' + 1) = false by simpa using h0]
        exact lookup_filter fun c _ hc' => by simp [hc', h1, h2]
      inProg := ⟨by omega, by omega, hnl, hnl⟩
      lenP := hO.lenP
      nodeP := by cases inv <;> simp at hnode <;> exact ⟨_, _, hnode⟩
      nodeD := .inl rfl
      reachP := fun q hq _ => by
        cases inv
        · simp only [Bool.false_eq_true, ite_false] at hnode
          rw [progReach_cat_iff hnode]; simp only [hq, false_or]; exact or_comm
        · simp only [ite_true] at hnode
          rw [progReach_cat_iff hnode]; simp only [hq, false_or]
      occNear := hO.occNear
      occFar := hO.occFar
      newAbsent := fun q hq => by rcases hq with rfl | rfl <;> exact habs
      newKey := hO.newKey }
  have hCc : PlusInv Cat K C ∧ FaceCover Cat K C := ⟨plusInv_merge Cat K hMI hB.1, faceCover_merge hMI hB.2⟩
  -- the record after the pass
  have hfz := hs.fz_ne
  set σ : ℕ → ℕ := ⇑(Equiv.swap (K' + 1) κ) with hσ
  have hσ₁ : σ (K' + 1) = κ := Equiv.swap_apply_left _ _
  have hσ₂ : σ κ = K' + 1 := Equiv.swap_apply_right _ _
  have hσ₃ : ∀ a, a ≠ K' + 1 → a ≠ κ → σ a = a := fun a h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hstr : (r.stretchTrees.flatMap RTree.crossT).map (setNodeC κ n) = r.stretchTrees.flatMap RTree.crossT := by
    refine (List.map_congr_left (g := fun x => x) fun c hc => ?_).trans (List.map_id' _)
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.passCrossT_keys]; exact List.mem_map_of_mem hct
    have h2 : c.1 ≠ κ := fun e => passKey_not_stretch hS hs t ht (by rw [hκ, ← e]; exact RTree.crossingKeys_sub_keys t _ h1)
    simp [setNodeC, h2]
  have pXp : ((r.passRec k).trees.flatMap RTree.crossT).Perm (rX.map (setNodeC κ n)) := by
    refine ((passRec_trees_perm hS hs).flatMap_right _).trans ?_
    rw [List.flatMap_append, hrX, Record.trees_split, List.flatMap_append, List.map_append, hstr, List.flatMap_map]
    simp only [passTree_false hfresh, hκ, RTree.setNode_crossT, ← List.map_flatMap]
    rfl
  have pX : ∀ c, c ∈ (r.passRec k).trees.flatMap RTree.crossT ↔ ∃ c₀ ∈ rX, c = setNodeC κ n c₀ := by
    intro c; rw [pXp.mem_iff, List.mem_map]; exact ⟨fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩, fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩⟩
  have pXnd : (((r.passRec k).trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [(pXp.map Prod.fst).nodup_iff, List.map_map]
    have : (Prod.fst ∘ setNodeC κ n) = Prod.fst := by funext c; simp only [Function.comp, setNodeC]; split <;> rfl
    rw [this]; exact rXnd
  have pRd : ∀ x, x ∈ Record.readoutItems (r.passRec k) ↔ x ∈ Record.readoutItems r := by
    intro x
    unfold Record.readoutItems
    rw [((passRec_trees_perm hS hs).flatMap_right _).mem_iff, Record.trees_split, List.flatMap_append,
      List.flatMap_append, List.flatMap_map]
    simp only [passTree_false hfresh, RTree.setNode_readoutsKND]
  have uniqκ : ∀ c ∈ rX, c.1 = κ → c = (κ, p, inv) := fun c hc e => List.inj_on_of_nodup_map rXnd hc hκm e
  have memR : ∀ a q, (a, q) ∈ Record.crossingItems (r.passRec k) ↔
      (a = κ ∧ q = n) ∨ ∃ c ∈ rX, c.1 = a ∧ c.2.1 = q ∧ a ≠ κ := by
    intro a q
    rw [crossingItems_crossT, List.mem_map]
    constructor
    · rintro ⟨c, hc, e⟩
      obtain ⟨c₀, hc₀, rfl⟩ := (pX c).mp hc
      simp only [Prod.mk.injEq] at e
      unfold setNodeC at e
      split at e
      · next h => exact .inl ⟨e.1 ▸ h, e.2.symm⟩
      · next h => exact .inr ⟨c₀, hc₀, e.1, e.2, e.1 ▸ h⟩
    · rintro (⟨ha, hq⟩ | ⟨c, hc, rfl, rfl, h⟩)
      · subst a; subst q
        exact ⟨(κ, n, inv), (pX _).mpr ⟨_, hκm, by simp [setNodeC]⟩, rfl⟩
      · exact ⟨c, (pX _).mpr ⟨c, hc, by simp [setNodeC, h]⟩, rfl⟩
  have memC : ∀ a q, (a, q) ∈ Record.crossingItems C ↔ (a = K' + 1 ∧ q = n) ∨ ∃ c ∈ rX, c.1 = a ∧ c.2.1 = q ∧ a ≠ κ := by
    intro a q
    rw [hcrC, hσC]
    simp only [List.map_cons, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (h | ⟨c, ⟨hc, h1, h2⟩, e⟩)
      · exact .inl h
      · rcases (hcross c).mp hc with hc | rfl
        · exact .inr ⟨c, hc, e.1, e.2, e.1 ▸ h1⟩
        · exact absurd rfl h2
    · rintro (h | ⟨c, hc, rfl, rfl, h⟩)
      · exact .inl h
      · exact .inr ⟨c, ⟨(hcross c).mpr (.inl hc), h, by have := rXk c hc; omega⟩, rfl, rfl⟩
  have rdr : ∀ a q d, (a, q, d) ∈ Record.readoutItems r → a ≠ κ ∧ a ≠ K' + 1 := fun a q d h =>
    ⟨(rdk _ h).2, by have := (rdk _ h).1; simp only at this; omega⟩
  -- the readings
  have hlenR : (r.passRec k).faces.length = r.faces.length := by rw [passRec_faces hfz, List.length_map]
  have hlenB : B.faces.length = r.faces.length := by rw [hfaces, List.length_map]
  have hlenC : C.faces.length = r.faces.length := by
    show (stepFaces _ B.faces).length = _; unfold stepFaces; rw [List.length_map, hlenB]
  have getR : ∀ f < r.faces.length, (r.passRec k).faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).1.map (r.passE k (r.faces.getD f ([], [], 0))),
        if k ∈ (r.faces.getD f ([], [], 0)).1 then cupChainTop (r.passPn k) (r.faces.getD f ([], [], 0)).2.2 r.exprs.length
        else (r.faces.getD f ([], [], 0)).2.2) := fun f hf => by
    rw [passRec_faces hfz, getD_faces_map _ f hf]
  have getC : ∀ f < r.faces.length, C.faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1,
        ((r.faces.getD f ([], [], 0)).1.map (r.passFreshE k P₂ (r.faces.getD f ([], [], 0)))).map
          (NormStep.merge (K' + 1) κ K' 0 0 n).applyItems,
        if k ∈ (r.faces.getD f ([], [], 0)).1 then cupChainTop (r.passPn k) (r.faces.getD f ([], [], 0)).2.2 r.exprs.length
        else (r.faces.getD f ([], [], 0)).2.2) := fun f hf => by
    show (stepFaces _ B.faces).getD f ([], [], 0) = _
    unfold stepFaces
    rw [getD_faces_map _ f (by rw [hlenB]; exact hf), hfaces, getD_faces_map _ f hf]
  have hread : ∀ f, Record.faceReading ((r.passRec k).faces.getD f ([], [], 0)) =
      (Record.faceReading (C.faces.getD f ([], [], 0))).map (keySwapI σ) := by
    intro f
    by_cases hf : f < r.faces.length
    · rw [getR f hf, getC f hf]
      unfold Record.faceReading
      simp only
      rw [List.map_flatten, List.map_reverse, List.map_map, List.map_map]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      have hg : r.faces.getD f ([], [], 0) ∈ r.faces := by rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _
      exact passE_eq_merge hS hs hfd hkW P₂ hg hi
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; rfl
  have hcont : ∀ f, Record.faceContent (r.passRec k) f = Record.faceContent C f := by
    intro f
    unfold Record.faceContent
    by_cases hf : f < r.faces.length
    · rw [getR f hf, getC f hf]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hprC : C.program = (r.passRec k).program := hprog
  have hexC : C.exprs = (r.passRec k).exprs := hexpr
  -- the key renamed
  have hlookC : ∀ a, (Record.crossingInvs (r.passRec k)).lookup a = (Record.crossingInvs C).lookup (σ a) := by
    intro a
    have hndC : ((B.passOldState (K' + 1) κ K' n inv).cross.map Prod.fst).Nodup := by
      rw [hσC, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, (hkB.sublist ((List.filter_sublist).map Prod.fst))⟩
      obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
      exact hBf c (List.mem_filter.mp hcm).1 e
    rw [crossingInvs_crossT, hciC]
    refine passLookup_eq pXnd hndC fun v => ?_
    rw [hσC]
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨c₀, hc₀, e⟩ := (pX _).mp hq
      unfold setNodeC at e
      split at e
      · next h =>
        rw [uniqκ c₀ hc₀ h] at e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, rfl⟩ := e
        exact ⟨n, .inl ⟨hσ₂, rfl, rfl⟩⟩
      · next h =>
        have hne : c₀.1 ≠ K' + 1 := by have := rXk c₀ hc₀; omega
        obtain ⟨a', q', v'⟩ := c₀
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        simp only at h hne
        refine ⟨q, .inr ⟨?_, ?_, ?_⟩⟩
        · rw [hσ₃ a hne h]; exact (hcross _).mpr (.inl hc₀)
        · rw [hσ₃ a hne h]; exact h
        · rw [hσ₃ a hne h]; have := rXk _ hc₀; simp only at this; omega
    · rintro ⟨q, h | ⟨hq, h1, h2⟩⟩
      · obtain ⟨e1, -, rfl⟩ := h
        have ha : a = κ := by rw [← hσ₂] at e1; exact (Equiv.injective (Equiv.swap (K' + 1) κ)) e1
        subst ha
        exact ⟨n, (pX _).mpr ⟨_, hκm, by simp [setNodeC]⟩⟩
      · rcases (hcross _).mp hq with hq | e
        · have ha1 : a ≠ K' + 1 := by
            intro e; rw [e, hσ₁] at h1; exact h1 rfl
          have ha2 : a ≠ κ := by
            intro e; rw [e, hσ₂] at hq; have := rXk _ hq; simp only at this; omega
          rw [hσ₃ a ha1 ha2] at hq
          exact ⟨q, (pX _).mpr ⟨_, hq, by simp [setNodeC, ha2]⟩⟩
        · simp only [Prod.mk.injEq] at e; exact absurd e.1 h2
  have hKS : Record.KeySwap Cat K C (r.passRec k) σ :=
    { invol := fun x => Equiv.swap_apply_self _ _ _
      same := ⟨hprC.symm, hexC.symm, by rw [hlenR, hlenC], hcont, hforms.symm⟩
      slots := fun f => by
        rw [readingSlots_eq, readingSlots_eq, hread]
        unfold slotsOf
        rw [List.flatMap_map, List.map_flatMap]
        refine List.flatMap_congr fun it _ => ?_
        simp only [keySwapI, List.map_map, Function.comp_def, RItem.sideCode]
        unfold Record.itemLen
        rw [hprC]
      crossings := fun a q => by
        rw [memR, memC]
        by_cases h1 : a = κ
        · subst h1; rw [hσ₂]
          constructor
          · rintro (⟨-, rfl⟩ | ⟨c, -, -, -, h⟩)
            · exact .inl ⟨rfl, rfl⟩
            · exact absurd rfl h
          · rintro (⟨-, rfl⟩ | ⟨c, hc, e, -, -⟩)
            · exact .inl ⟨rfl, rfl⟩
            · have := rXk c hc; omega
        by_cases h2 : a = K' + 1
        · subst h2; rw [hσ₁]
          constructor
          · rintro (⟨e, -⟩ | ⟨c, hc, e, -, -⟩)
            · omega
            · have := rXk c hc; omega
          · rintro (⟨e, -⟩ | ⟨c, -, -, -, h⟩)
            · omega
            · exact absurd rfl h
        · rw [hσ₃ a h2 h1]
          constructor
          · rintro (⟨e, -⟩ | h)
            · exact absurd e h1
            · exact .inr h
          · rintro (⟨e, -⟩ | h)
            · exact absurd e h2
            · exact .inr h
      readouts := fun a q d => by
        rw [pRd, hrdC, hreads]
        by_cases h1 : a = κ
        · subst h1; rw [hσ₂]
          exact ⟨fun h => absurd rfl (rdr _ _ _ h).1, fun h => absurd rfl (rdr _ _ _ h).2⟩
        by_cases h2 : a = K' + 1
        · subst h2; rw [hσ₁]
          exact ⟨fun h => absurd rfl (rdr _ _ _ h).2, fun h => absurd rfl (rdr _ _ _ h).1⟩
        · rw [hσ₃ a h2 h1]
      sideDual := fun a c => by
        unfold Record.sideDual; rw [hlookC]
      shared := fun q => by
        refine sharedLeaf_of_nodes hprC.symm hexC.symm (fun x => ?_) q
        unfold Record.itemNodes
        simp only [List.mem_append, List.mem_map]
        have hitems : (∃ it ∈ (r.passRec k).allItems, it.node = x) ↔ ∃ it ∈ C.allItems, it.node = x := by
          constructor
          · rintro ⟨it, hit, rfl⟩
            obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading _ it).mp hit
            rw [hread] at hg'
            obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hg'
            exact ⟨it', (mem_allItems_reading _ it').mpr ⟨g, by rw [hlenC, ← hlenR]; exact hg, hit'⟩, rfl⟩
          · rintro ⟨it, hit, rfl⟩
            obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading _ it).mp hit
            refine ⟨keySwapI σ it, (mem_allItems_reading _ _).mpr ⟨g, by rw [hlenR, ← hlenC]; exact hg, ?_⟩, rfl⟩
            rw [hread]; exact List.mem_map_of_mem hg'
        have hcr : (∃ c ∈ Record.crossingItems (r.passRec k), c.2 = x) ↔ ∃ c ∈ Record.crossingItems C, c.2 = x := by
          constructor
          · rintro ⟨⟨a, q⟩, hc, rfl⟩
            rcases (memR a q).mp hc with ⟨-, rfl⟩ | h
            · exact ⟨(K' + 1, n), (memC _ _).mpr (.inl ⟨rfl, rfl⟩), rfl⟩
            · exact ⟨(a, q), (memC _ _).mpr (.inr h), rfl⟩
          · rintro ⟨⟨a, q⟩, hc, rfl⟩
            rcases (memC a q).mp hc with ⟨-, rfl⟩ | h
            · exact ⟨(κ, n), (memR _ _).mpr (.inl ⟨rfl, rfl⟩), rfl⟩
            · exact ⟨(a, q), (memR _ _).mpr (.inr h), rfl⟩
        have hrd : (∃ c ∈ Record.readoutItems (r.passRec k), c.2.1 = x) ↔ ∃ c ∈ Record.readoutItems C, c.2.1 = x := by
          simp only [pRd, hrdC, hreads]
        rw [hitems, hcr, hrd] }
  exact ⟨C, σ, hMI, hKS, hCc⟩

/-- **The pass below a crossing by the inverse passage sends the old occurrences back** (Lemma 14.39 (b)). -/
theorem passRec_occBack_inv (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    {c : ℕ} (hFs : r.FormsSoundOff K Kt c) (hc : (r.passCupFace k).2.2 ≠ c)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    {κ p : ℕ} (hfd : r.passFound k = some (κ, p, true)) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccBack Cat K r.program.length r (r.passRec k) := by
  have hS₀ := passHidden_stageInv (k := k) hS
  have hs₀ := passHidden_spot hs hcn
  have hf₀ : (r.passHidden k).passFresh k = true := passHidden_passFresh
  have hSP₀ := (passRec_stageInv_off hS₀ (passHidden_formsSoundOff (k := k) hFs) hs₀ hc hK hdim PL M).1
  have hR₀ := plusInvCover_passRec_fresh hS₀ hs₀ hf₀ hF htr hCat hNew hK (hWL _) (hOW _) hSP₀ hform hkW
    (passHidden_plusInvCover hP)
  have hpc : r.passPc k = ((r.passWy k).1 ++ [.cat p (r.passWy k).2], κ, (r.passWy k).1.length, false) := by
    unfold Record.passPc; rw [hfd]; rfl
  have hWs : r.passWs k = (r.passWy k).1 ++ [.cat p (r.passWy k).2] := by unfold Record.passWs; rw [hpc]
  have hnode' : r.passNode k = (r.passWy k).1.length := by unfold Record.passNode; rw [hpc]
  have hR₀prog : ((r.passHidden k).passRec k).program = (r.passWy k).1 := by
    rw [passRec_program hs₀.fz_ne, passHidden_passWs]
  set B := ((r.passHidden k).passRec k).pushWords [.cat p (r.passWy k).2] with hBdef
  have hGrow : Record.ProgGrow ((r.passHidden k).passRec k) B := ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hB := plusInvCover_extend hCat hNew hK hSP₀.growInv hGrow hR₀
  have E : Record.ExtOK Cat K ((r.passHidden k).passRec k) B := ⟨hCat, hNew, hK, hSP₀.growInv, hR₀.1.covered, hGrow⟩
  have hBprog : B.program = (r.passWy k).1 ++ [.cat p (r.passWy k).2] := by
    show ((r.passHidden k).passRec k).program ++ _ = _; rw [hR₀prog]
  have hprog : B.program = (r.passRec k).program := by rw [hBprog, passRec_program hs.fz_ne, hWs]
  obtain ⟨⟨m, hm⟩, -, hY, -, -⟩ := passWy_facts hS hs
  obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hfd
  have hkB : ((B.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [List.map_flatMap]; simp only [RTree.passCrossT_keys]
    exact (List.nodup_append.mp ((flatMap_keys_perm_split _).nodup_iff.mp hSP₀.keysNodup)).1
  have hsh₀ : ∀ q < r.program.length, Record.SharedLeaf K B q ↔ Record.SharedLeaf K r q := by
    intro q hq
    have hq₀ : q < ((r.passHidden k).passRec k).program.length := by rw [hR₀prog, hm, List.length_append]; omega
    exact (E.shared hq₀).trans ((passRec_shared_grown hS₀ hs₀ hf₀ q).trans
      ((passGrown_shared hS₀ hs₀ hf₀ hCat hNew hK (passHidden_plusInvCover (Cat := Cat) hP).1.covered hq).trans
        (passHidden_shared q)))
  refine (fun hparts => ?_) (passRec_of_fresh_parts hF hS hs hfd hkW B (r.passWy k).2 hB hprog
    (passRec_exprs_hidden hS hs hcn hfd hkW).symm ?_ ?_ ?_ hkB (passHidden_readouts hS hs hcn) ?_ ?_ ?_ ?_ ?_ ?_)
  · obtain ⟨C, σ, hMI, hKS, hCc⟩ := hparts
    have hhid := passHidden_plusInvCover (Cat := Cat) (k := k) hP
    have o1 : Record.OccBack Cat K r.program.length r (r.passHidden k) := (passHidden_sameDiagramM (k := k) (r := r)).occBack _
    have o2 : Record.OccBack Cat K r.program.length (r.passHidden k) ((r.passHidden k).passRec k) :=
      passRec_occBack_fresh hS₀ hs₀ hf₀ hF htr hCat hNew hK (hWL _) (hOW _) hSP₀ hform hkW hhid
    have hlen₀ : r.program.length ≤ ((r.passHidden k).passRec k).program.length := by
      rw [hR₀prog, hm, List.length_append]; omega
    have hlenB : r.program.length ≤ B.program.length := by rw [hBprog, hm, List.length_append]; simp; omega
    have hn : r.program.length ≤ r.passNode k := by rw [hnode', hm, List.length_append]; omega
    have o3 : Record.OccBack Cat K r.program.length ((r.passHidden k).passRec k) B := (E.oldOccBack hlen₀).1
    have o4 : Record.OccBack Cat K r.program.length B C :=
      ((runIso_merge hMI).oldOccBack fun q hq => ⟨by omega, by omega, by omega⟩).1
    have o5 : Record.OccBack Cat K r.program.length C (r.passRec k) :=
      (hKS.swapRunIso.oldOccBack fun _ _ => trivial).1
    have hCl : r.program.length ≤ C.program.length := by rw [hMI.program]; exact hlenB
    exact (((o1.trans o2 hhid.1.runs le_rfl).trans o3 hR₀.1.runs hlen₀).trans o4 hB.1.runs hlenB).trans o5 hCc.1.runs hCl
  · show ((r.passHidden k).passRec k).forms = _
    rw [passRec_forms hs₀.fz_ne, passRec_forms hs.fz_ne]; rfl
  · show ((r.passHidden k).passRec k).faces = _
    rw [passRec_faces hs₀.fz_ne]; simp only [show ∀ g, (r.passHidden k).passE k g = r.passFreshE k (r.passWy k).2 g from fun g => funext (passHidden_passE g)]; rfl
  · intro x
    show x ∈ ((r.passHidden k).passRec k).trees.flatMap RTree.crossT ↔ _
    rw [(passHidden_passRec_crossT hS hs hcn).mem_iff, List.mem_append, List.mem_singleton]
  · rw [hnode', hBprog]; simp
  · rw [hnode']; exact hY
  · rw [hnode', hm, List.length_append]; omega
  · rw [hnode', hBprog]; simp
  · rw [hprog, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1
  · rw [hnode']
    exact E.absent (by rw [hR₀prog]) (by rw [hBprog]; simp)



/-- **The pass below a crossing by the passage sends the old occurrences back** (Lemma 14.39 (b)). -/
theorem passRec_occBack_pass (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    {c : ℕ} (hFs : r.FormsSoundOff K Kt c) (hc : (r.passCupFace k).2.2 ≠ c)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    {κ p : ℕ} (hfd : r.passFound k = some (κ, p, false)) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccBack Cat K r.program.length r (r.passRec k) := by
  have hS₀ := passHidden_stageInv (k := k) hS
  have hs₀ := passHidden_spot hs hcn
  have hf₀ : (r.passHidden k).passFresh k = true := passHidden_passFresh
  have hSP₀ := (passRec_stageInv_off hS₀ (passHidden_formsSoundOff (k := k) hFs) hs₀ hc hK hdim PL M).1
  have hR₀ := plusInvCover_passRec_fresh hS₀ hs₀ hf₀ hF htr hCat hNew hK (hWL _) (hOW _) hSP₀ hform hkW
    (passHidden_plusInvCover hP)
  set ws := (r.passWy k).1 with hws
  set Y := (r.passWy k).2 with hYdef
  have hpc : r.passPc k = (ws ++ [.dual Y, .cat ws.length p], κ, ws.length + 1, false) := by
    unfold Record.passPc; rw [hfd]; rfl
  have hWs : r.passWs k = ws ++ [.dual Y, .cat ws.length p] := by unfold Record.passWs; rw [hpc]
  have hnode' : r.passNode k = ws.length + 1 := by unfold Record.passNode; rw [hpc]
  have hR₀prog : ((r.passHidden k).passRec k).program = ws := by rw [passRec_program hs₀.fz_ne, passHidden_passWs]
  set A := ((r.passHidden k).passRec k).pushWords [.dual Y, .cat ws.length p] with hAdef
  have hGrow : Record.ProgGrow ((r.passHidden k).passRec k) A := ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hA := plusInvCover_extend hCat hNew hK hSP₀.growInv hGrow hR₀
  have E : Record.ExtOK Cat K ((r.passHidden k).passRec k) A := ⟨hCat, hNew, hK, hSP₀.growInv, hR₀.1.covered, hGrow⟩
  have hAprog : A.program = ws ++ [.dual Y, .cat ws.length p] := by
    show ((r.passHidden k).passRec k).program ++ _ = _; rw [hR₀prog]
  obtain ⟨⟨m, hm⟩, -, hY, -, -⟩ := passWy_facts hS hs
  obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hfd
  have hcrossA : ∀ x, x ∈ A.trees.flatMap RTree.crossT ↔ x ∈ r.trees.flatMap RTree.crossT ∨ x = (r.keyBound, Y, true) := by
    intro x
    show x ∈ ((r.passHidden k).passRec k).trees.flatMap RTree.crossT ↔ _
    rw [(passHidden_passRec_crossT hS hs hcn).mem_iff, List.mem_append, List.mem_singleton]
  have rXk : ∀ x ∈ r.trees.flatMap RTree.crossT, x.1 < r.keyBound := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have h1 : x.1 ∈ t.crossingKeys := by rw [← RTree.passCrossT_keys]; exact List.mem_map_of_mem hxt
    exact lt_keyBound_of_tree r ht (RTree.crossingKeys_sub_keys t _ h1)
  have hkeyA : ∀ t ∈ A.rtrees, ∀ x ∈ t.crossT, x.1 = r.keyBound → x.2.1 = Y ∧ x.2.2 = true := by
    intro t ht x hx e
    rcases (hcrossA x).mp (List.mem_flatMap.mpr ⟨t, ht, hx⟩) with h | rfl
    · have := rXk x h; omega
    · exact ⟨rfl, rfl⟩
  have hfacesA : A.faces = r.faces.map fun f => (f.1, f.1.map (r.passFreshE k Y f),
      if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2) := by
    show ((r.passHidden k).passRec k).faces = _
    rw [passRec_faces hs₀.fz_ne]; simp only [show ∀ g, (r.passHidden k).passE k g = r.passFreshE k (r.passWy k).2 g from fun g => funext (passHidden_passE g)]; rfl
  have H : A.FlipSpot r.keyBound Y ws.length :=
    { backward := by rw [hAprog, ← hWs]; exact (passWs_facts hS hs).2.1
      node := by rw [hAprog]; simp
      word := by
        have e : A.program = (ws ++ [.dual Y]) ++ [.cat ws.length p] := by rw [hAprog]; simp
        rw [e, WordProgram.word_append (ws ++ ([.dual Y] : WordProgram)) ([.cat ws.length p] : WordProgram) (i := ws.length)
          (by simp),
          WordProgram.word_append (ws ++ ([.dual Y] : WordProgram)) ([.cat ws.length p] : WordProgram) (i := Y)
          (Nat.lt_of_lt_of_le hY (by simp [hws])),
          word_snoc, WordProgram.word_append ws ([.dual Y] : WordProgram) hY]
        rfl
      lt := by rw [hAprog]; simp
      plt := hY
      keys := hSP₀.keysNodup
      key := fun t ht => RTree.keyAt_of_crossT (hkeyA t ht)
      inv := by
        obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp ((hcrossA _).mpr (.inr rfl))
        refine ⟨t, ht, ?_⟩
        rw [RTree.invOf_eq_lookup, RTree.passCrossInvs_crossT]
        refine lookup_eq_true_of ⟨true, List.mem_map.mpr ⟨_, hxt, rfl⟩⟩ fun x hx e => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hkeyA t ht y hy e).2
      items := fun it hit hk _ => by
        obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
        rw [hfacesA] at hg
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hits
        rcases passFreshE_keys hS hs hkW Y hf hi it hit with h | h
        · omega
        · exact h.2.2
      faceItems := fun f hf it hit => by
        unfold Record.faceReading at hit
        exact List.mem_flatMap.mpr ⟨f, hf, (List.reverse_perm _).flatten.subset hit⟩ }
  have hAbs := E.absent (q := ws.length) (by rw [hR₀prog]) (by rw [hAprog]; simp)
  have hB := H.plusInvCover hF hAbs hA
  set B := A.renameKey r.keyBound ws.length with hBdef
  have hprog : B.program = (r.passRec k).program := by
    show A.program = _; rw [hAprog, passRec_program hs.fz_ne, hWs]
  have hkB : ((B.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [Record.trees_renameKey, List.flatMap_map]
    simp only [RTree.flipKey_crossT, ← List.map_flatMap, List.map_map]
    have : (Prod.fst ∘ passFlipC r.keyBound ws.length) = Prod.fst := by
      funext x; simp only [Function.comp, passFlipC]; split <;> simp_all
    rw [List.map_flatMap, this, ← List.map_flatMap]
    rw [List.map_flatMap]; simp only [RTree.passCrossT_keys]
    exact (List.nodup_append.mp ((flatMap_keys_perm_split _).nodup_iff.mp hSP₀.keysNodup)).1
  have hsh₀ : ∀ q < r.program.length, Record.SharedLeaf K B q ↔ Record.SharedLeaf K r q := by
    intro q hq
    have hq₀ : q < ((r.passHidden k).passRec k).program.length := by
      rw [hR₀prog, hws, hm, List.length_append]; omega
    exact (H.shared_rename q).trans ((E.shared hq₀).trans ((passRec_shared_grown hS₀ hs₀ hf₀ q).trans
      ((passGrown_shared hS₀ hs₀ hf₀ hCat hNew hK (passHidden_plusInvCover (Cat := Cat) hP).1.covered hq).trans
        (passHidden_shared q))))
  refine (fun hparts => ?_) (passRec_of_fresh_parts hF hS hs hfd hkW B ws.length hB hprog
    (passRec_exprs_hidden hS hs hcn hfd hkW).symm ?_ ?_ ?_ hkB ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · obtain ⟨C, σ, hMI, hKS, hCc⟩ := hparts
    have hhid := passHidden_plusInvCover (Cat := Cat) (k := k) hP
    have o1 : Record.OccBack Cat K r.program.length r (r.passHidden k) := (passHidden_sameDiagramM (k := k) (r := r)).occBack _
    have o2 : Record.OccBack Cat K r.program.length (r.passHidden k) ((r.passHidden k).passRec k) :=
      passRec_occBack_fresh hS₀ hs₀ hf₀ hF htr hCat hNew hK (hWL _) (hOW _) hSP₀ hform hkW hhid
    have hws' : ws.length = r.program.length + m.length := by rw [hws, hm, List.length_append]
    have hlen₀ : r.program.length ≤ ((r.passHidden k).passRec k).program.length := by rw [hR₀prog]; omega
    have hlenA : r.program.length ≤ A.program.length := by rw [hAprog, List.length_append]; omega
    have hn : r.program.length ≤ r.passNode k := by rw [hnode']; omega
    have o3 : Record.OccBack Cat K r.program.length ((r.passHidden k).passRec k) A := (E.oldOccBack hlen₀).1
    have o3' : Record.OccBack Cat K r.program.length A B :=
      ((H.runIso hF hAbs).oldOccBack fun q hq => ⟨by omega, by omega⟩).1
    have hlenB : r.program.length ≤ B.program.length := hlenA
    have o4 : Record.OccBack Cat K r.program.length B C :=
      ((runIso_merge hMI).oldOccBack fun q hq => ⟨by omega, by omega, by omega⟩).1
    have o5 : Record.OccBack Cat K r.program.length C (r.passRec k) :=
      (hKS.swapRunIso.oldOccBack fun _ _ => trivial).1
    have hCl : r.program.length ≤ C.program.length := by rw [hMI.program]; exact hlenB
    exact ((((o1.trans o2 hhid.1.runs le_rfl).trans o3 hR₀.1.runs hlen₀).trans o3' hA.1.runs hlenA).trans o4
      hB.1.runs hlenB).trans o5 hCc.1.runs hCl
  · show ((r.passHidden k).passRec k).forms = _
    rw [passRec_forms hs₀.fz_ne, passRec_forms hs.fz_ne]; rfl
  · show A.faces.map _ = _
    rw [hfacesA, List.map_map]
    refine List.map_congr_left fun f hf => ?_
    simp only [Function.comp_apply, List.map_map, Prod.mk.injEq, and_true, true_and]
    exact List.map_congr_left fun i hi => passFreshE_rename hS hs hkW Y ws.length hf hi
  · intro x
    rw [Record.trees_renameKey, List.flatMap_map]
    simp only [RTree.flipKey_crossT, ← List.map_flatMap, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (hcrossA y).mp hy with h | rfl
      · have := rXk y h
        left; unfold passFlipC; rw [if_neg (by omega)]; exact h
      · right; simp [passFlipC]
    · rintro (h | rfl)
      · refine ⟨x, (hcrossA x).mpr (.inl h), ?_⟩
        have := rXk x h
        unfold passFlipC; rw [if_neg (by omega)]
      · exact ⟨_, (hcrossA _).mpr (.inr rfl), by simp [passFlipC]⟩
  · intro x; rw [Record.readoutItems_renameKey]; exact passHidden_readouts hS hs hcn x
  · rw [hnode']; show A.program.getD _ _ = _; rw [hAprog]; simp
  · rw [hnode']; omega
  · rw [hnode']
    have h1 : ws.length = r.program.length + m.length := by rw [hws, hm, List.length_append]
    omega
  · rw [hnode']; show _ < A.program.length; rw [hAprog]; simp
  · rw [hprog, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1
  · rw [hnode']
    have hq : ws.length + 1 < A.program.length := by rw [hAprog]; simp
    have hA2 := E.absent (q := ws.length + 1) (by rw [hR₀prog]; omega) hq
    exact ⟨fun pp x hx => hA2.1 pp x ((H.wOcc_iff hF hq (by omega) pp x).mp hx),
      fun X hX => hA2.2 X ((H.wBlock_iff hF hq (by omega) X).mp hX)⟩



end SymPlGH.Paper.Section14Record
