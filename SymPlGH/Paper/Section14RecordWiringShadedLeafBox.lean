module

public import SymPlGH.Paper.Section14RecordWiringShadedLeafSeries
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsBox
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTreeStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedRuns

/-!
# The occurrences of the old nodes through the box of the closed tree of the leaf (Lemma 14.39 (d), proof of
Lemma 14.23)

From the record before the box to the record after it the row of the box has five links (the head of the file of
`slBoxStage_holds`): the closed tree of the leaf made one tree (a re-rooting) and put into the box
(`slTreeBoxed_oldOccs_holds`, from `Record.treeBoxed_oldOccs`: a transfer of runs whose old nodes are those below the
cutoff and the letters), the cups of `W` absorbed (`Record.slUncups_oldOccs`: two chains of cups and blocks of
crossings taken away), the box regrouped along its output list (`slRegroupOccs_holds`: every occurrence in the
regrouped box of a node below the program of the coarse box goes back to one in the box), the fresh crossings re-noded
(`Record.slRegrouped_oldOccs`, a renaming of the letters) and the expressions of the cups dropped
(`Record.slRenoded_drop_oldOccs`, the same diagram). Along each the old nodes, those below the program of the record
before the move, occur only where they occurred (the statement `SLBoxOccs`, `slBoxOccs_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

section TreeBoxedOcc

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r : Record} {i root : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}

/-- **A tree put into a box, as a record: the old nodes occur only where they occurred**, from a record keeping the
runs of the diagram, the nodes below `n` taken as old, `n` at most the cutoff `n₀`. -/
theorem treeBoxed_oldOccs {π : TPt → TPt} (hi : r.vertexTrees[i]? = some (root, t))
    (hkeys : (r.trees.flatMap RTree.keys).Nodup) (hslot : SlotOK r t) (hback : Backward r.program)
    (hread : ∀ f, f < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode)
    (hinj : ∀ j j', j < t.ritems.length → j' < t.ritems.length → kf j = kf j' → j = j')
    (hfk : ∀ j, j < t.ritems.length → kf j ∉ r.trees.flatMap RTree.keys)
    (hfr : ∀ j, j < t.ritems.length → ∀ f, f < r.faces.length →
      ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ≠ kf j)
    (htangle : Tangle (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0 π)
    (hsrc : (runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length = 0)
    (htgt : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length =
      mapTreeLen Cat r.program t)
    (hpair : ∀ j, j < mapTreeLen Cat r.program t → (match mapTreePart Cat r.program t j with
      | some j' => π (.t j) = .t j'
      | none => ∃ x, π (.t j) = .e x))
    (hla : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r)
    {ta : List Item} (hlm : (r.treeBoxed i t kf c).exprLegs K c = some ([], ta))
    (hw : itemsWord r.program ta = mapTreeWord r.program t)
    (hnodes : ∀ p, p ∈ Record.itemNodes (r.treeBoxed i t kf c) ↔ p ∈ Record.itemNodes r)
    (codes : PlusRunInvW Cat K r → ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c)
        (Record.faceContent (r.treeBoxed i t kf c) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c) (Record.faceContent (r.treeBoxed i t kf c) f')) →
      f < (r.treeBoxed i t kf c).faces.length → f' < (r.treeBoxed i t kf c).faces.length → e.2.1 = e'.2.1 →
      f = f' ∧ e = e')
    {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hB : PlusRunInvW Cat K r → Record.TreeBox Cat K r (r.treeBoxed i t kf c) t kf π →
      Record.TreeBoxBlocks Cat K r (r.treeBoxed i t kf c) t kf n₀)
    (newLetters : ∀ q, n₀ ≤ q → (∃ c o, r.program.getD q .empty = .letter c o) →
      ∀ p x, ¬ Record.WOcc Cat K (r.treeBoxed i t kf c) q p x)
    (hr : PlusRunInvW Cat K r) {n : ℕ} (hn : n ≤ n₀) :
    Record.OldOccs Cat K n r (r.treeBoxed i t kf c) := by
  have H := treeBoxed_treeBox (Cat := Cat) (K := K) (c := c) hi hkeys hslot hback hread hinj hfk hfr htangle hsrc htgt
    hpair
  have hcont : Record.faceContent (r.treeBoxed i t kf c) r.faces.length = c := by
    unfold Record.faceContent; rw [treeBoxed_getD_box]
  have hnd : ∀ j, j < t.ritems.length → (tItem t j).node < r.program.length := fun j hj =>
    slotOK_ritems_lt t hslot _ (tItem_mem hj)
  have hE' : Record.ExpOK Cat K (r.treeBoxed i t kf c) := ⟨hE.listed, hE.old, hE.typed,
    by unfold Record.Covered; exact hE.cov⟩
  have T := H.tbRunTransferL
    (fun j hj => treeBoxed_lookup_fresh hi hinj hfk hj)
    (fun κ hκ hf => treeBoxed_lookup_old hi hκ hf) hnd hla htr hE' (by rw [hcont]; exact hlm) hw hnodes (codes hr) hn₀
    (hB hr H) hr (fun q hq hl p x => newLetters q hq hl p x)
  exact T.oldOccs fun q hq => .inl (by omega)

end TreeBoxedOcc

section UncupsOcc

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The cups of `W` absorbed, for the leaf at `x`: the old nodes occur only where they occurred.** -/
theorem slUncups_x_oldOccs (F : SLUncupFacts Cat K ops scale r R d N) (hs : r.graph.slSide d = false) (nb : ℕ) :
    Record.OldOccs Cat K nb (r.slTreeBoxed ops scale R d N) (r.slUncupped ops scale R d N) := by
  set P0 := r.slPreBox ops R d with hP0
  set S := r.slTreeRec ops R d with hS
  set t := r.slTu₀ d with ht
  set kf := r.slBoxKf ops R d with hkf
  set iW := r.slIW d with hiW
  set nV := r.slNVb d with hnV
  set a := (r.slLI d).length with ha
  set b := (r.slB2 d).length with hb
  set bnd := P0.sbKeyBound with hbnd
  set cI := r.slCI ops R d with hcI
  set cL := (r.slCupExprs ops R d).2 with hc_l
  set c0 := (r.slRf₂ ops d).2.node with hc0
  set Ip := r.sbIPieces d with hIp
  set Lp := r.sbLeftPieces d with hLp
  have hfl : P0.faces.length = r.faces.length := slPreBox_faces_length ops r R d
  have hW : iW < r.faces.length := F.hW
  have hW' : iW < P0.faces.length := by rw [hfl]; exact hW
  have hSW : iW < S.faces.length := hW'
  -- the items of the closed tree
  have htx : t.ritems = r.slBoxV d ++ r.slLI d ++ r.slB2 d := by rw [F.htu]; simp [slTuG, hs]
  have hn : t.ritems.length = nV + a + b := by rw [htx]; simp only [List.length_append]; rfl
  have hperm : (r.slPreRead d).Perm ((r.slBoxV d ++ r.slLI d ++ r.slB2 d) ++
      (r.slFL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slNI d)) := by
    rw [slPreRead_blocks_x r d hs]
    have := List.Perm.append_left (r.slBoxV d ++ r.slLI d)
      (List.perm_append_comm (l₁ := r.slFL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slNI d) (l₂ := r.slB2 d))
    simpa only [List.append_assoc] using this
  have twin : ∀ {f : ℕ}, f < P0.faces.length → ∀ {it : RItem},
      it ∈ Record.faceReading (P0.faces.getD f ([], [], 0)) → it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, itemKC it' = itemKC it := fun {_} hf {_} hit hκ =>
    slTwin ops r R d F.hidx F.hdarts F.hE F.hkeys F.hitems hf hit hκ
  obtain ⟨hout, hnd, hsub⟩ := slOut_W ops r R d hW F.hWF.keyed hperm htx twin
  have houtO := slOut_other ops r R d hW F.hWF.keyed hsub twin
  have hS0 := slTreeBoxed_eq_stage ops scale r R d N (List.getElem?_eq_some_iff.mp F.hidx).1 hW houtO
  have hrd := slBoxedRead_x ops r R d hs F.htu hnd hout
  -- the keys
  have hkfi : ∀ x y, kf x = kf y → x = y := fun x y h => by simp only [hkf, slBoxKf] at h; omega
  have hge : ∀ j, bnd ≤ kf j := slFreshKey_ge ops r R d
  have holdK : ∀ it ∈ r.slPreRead d, it.key < bnd := fun it h =>
    slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (g := iW)
      (by rw [slPreBox_reading_W ops r R d hW]; exact h))
  have oldF : ∀ (rem : List ℕ) (it : RItem), it.key < bnd → it.key ∉ rem.map kf := fun rem it h hm => by
    obtain ⟨j, -, e⟩ := List.mem_map.mp hm
    have := hge j; omega
  have nkF : ∀ (o m : ℕ) (rem : List ℕ), (∀ i < m, o + i ∉ rem) → ∀ it,
      it ∈ r.slNK ops R d o m ∨ it ∈ r.slFK ops R d o m → it.key ∉ rem.map kf := by
    intro o m rem hr it h hm
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hm
    have hk : ∃ i < m, it.key = kf (o + i) := by
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := mem_slNK ops r R d h; exact ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_slFK ops r R d h; exact ⟨i, hi, rfl⟩
    obtain ⟨i, hi, hk⟩ := hk
    rw [hk] at e
    exact hr i hi (hkfi _ _ e ▸ hj)
  have hO : ∀ f < S.faces.length, f ≠ iW → ∀ it ∈ Record.faceReading (S.faces.getD f ([], [], 0)), it.key < bnd :=
    fun f _ _ it h => slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (r := P0) h)
  have hmemR : ∀ it, it ∈ r.slFL d ∨ it ∈ r.slBoxSg d ∨ it ∈ r.slBoxM d ∨ it ∈ r.slNI d ∨ it ∈ r.slLI d ∨
      it ∈ r.slB2 d ∨ it ∈ r.slBoxV d → it ∈ r.slPreRead d := by
    intro it h; rw [slPreRead_blocks_x r d hs]; simp only [List.mem_append]; tauto
  -- the contents
  obtain ⟨T₁, T₂, hcut, hT₁, hT₂⟩ := F.cut
  have hcut' : P0.exprLegs K c0 = some ([], (T₁ ++ T₂) ++ []) := by rw [List.append_nil]; exact hcut
  have hposI : r.slPosI R d = (itemsWord R.program (T₁ ++ T₂)).length := by
    simp only [slPosI, hs, Bool.false_eq_true, ↓reduceIte, itemsWord_app, List.length_append, hT₁, hT₂,
      sbItemsLen_append]
    omega
  have hposL : r.slPosL R d = (itemsWord R.program T₁).length := by
    simp only [slPosL, hs, Bool.false_eq_true, ↓reduceIte, hT₁]
  obtain ⟨hlI, hlL, hgI, hgL⟩ := slCupContents ops r R d F.hWF F.hl F.hold F.hWN F.hc0 F.hpn hcut' hposI
    (C := T₁) (D := T₂ ++ fwdItems Ip ++ dualRevItems Ip) (by simp only [List.append_assoc, List.append_nil]; rfl) hposL
  have hT := F.hWF.typed
  have hinT : ∀ it ∈ T₁ ++ T₂, it.InProgram R.program := by
    obtain ⟨cs, ct, hce, -, -, hin⟩ := hT _ (exprLegs_lt hcut)
    rw [hcut] at hce; cases hce
    exact fun it hit => hin it (by simpa using hit)
  have hpI : ∀ y ∈ Ip, y < R.program.length := fun y hy => F.hpn y (List.mem_append_left _ hy)
  have hpL : ∀ y ∈ Lp, y < R.program.length := fun y hy => F.hpn y (List.mem_append_right _ hy)
  obtain ⟨hfI, hdI⟩ := inProgram_pieces hpI
  obtain ⟨hfL, hdL⟩ := inProgram_pieces hpL
  -- the words, block by block
  obtain ⟨tW, htW, hwW⟩ := F.hWF.words iW hW'
  rw [slPreBox_content_W ops r R d hW, hlL] at htW
  cases htW
  rw [slPreBox_reading_W ops r R d hW, slPreRead_blocks_x r d hs] at hwW
  have wlen : ∀ l : List RItem, ((l.map (r.slRl d)).flatMap P0.itemWord).length = sbItemsLen R.program l :=
    fun l => wordLen_map_relabel P0 _ _ l
  have hVd : r.slBoxV d = (r.slSegU d ++ r.sbSide2b d false).map (r.slRl d) := by simp [slBoxV, hs]
  have lV : ((r.slBoxV d).flatMap P0.itemWord).length = (itemsWord R.program T₁).length := by
    rw [hVd, wlen, sbItemsLen_append, hT₁, sbItemsLen_append, F.hFa]; simp [hs]
  have lLI : ((r.slLI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Lp)).length := by
    rw [wlen, F.hFb]
  have lFL : ((r.slFL d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Lp)).length := by
    rw [wlen, len_dualRev, F.hFb, F.hFc]
  have lB2 : ((r.slB2 d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Ip)).length := by
    rw [wlen, len_dualRev, F.hFf, sbItemsLen_side2b, F.hFa]
  have lNI : ((r.slNI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Ip)).length := by
    rw [wlen, F.hFf, F.hFe]
  simp only [itemsWord_app, List.flatMap_append, List.append_assoc] at hwW
  obtain ⟨E1, hwW⟩ := List.append_inj hwW lV.symm
  obtain ⟨E2, hwW⟩ := List.append_inj hwW lLI.symm
  obtain ⟨E3, hwW⟩ := List.append_inj hwW lFL.symm
  have E4 : itemsWord R.program (T₂ ++ fwdItems Ip ++ dualRevItems Ip) =
      (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slB2 d).flatMap P0.itemWord := by
    simp only [itemsWord_app, List.flatMap_append, List.append_assoc]; exact hwW
  have hwW' : itemsWord R.program T₂ ++ (itemsWord R.program (fwdItems Ip) ++ itemsWord R.program (dualRevItems Ip)) =
      ((r.slBoxSg d).flatMap P0.itemWord ++ (r.slBoxM d).flatMap P0.itemWord) ++
        ((r.slNI d).flatMap P0.itemWord ++ (r.slB2 d).flatMap P0.itemWord) := by
    simp only [List.append_assoc]; exact hwW
  obtain ⟨E5, hwW''⟩ := List.append_inj' hwW' (by simp [lNI, lB2])
  obtain ⟨E6, E7⟩ := List.append_inj hwW'' lNI.symm
  -- the counts
  have cnt : ∀ {l : List Item} {l' : List RItem}, (∀ it ∈ l, it.InProgram R.program) →
      itemsWord R.program l = l'.flatMap P0.itemWord →
      Cat.pLen R.program (Cat.ports R.program l) = (Record.itemSlots Cat S l').length :=
    fun hl hw => pLen_eq_slots (S := S) (Pb := P0) rfl hl hw
  have ndV : (r.slNK ops R d 0 nV).map RItem.node = (r.slBoxV d).map RItem.node :=
    slNK_nodes ops r R d (A := []) (C := r.slLI d ++ r.slB2 d) (by rw [htx]; simp)
  have ndLI : (r.slNK ops R d nV a).map RItem.node = (r.slLI d).map RItem.node :=
    slNK_nodes ops r R d (A := r.slBoxV d) (C := r.slB2 d) htx
  have ndB2 : (r.slNK ops R d (nV + a) b).map RItem.node = (r.slB2 d).map RItem.node := by
    have := slNK_nodes ops r R d (A := r.slBoxV d ++ r.slLI d) (B := r.slB2 d) (C := []) (by rw [htx]; simp)
    rw [List.length_append] at this
    exact this
  have ctagS : Record.nodeTagged Cat K S = Record.nodeTagged Cat K P0 := nodeTagged_congr rfl rfl
  have inA : ∀ {l l' : List Item}, (∀ it ∈ l, it.InProgram R.program) → (∀ it ∈ l', it.InProgram R.program) →
      ∀ it ∈ l ++ l', it.InProgram R.program := fun h h' it hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact h it hit
    · exact h' it hit
  have inT₁ : ∀ it ∈ T₁, it.InProgram R.program := fun it h => hinT it (List.mem_append_left _ h)
  have inT₂ : ∀ it ∈ T₂, it.InProgram R.program := fun it h => hinT it (List.mem_append_right _ h)
  have eSrc1 : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem nV a) false
      (r.slNK ops R d 0 nV) (r.slFL d) (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b)
      (r.slFK ops R d (nV + a) b) (r.slFK ops R d 0 nV) cL (r.slCB ops scale d N) =
      r.slTreeBoxed ops scale R d N := by
    rw [hS0, hrd]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far, hn, slFK_add]
    simp only [uncupHalves, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rfl
  -- the first step: the cups of the trees of the left side
  have H1 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (List.range t.ritems.length) (slRem nV a) bnd false (r.slNK ops R d 0 nV) (r.slFL d)
    (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b) (r.slFK ops R d (nV + a) b)
    (r.slFK ops R d 0 nV) cL cI (r.slCB ops scale d N) (T₁, T₂ ++ fwdItems Ip ++ dualRevItems Ip) Lp hSW
    (fun j hj => by rw [mem_slRem] at hj; simp; omega) (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => nkF (nV + a) b _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => nkF (nV + a) b _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgL)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hlI 0).2)
    ((cnt inT₁ E1).trans (slots_of_nodes S ndV.symm))
    ((cnt (inA (inA inT₂ hfI) hdI) E4).trans (slots_of_nodes S (by simp only [List.map_append, ndB2])))
    ((pLen_dualRev hpL).symm.trans (cnt hdL E3))
    (by
      rw [freshKs_near, slots_of_nodes S ndLI]
      exact (cnt hfL E2).symm.trans ((pLen_dualRev hpL).symm.trans (cnt hdL E3)))
    (fun f hf => by
      rw [eSrc1]
      exact slTreeBoxed_tgtLen ops scale r R d N F.hWF F.hl F.hold F.hback F.hslot F.htgt f hf)
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have hnV' : nV = (r.slBoxV d).length := rfl
      have ha' : a = (r.slLI d).length := rfl
      have hj' : j = (r.slBoxV d).length + (j - nV) := by omega
      rw [hj', tItem_block htx (i := j - nV) (by omega)] at hR
      have hmem : (r.slLI d)[j - nV]'(by omega) ∈ r.slLI d := List.getElem_mem _
      obtain ⟨it, hit, he⟩ := List.mem_map.mp hmem
      rw [← he, relabel_node] at hR
      obtain ⟨it', hit', hR'⟩ := F.hreachL it hit q c o hco hR
      refine ⟨(r.slRl d it').node, itemNodes_stage_B ?_, by rw [relabel_node]; exact hR'⟩
      simp only [List.mem_append]
      exact .inl (.inr (List.mem_map_of_mem hit')))
  have eTgt1 : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem nV a)
      (r.slNK ops R d 0 nV) (r.slFL d) (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b)
      (r.slFK ops R d (nV + a) b) (r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) =
      r.slLeftUncupped ops scale R d N := by
    simp only [slLeftUncupped, hs, Bool.false_eq_true, ↓reduceIte]
    rfl
  have eMid : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf (keepIdx (List.range t.ritems.length) (slRem nV a))
      (slRem (nV + a) b) true (r.slNK ops R d 0 nV ++ r.slBoxSg d ++ r.slBoxM d) (r.slNI d) [] []
      (r.slFL d ++ r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) =
      Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem nV a)
      (r.slNK ops R d 0 nV) (r.slFL d) (r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slNK ops R d (nV + a) b)
      (r.slFK ops R d (nV + a) b) (r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) := by
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far]
    simp only [uncupHalves, ↓reduceIte, List.append_assoc, List.append_nil, List.nil_append]
  have eEnd : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (keepIdx (List.range t.ritems.length) (slRem nV a))
      (slRem (nV + a) b) (r.slNK ops R d 0 nV ++ r.slBoxSg d ++ r.slBoxM d) (r.slNI d) [] []
      (r.slFL d ++ r.slFK ops R d 0 nV) c0 (r.slCB ops scale d N) = r.slUncupped ops scale R d N := by
    rw [slUncupped_eq_stage, slVNear_eq, slVFar_eq, slBoxCr_x r d hs]
    have h0 : r.slNV₀ d = nV := F.hnV
    have hk : keepIdx (keepIdx (List.range t.ritems.length) (slRem nV a)) (slRem (nV + a) b) = List.range nV := by
      rw [hn, keep_range_mid, keep_after_mid]
    rw [h0]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [hk]
    simp only [List.append_assoc, List.append_nil, List.nil_append]
    rfl
  have hB2 : ∀ it ∈ r.slB2 d, ∃ k < nV, (tItem t k).node = it.node := by
    intro it h
    have htV : t.ritems = [] ++ r.slBoxV d ++ (r.slLI d ++ r.slB2 d) := by rw [htx]; simp
    unfold slB2 sbSide2b at h
    have hVd' := hVd
    unfold sbSide2b at hVd'
    cases hsI : (r.sbParts d).sI.1 with
    | none => rw [hsI] at h; simp at h
    | some p =>
      rw [hsI] at h hVd'
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      have hk : (r.slSegU d).length < (r.slBoxV d).length := by rw [hVd']; simp
      refine ⟨(r.slSegU d).length, hk, ?_⟩
      have := tItem_block htV (i := (r.slSegU d).length) hk
      simp only [List.length_nil, Nat.zero_add] at this
      rw [this]
      simp only [hVd', List.map_append, List.map_cons, List.map_nil]
      rw [List.getElem_append_right (by simp)]
      simp [relabel_node]
  -- the second step: the cups of the string of `I`
  have H2 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (keepIdx (List.range t.ritems.length) (slRem nV a)) (slRem (nV + a) b) bnd true
    (r.slNK ops R d 0 nV ++ r.slBoxSg d ++ r.slBoxM d) (r.slNI d) [] [] (r.slFL d ++ r.slFK ops R d 0 nV)
    cI c0 (r.slCB ops scale d N) (T₁ ++ T₂, []) Ip hSW
    (fun j hj => by
      rw [mem_slRem] at hj
      simp only [keepIdx, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_slRem]
      omega)
    (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgI)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hcut' 0).2)
    ((cnt (l' := r.slBoxV d ++ r.slBoxSg d ++ r.slBoxM d) hinT (by
        rw [itemsWord_app]
        exact (congrArg₂ (· ++ ·) E1 E5).trans (by simp only [List.flatMap_append, List.append_assoc]; rfl))).trans
      (slots_of_nodes S (by simp only [List.map_append, ndV])))
    (cnt (l := []) (l' := []) (fun _ h => absurd h (List.not_mem_nil)) rfl)
    (cnt hfI E6)
    (by
      rw [freshKs_near, slots_of_nodes S ndB2]
      exact (cnt hdI E7).symm.trans ((pLen_dualRev hpI).trans (cnt hfI E6)))
    (fun f hf => by
      rw [eMid]
      exact H1.tgtLen' f (by simpa [Record.boxStage] using hf))
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have hnV' : nV = (r.slBoxV d).length := rfl
      have ha' : a = (r.slLI d).length := rfl
      have hb' : b = (r.slB2 d).length := rfl
      have htB : t.ritems = (r.slBoxV d ++ r.slLI d) ++ r.slB2 d ++ [] := by rw [htx]; simp
      have hj' : j = (r.slBoxV d ++ r.slLI d).length + (j - (nV + a)) := by simp only [List.length_append]; omega
      rw [hj', tItem_block htB (i := j - (nV + a)) (by omega)] at hR
      obtain ⟨k, hk, hkn⟩ := hB2 _ (List.getElem_mem _)
      refine ⟨_, itemNodes_stage_W hSW (it := ⟨kf (0 + k), some false, (tItem t (0 + k)).node⟩) ?_, ?_⟩
      · simp only [List.mem_append]
        exact .inl (.inl (.inl (slNK_mem ops r R d hk)))
      · simp only [Nat.zero_add, hkn]; exact hR)
  have O1 : Record.OldOccs Cat K nb (r.slTreeBoxed ops scale R d N) (r.slLeftUncupped ops scale R d N) :=
    eSrc1 ▸ eTgt1 ▸ H1.oldOccs
  have O2 : Record.OldOccs Cat K nb (r.slLeftUncupped ops scale R d N) (r.slUncupped ops scale R d N) :=
    eTgt1 ▸ eEnd ▸ eMid ▸ H2.oldOccs
  exact O1.trans O2

/-- **The cups of `W` absorbed, for the leaf at `y`: the old nodes occur only where they occurred.** -/
theorem slUncups_y_oldOccs (F : SLUncupFacts Cat K ops scale r R d N) (hs : r.graph.slSide d = true) (nb : ℕ) :
    Record.OldOccs Cat K nb (r.slTreeBoxed ops scale R d N) (r.slUncupped ops scale R d N) := by
  set P0 := r.slPreBox ops R d with hP0
  set S := r.slTreeRec ops R d with hS
  set t := r.slTu₀ d with ht
  set kf := r.slBoxKf ops R d with hkf
  set iW := r.slIW d with hiW
  set nV := r.slNVb d with hnV
  set a := (r.slNI d).length with ha
  set b := (r.slFL d).length with hb
  set bnd := P0.sbKeyBound with hbnd
  set cI := r.slCI ops R d with hcI
  set cL := (r.slCupExprs ops R d).2 with hc_l
  set c0 := (r.slRf₂ ops d).2.node with hc0
  set Ip := r.sbIPieces d with hIp
  set Lp := r.sbLeftPieces d with hLp
  have hfl : P0.faces.length = r.faces.length := slPreBox_faces_length ops r R d
  have hW : iW < r.faces.length := F.hW
  have hW' : iW < P0.faces.length := by rw [hfl]; exact hW
  have hSW : iW < S.faces.length := hW'
  have hnV' : nV = (r.slBoxV d).length := rfl
  have ha' : a = (r.slNI d).length := rfl
  have hb' : b = (r.slFL d).length := rfl
  -- the items of the closed tree
  have hty : t.ritems = r.slBoxV d ++ r.slNI d ++ r.slFL d := by rw [F.htu]; simp [slTuG, hs]
  have hn : t.ritems.length = nV + a + b := by rw [hty]; simp only [List.length_append]; rfl
  have hperm : (r.slPreRead d).Perm ((r.slBoxV d ++ r.slNI d ++ r.slFL d) ++
      (r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slLI d)) := by
    rw [slPreRead_blocks_y r d hs]
    have := List.Perm.append_left (r.slBoxV d ++ r.slNI d)
      (List.perm_append_comm (l₁ := r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slLI d) (l₂ := r.slFL d))
    simpa only [List.append_assoc] using this
  have twin : ∀ {f : ℕ}, f < P0.faces.length → ∀ {it : RItem},
      it ∈ Record.faceReading (P0.faces.getD f ([], [], 0)) → it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, itemKC it' = itemKC it := fun {_} hf {_} hit hκ =>
    slTwin ops r R d F.hidx F.hdarts F.hE F.hkeys F.hitems hf hit hκ
  obtain ⟨hout, hnd, hsub⟩ := slOut_W ops r R d hW F.hWF.keyed hperm hty twin
  have houtO := slOut_other ops r R d hW F.hWF.keyed hsub twin
  have hS0 := slTreeBoxed_eq_stage ops scale r R d N (List.getElem?_eq_some_iff.mp F.hidx).1 hW houtO
  have hrd := slBoxedRead_y ops r R d hs F.htu hnd hout
  -- the keys
  have hkfi : ∀ x y, kf x = kf y → x = y := fun x y h => by simp only [hkf, slBoxKf] at h; omega
  have hge : ∀ j, bnd ≤ kf j := slFreshKey_ge ops r R d
  have holdK : ∀ it ∈ r.slPreRead d, it.key < bnd := fun it h =>
    slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (g := iW)
      (by rw [slPreBox_reading_W ops r R d hW]; exact h))
  have oldF : ∀ (rem : List ℕ) (it : RItem), it.key < bnd → it.key ∉ rem.map kf := fun rem it h hm => by
    obtain ⟨j, -, e⟩ := List.mem_map.mp hm
    have := hge j; omega
  have nkF : ∀ (o m : ℕ) (rem : List ℕ), (∀ i < m, o + i ∉ rem) → ∀ it,
      it ∈ r.slNK ops R d o m ∨ it ∈ r.slFK ops R d o m → it.key ∉ rem.map kf := by
    intro o m rem hr it h hm
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hm
    have hk : ∃ i < m, it.key = kf (o + i) := by
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := mem_slNK ops r R d h; exact ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_slFK ops r R d h; exact ⟨i, hi, rfl⟩
    obtain ⟨i, hi, hk⟩ := hk
    rw [hk] at e
    exact hr i hi (hkfi _ _ e ▸ hj)
  have hO : ∀ f < S.faces.length, f ≠ iW → ∀ it ∈ Record.faceReading (S.faces.getD f ([], [], 0)), it.key < bnd :=
    fun f _ _ it h => slPreBox_item_lt ops r R d (mem_allItems_of_faceReading (r := P0) h)
  have hmemR : ∀ it, it ∈ r.slB2 d ∨ it ∈ r.slBoxSg d ∨ it ∈ r.slBoxM d ∨ it ∈ r.slLI d ∨ it ∈ r.slNI d ∨
      it ∈ r.slFL d ∨ it ∈ r.slBoxV d → it ∈ r.slPreRead d := by
    intro it h; rw [slPreRead_blocks_y r d hs]; simp only [List.mem_append]; tauto
  -- the contents
  obtain ⟨T₁, T₂, hcut, hT₁, hT₂⟩ := F.cut
  have hposI : r.slPosI R d = (itemsWord R.program T₁).length := by
    simp only [slPosI, hs, ↓reduceIte, hT₁]
  have hfIl : (itemsWord R.program (fwdItems Ip)).length = sbItemsLen R.program (r.slA d) := by
    rw [F.hFf]; simp [hs]
  have hposL : r.slPosL R d =
      (itemsWord R.program (T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂)).length := by
    simp only [slPosL, hs, ↓reduceIte, itemsWord_app, List.length_append, hT₁, hT₂, sbItemsLen_append,
      len_dualRev, hfIl]
    omega
  obtain ⟨hlI, hlL, hgI, hgL⟩ := slCupContents ops r R d F.hWF F.hl F.hold F.hWN F.hc0 F.hpn hcut hposI
    (C := T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂) (D := []) (by simp only [List.append_nil]; rfl) hposL
  have hT := F.hWF.typed
  have hinT : ∀ it ∈ T₁ ++ T₂, it.InProgram R.program := by
    obtain ⟨cs, ct, hce, -, -, hin⟩ := hT _ (exprLegs_lt hcut)
    rw [hcut] at hce; cases hce
    exact fun it hit => hin it (by simpa using hit)
  have hpI : ∀ y ∈ Ip, y < R.program.length := fun y hy => F.hpn y (List.mem_append_left _ hy)
  have hpL : ∀ y ∈ Lp, y < R.program.length := fun y hy => F.hpn y (List.mem_append_right _ hy)
  obtain ⟨hfI, hdI⟩ := inProgram_pieces hpI
  obtain ⟨hfL, hdL⟩ := inProgram_pieces hpL
  have inA : ∀ {l l' : List Item}, (∀ it ∈ l, it.InProgram R.program) → (∀ it ∈ l', it.InProgram R.program) →
      ∀ it ∈ l ++ l', it.InProgram R.program := fun h h' it hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact h it hit
    · exact h' it hit
  have inT₁ : ∀ it ∈ T₁, it.InProgram R.program := fun it h => hinT it (List.mem_append_left _ h)
  have inT₂ : ∀ it ∈ T₂, it.InProgram R.program := fun it h => hinT it (List.mem_append_right _ h)
  have inC : ∀ it ∈ T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂, it.InProgram R.program :=
    inA (inA (inA inT₁ hfI) hdI) inT₂
  -- the words, block by block
  obtain ⟨tW, htW, hwW⟩ := F.hWF.words iW hW'
  rw [slPreBox_content_W ops r R d hW, hlL] at htW
  cases htW
  rw [slPreBox_reading_W ops r R d hW, slPreRead_blocks_y r d hs] at hwW
  have wlen : ∀ l : List RItem, ((l.map (r.slRl d)).flatMap P0.itemWord).length = sbItemsLen R.program l :=
    fun l => wordLen_map_relabel P0 _ _ l
  have hMd : r.slBoxM d = (r.slRho d ++ r.sbSide2b d false).map (r.slRl d) := by simp [slBoxM, hs]
  have lLI : ((r.slLI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Lp)).length := by
    rw [wlen, F.hFb]
  have lFL : ((r.slFL d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Lp)).length := by
    rw [wlen, len_dualRev, F.hFb, F.hFc]
  have lB2 : ((r.slB2 d).flatMap P0.itemWord).length = (itemsWord R.program (dualRevItems Ip)).length := by
    rw [wlen, len_dualRev, F.hFf, sbItemsLen_side2b, F.hFa]
  have lNI : ((r.slNI d).flatMap P0.itemWord).length = (itemsWord R.program (fwdItems Ip)).length := by
    rw [wlen, F.hFf, F.hFe]
  have lT₂ : ((r.slBoxSg d ++ r.slBoxM d).flatMap P0.itemWord).length = (itemsWord R.program T₂).length := by
    rw [List.flatMap_append, List.length_append, hMd, wlen, slBoxSg, wlen, hT₂]
    simp only [sbItemsLen_append]
    rw [F.hFa]
    simp only [hs, ↓reduceIte]
    omega
  have hw1 : itemsWord R.program (T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂) ++
      (itemsWord R.program (fwdItems Lp) ++ itemsWord R.program (dualRevItems Lp)) =
      (r.slBoxV d ++ r.slNI d ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d).flatMap P0.itemWord ++
        ((r.slLI d).flatMap P0.itemWord ++ (r.slFL d).flatMap P0.itemWord) := by
    simp only [itemsWord_app, List.flatMap_append, List.append_assoc, List.append_nil] at hwW ⊢
    exact hwW
  obtain ⟨EC, hw2⟩ := List.append_inj' hw1 (by simp only [List.length_append, lLI, lFL])
  obtain ⟨E2, E3⟩ := List.append_inj hw2 lLI.symm
  have hw3 : (itemsWord R.program T₁ ++ itemsWord R.program (fwdItems Ip)) ++
      itemsWord R.program (dualRevItems Ip) ++ itemsWord R.program T₂ =
      ((r.slBoxV d).flatMap P0.itemWord ++ (r.slNI d).flatMap P0.itemWord) ++ (r.slB2 d).flatMap P0.itemWord ++
        (r.slBoxSg d ++ r.slBoxM d).flatMap P0.itemWord := by
    simp only [itemsWord_app, List.flatMap_append, List.append_assoc] at EC ⊢
    exact EC
  obtain ⟨hw4, E5⟩ := List.append_inj' hw3 lT₂.symm
  obtain ⟨hw5, E7⟩ := List.append_inj' hw4 lB2.symm
  obtain ⟨E1, E6⟩ := List.append_inj' hw5 lNI.symm
  -- the counts
  have cnt : ∀ {l : List Item} {l' : List RItem}, (∀ it ∈ l, it.InProgram R.program) →
      itemsWord R.program l = l'.flatMap P0.itemWord →
      Cat.pLen R.program (Cat.ports R.program l) = (Record.itemSlots Cat S l').length :=
    fun hl hw => pLen_eq_slots (S := S) (Pb := P0) rfl hl hw
  have ndV : (r.slNK ops R d 0 nV).map RItem.node = (r.slBoxV d).map RItem.node :=
    slNK_nodes ops r R d (A := []) (C := r.slNI d ++ r.slFL d) (by rw [hty]; simp)
  have ndNI : (r.slNK ops R d nV a).map RItem.node = (r.slNI d).map RItem.node :=
    slNK_nodes ops r R d (A := r.slBoxV d) (C := r.slFL d) hty
  have ndFL : (r.slNK ops R d (nV + a) b).map RItem.node = (r.slFL d).map RItem.node := by
    have := slNK_nodes ops r R d (A := r.slBoxV d ++ r.slNI d) (B := r.slFL d) (C := []) (by rw [hty]; simp)
    rw [List.length_append] at this
    exact this
  have ctagS : Record.nodeTagged Cat K S = Record.nodeTagged Cat K P0 := nodeTagged_congr rfl rfl
  have eSrc1 : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem (nV + a) b) true
      (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
      (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cL (r.slCB ops scale d N) =
      r.slTreeBoxed ops scale R d N := by
    rw [hS0, hrd]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far, hn, slFK_add]
    simp only [uncupHalves, ↓reduceIte, List.append_assoc, List.append_nil, List.nil_append]
    rfl
  -- the first step: the cups of the trees of the left side
  have H1 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (List.range t.ritems.length) (slRem (nV + a) b) bnd true
    (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
    (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cL cI (r.slCB ops scale d N)
    (T₁ ++ fwdItems Ip ++ dualRevItems Ip ++ T₂, []) Lp hSW
    (fun j hj => by rw [mem_slRem] at hj; simp; omega) (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => nkF nV a _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => nkF nV a _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgL)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hlI 0).2)
    ((cnt inC EC).trans (slots_of_nodes S (by simp only [List.map_append, ndV, ndNI])))
    (cnt (l := []) (l' := []) (fun _ h => absurd h (List.not_mem_nil)) rfl)
    (cnt hfL E2)
    (by
      rw [freshKs_near, slots_of_nodes S ndFL]
      exact (cnt hdL E3).symm.trans ((pLen_dualRev hpL).trans (cnt hfL E2)))
    (fun f hf => by
      rw [eSrc1]
      exact slTreeBoxed_tgtLen ops scale r R d N F.hWF F.hl F.hold F.hback F.hslot F.htgt f hf)
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have htB : t.ritems = (r.slBoxV d ++ r.slNI d) ++ r.slFL d ++ [] := by rw [hty]; simp
      have hj' : j = (r.slBoxV d ++ r.slNI d).length + (j - (nV + a)) := by simp only [List.length_append]; omega
      rw [hj', tItem_block htB (i := j - (nV + a)) (by omega)] at hR
      have hmem : (r.slFL d)[j - (nV + a)]'(by omega) ∈ r.slFL d := List.getElem_mem _
      obtain ⟨itf, hitf, he⟩ := List.mem_map.mp hmem
      obtain ⟨itn, hitn, hnode⟩ := sbStretchFar_node _ _ _ itf hitf
      rw [slNearJI] at hitn
      have hin : r.slRl d itn ∈ r.slBoxV d ++ r.slNI d := by
        rcases List.mem_append.mp hitn with h | h
        · refine List.mem_append_left _ ?_
          simp only [slBoxV, hs, ↓reduceIte, List.map_append, List.mem_append]
          exact .inr (List.mem_map_of_mem h)
        · exact List.mem_append_right _ (List.mem_map_of_mem h)
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
      have htk : tItem t k = r.slRl d itn := by
        have htA : t.ritems = [] ++ (r.slBoxV d ++ r.slNI d) ++ r.slFL d := by rw [hty]; simp
        have := tItem_block htA (i := k) hk
        simpa [hke] using this
      have hkn : (tItem t k).node = (tItem t ((r.slBoxV d ++ r.slNI d).length + (j - (nV + a)))).node := by
        rw [htk, tItem_block htB (i := j - (nV + a)) (by omega), ← he, relabel_node, relabel_node, hnode]
      rw [← tItem_block htB (i := j - (nV + a)) (by omega), ← hkn] at hR
      simp only [List.length_append] at hk
      by_cases hkv : k < nV
      · refine ⟨_, itemNodes_stage_W hSW (it := ⟨kf (0 + k), some false, (tItem t (0 + k)).node⟩) ?_,
          by simpa using hR⟩
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (slNK_mem ops r R d hkv)))))
      · have hk2 : k - nV < a := by omega
        refine ⟨_, itemNodes_stage_W hSW (it := ⟨kf (nV + (k - nV)), some false,
          (tItem t (nV + (k - nV))).node⟩) ?_, by rw [show nV + (k - nV) = k by omega]; exact hR⟩
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inr (slNK_mem ops r R d hk2))))))
  have eTgt1 : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem (nV + a) b)
      (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
      (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) =
      r.slLeftUncupped ops scale R d N := by
    simp only [slLeftUncupped, hs, ↓reduceIte]
    rfl
  have eMid : Record.boxSrc S iW (r.slFst d) (r.slVT d) S t kf
      (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a) false
      (r.slNK ops R d 0 nV) (r.slB2 d) (r.slBoxSg d ++ r.slBoxM d) (r.slLI d) (r.slFK ops R d 0 nV)
      cI (r.slCB ops scale d N) =
      Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf (List.range t.ritems.length) (slRem (nV + a) b)
      (r.slNK ops R d 0 nV ++ r.slNK ops R d nV a ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d) (r.slLI d) [] []
      (r.slFK ops R d nV a ++ r.slFK ops R d 0 nV) cI (r.slCB ops scale d N) := by
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [freshKs_near, freshKs_far]
    simp only [uncupHalves, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.append_nil, List.nil_append]
  have eEnd : Record.boxTgt S iW (r.slFst d) (r.slVT d) S t kf
      (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a)
      (r.slNK ops R d 0 nV) (r.slB2 d) (r.slBoxSg d ++ r.slBoxM d) (r.slLI d) (r.slFK ops R d 0 nV)
      c0 (r.slCB ops scale d N) = r.slUncupped ops scale R d N := by
    rw [slUncupped_eq_stage, slVNear_eq, slVFar_eq, slBoxCr_y r d hs]
    have h0 : r.slNV₀ d = nV := F.hnV
    have hk : keepIdx (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a) = List.range nV := by
      rw [hn, keep_range_last, keep_range_last]
    rw [h0]
    show S.boxStage _ _ _ _ _ _ _ _ _ _ _ = S.boxStage _ _ _ _ _ _ _ _ _ _ _
    rw [hk]
  -- the second step: the cups of the string of `I`
  have H2 := Record.boxStage_uncupHyps (Cat := Cat) (K := K) S iW (r.slFst d) (r.slVT d) S t kf
    (keepIdx (List.range t.ritems.length) (slRem (nV + a) b)) (slRem nV a) bnd false
    (r.slNK ops R d 0 nV) (r.slB2 d) (r.slBoxSg d ++ r.slBoxM d) (r.slLI d) (r.slFK ops R d 0 nV)
    cI c0 (r.slCB ops scale d N) (T₁, T₂) Ip hSW
    (fun j hj => by
      rw [mem_slRem] at hj
      simp only [keepIdx, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_slRem]
      omega)
    (slRem_nodup _ _) hkfi hge
    (fun x hx => slBase_cross_lt ops r R d hx) (fun x hx => slBase_read_lt ops r R d hx)
    (fun h h' => slBase_keyNode ops r R d F.hkeys h h')
    (by
      simp only [List.forall_mem_append, and_assoc]
      refine ⟨fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inl h),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inl h)))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inl h))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inr (.inr (.inr (.inl h)))))),
        fun it h => oldF _ it (holdK it (hmemR it (.inl h))),
        fun it h => nkF 0 nV _ (fun i hi hm => by rw [mem_slRem] at hm; omega) it (.inr h)⟩)
    hO
    (by rw [ctagS]; exact hgI)
    (by rw [ctagS]; exact (Record.nodeTagged_lengths (r := P0) F.hl F.hold hT F.hWF.covered hcut 0).2)
    ((cnt inT₁ E1).trans (slots_of_nodes S ndV.symm))
    (cnt inT₂ E5)
    ((pLen_dualRev hpI).symm.trans (cnt hdI E7))
    (by
      rw [freshKs_near, slots_of_nodes S ndNI]
      exact (cnt hfI E6).symm.trans ((pLen_dualRev hpI).symm.trans (cnt hdI E7)))
    (fun f hf => by
      rw [eMid]
      exact H1.tgtLen' f (by simpa [Record.boxStage] using hf))
    (fun j hj q c o hco hR => by
      rw [mem_slRem] at hj
      have hj' : j = (r.slBoxV d).length + (j - nV) := by omega
      rw [hj', tItem_block hty (i := j - nV) (by omega)] at hR
      have hmem : (r.slNI d)[j - nV]'(by omega) ∈ r.slNI d := List.getElem_mem _
      obtain ⟨it, hit, he⟩ := List.mem_map.mp hmem
      rw [← he, relabel_node] at hR
      obtain ⟨it', hit', hR'⟩ := F.hreachI it hit q c o hco hR
      refine ⟨(r.slRl d it').node, itemNodes_stage_B ?_, by rw [relabel_node]; exact hR'⟩
      rcases List.mem_append.mp hit' with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
  have O1 : Record.OldOccs Cat K nb (r.slTreeBoxed ops scale R d N) (r.slLeftUncupped ops scale R d N) :=
    eSrc1 ▸ eTgt1 ▸ H1.oldOccs
  have O2 : Record.OldOccs Cat K nb (r.slLeftUncupped ops scale R d N) (r.slUncupped ops scale R d N) :=
    eTgt1 ▸ eEnd ▸ eMid ▸ H2.oldOccs
  exact O1.trans O2

/-- **The cups of `W` absorbed: the old nodes occur only where they occurred**, from the record with the closed tree
of the leaf in the box to the record with the cups absorbed. -/
theorem slUncups_oldOccs (F : SLUncupFacts Cat K ops scale r R d N) (nb : ℕ) :
    Record.OldOccs Cat K nb (r.slTreeBoxed ops scale R d N) (r.slUncupped ops scale R d N) := by
  cases hs : r.graph.slSide d
  · exact slUncups_x_oldOccs ops scale r R d N F hs nb
  · exact slUncups_y_oldOccs ops scale r R d N F hs nb

end UncupsOcc

section RenodeOcc

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The fresh crossings of `V` re-noded: the old nodes occur only where they occurred**, from the record with the box
regrouped along its output list to the record after the box with the expressions of the cups, the nodes below `nb`
taken as old, `nb` at most the length of the program of the regrouped box. -/
theorem slRegrouped_oldOccs (htu : r.slTuIdx d < (r.sbRrTrees d).length)
    (hkeys : ((r.slTreeRec ops R d).trees.flatMap RTree.keys).Nodup)
    (hfk : ∀ j, j < (r.slTu₀ d).ritems.length → r.slBoxKf ops R d j ∉ (r.slTreeRec ops R d).trees.flatMap RTree.keys)
    (hfr : ∀ F ∈ (r.slPreBox ops R d).faces, ∀ it ∈ Record.faceReading F,
      it.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst)
    (hZk : ∀ x ∈ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d, x.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more) (hB : Backward R.program) (hF : Cat.FlatCat)
    (hlow : ∀ t ∈ (r.slTreeRec ops R d).trees, (∀ x ∈ t.crossingsKN, x.2 < (r.slBoxR ops scale d N).1.program.length) ∧
      ∀ x ∈ t.readoutsKND, x.2.1 < (r.slBoxR ops scale d N).1.program.length)
    (habs : ∀ q, (r.slBoxR ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slRegrouped ops scale R d N).faces.length, ∀ X, ¬ OccAt (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K (r.slRegrouped ops scale R d N) (Record.faceContent (r.slRegrouped ops scale R d N) f))
        (Cat.flatAddr R.program q) X)
    {nb : ℕ} (hnb : nb ≤ (r.slBoxR ops scale d N).1.program.length) (hnbR : nb ≤ R.program.length) :
    Record.OldOccs Cat K nb (r.slRegrouped ops scale R d N) (r.slRenoded ops scale R d N) := by
  rw [slRenoded_eq_renoded ops scale r R d N hfr hZk]
  exact Record.renoded_oldOccs (slRn_spot ops scale r R d N htu hkeys hfk hfr hZk hNV hB hF hlow) habs hnb hnbR

/-- **The expressions of the cups dropped: the old nodes occur only where they occurred**, from the record after the
box with them (`Record.slRenoded`) to the record after the box (`Record.slBoxRec`). -/
theorem slRenoded_drop_oldOccs (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hB : Backward R.program) (hT : (r.slBoxRec ops scale R d N).WellTyped K)
    (hbelow : ∀ e ∈ R.exprs, e.NodesBelow R.program.length) (hEB : (r.slBoxRec ops scale R d N).ExprsBackward)
    (hcov : Record.Covered Cat K (r.slBoxRec ops scale R d N))
    (hfc : ∀ f, Record.faceContent (r.slBoxRec ops scale R d N) f < R.exprs.length)
    (hport : ∀ es, (r.slCupExprs ops R d).1 = R.exprs ++ es → ∀ e ∈ es, ∀ p ∈ e.portRoots, ∀ q,
      ProgReach R.program p q → (∃ c o, R.program.getD q .empty = .letter c o) →
      ∃ x ∈ Record.itemNodes (r.slBoxRec ops scale R d N), ProgReach R.program x q) (nb : ℕ) :
    Record.OldOccs Cat K nb (r.slRenoded ops scale R d N) (r.slBoxRec ops scale R d N) := by
  obtain ⟨es, hes⟩ := slCupExprs_prefix ops r R d
  have SD : Record.SameDiagram Cat K (r.slRenoded ops scale R d N) (r.slBoxRec ops scale R d N) :=
    sameDiagram_drop (es := es) hCat hK htr rfl hes rfl rfl hB hT hbelow hEB hcov hfc (hport es hes)
  exact SD.oldOccs

end RenodeOcc

end Record

section Stage

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The closed tree of the leaf put into the box: the old nodes occur only where they occurred**, at a record of the
run, from the record with the closed tree as one tree, keeping the runs of the diagram, the nodes below `nb` taken as
old, `nb` at most the program handed to the normal forms. -/
theorem slTreeBoxed_oldOccs_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hla : Cat.LettersApart) (hFR : Cat.FlatReach)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hPorts : SLBoxPortsAt D Cat K Kt letters decs PM ops test scale)
    (hChains : SLTreeBoxedChainsAt D Cat K Kt letters decs PM ops test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hr : PlusRunInvW Cat K (r.slTreeRec ops r' d)) (nb : ℕ) (hnb : nb ≤ (r.sbParts d).sLL.2.length) :
    Record.OldOccs Cat K nb (r.slTreeRec ops r' d) (r.slTreeBoxed ops scale r' d N) := by
  have hAt : SLBoxAt D Cat K Kt letters decs PM ops test scale x r r' d N :=
    ⟨hH, hA, hfs, hPG, hRS, hFCG, hop, hH', hcov', hN⟩
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hidx, hE, hkeys, hitems, hslot⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  have hdarts : (r.stretches.map Prod.fst).Nodup := hI.stretchesKeyed.1
  obtain ⟨-, -, -, hWF⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  set S := r.slPreBox ops r' d with hSd
  set S' := r.slTreeRec ops r' d with hS'd
  set c := (r.slCoarse ops scale d N).2.node with hcd
  -- the record with the closed tree as one tree
  have hRI := Record.slTreeRec_rerootItems ops r r' d hidx hdarts hE hkeys
  have hpk := Record.slTreeRec_perm ops r r' d treeAdd_keys hidx hdarts hE
  have hpc := Record.slTreeRec_perm ops r r' d treeAdd_crossT hidx hdarts hE
  have hpr := Record.slTreeRec_perm ops r r' d treeAdd_readouts hidx hdarts hE
  have hk' : (S'.trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp hidx).1
  have hi : S'.vertexTrees[r.slTuIdx d]? = some (r.slTuRoot d, r.slTu₀ d) := by
    show ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d)[r.slTuIdx d]? = _
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_self hlt]
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems S' ↔ (κ, p) ∈ Record.crossingItems S := by
    intro κ p
    unfold Record.crossingItems
    rw [flatMap_crossingsKN_T, flatMap_crossingsKN_T]
    exact (hpc.map _).mem_iff
  have hrd : ∀ κ p d', (κ, p, d') ∈ Record.readoutItems S' ↔ (κ, p, d') ∈ Record.readoutItems S := by
    intro κ p d'
    exact hpr.mem_iff
  have hB0 : ∀ κ ∈ S.trees.flatMap RTree.keys, κ < S.sbKeyBound := fun κ hκ =>
    lt_foldr_max_succ _ κ (List.mem_append_left _ hκ)
  have hkf : ∀ j, S.sbKeyBound ≤ r.slBoxKf ops r' d j := fun j => by
    simp only [Record.slBoxKf, Record.slFreshKey, ← hSd]; omega
  have hTT : S'.WellTyped K := hWF.typed
  have hcovT : Record.Covered Cat K S' := hWF.covered
  have hExp : Record.ExpOK Cat K S' := ⟨hWL _, hOW _, hTT, hcovT⟩
  have hsome : ∀ j, j < S'.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag S'.program) K S' j = some x :=
    fun j hj => by
      obtain ⟨src, tgt, hl, -⟩ := hTT j hj
      exact ⟨_, hExp.plusAt hl⟩
  -- the programs
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hLLp : ∃ more, r'.program = (r.sbParts d).sLL.2 ++ more :=
    ⟨mh ++ mp ++ m₂, by rw [hm₂]; show (r.slProgram d) ++ m₂ = _; rw [hmp, hmh]; simp⟩
  have hn₀ : (r.sbParts d).sLL.2.length ≤ S'.program.length := by
    obtain ⟨m, hm⟩ := hLLp; show _ ≤ r'.program.length; rw [hm]; simp
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hRprog : (r.slBoxR ops scale d N).1.Extends r' := Record.slBoxR_ext_out ops scale test hop hN
  have hrS : r'.Extends S' := by
    obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
      ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
    exact ⟨⟨[], by show r'.program = r'.program ++ []; rw [List.append_nil]⟩, ⟨n₃, hn₃⟩⟩
  have hCext : (r.slCoarse ops scale d N).1.Extends S' :=
    slExt_trans (slExt_trans (Record.slCoarse_ext_boxR ops scale r d N) hRprog) hrS
  -- the facts of the closed tree of the leaf
  have hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true := by
    cases hf : r.graph.slFinal d
    · exact .inl rfl
    · exact .inr (hfs hf)
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hSl, -⟩ := slAt_of_holds D hH hA hcase
  obtain ⟨hTb0, hcont, hcl0, hkt, hmine⟩ := hSl.tu₀_facts
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit⟩ := hSl.leaf_box laws hBF hN
  have hle₂ : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m, hm⟩ := hE₀₂.program
    rw [hm]; simp [Record.slRf₀]
  have hnodes₂ : ∀ y ∈ (r.slTu₀ d).contour, y.1 < (r.slRf₂ ops d).1.program.length := fun y hy => by
    have := hcont y hy; omega
  have hle : (r.slProgram d).length ≤ S'.program.length := by
    show _ ≤ r'.program.length; rw [hmore, List.length_append]; omega
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit S'.program := by
    intro u hu
    show u.ReadoutsSplit r'.program
    rw [hmore, hms, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hRS u hu)
  have hRs₀ : (r.slTu₀ d).ReadoutsSplit S'.program := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d)
    · rw [Record.slTu₀_side_true r d hs]; exact RTree.readoutsSplit_of_sub hsplit (r.slTy_readouts_mem d)
  have hw₀ : WidthOK Cat S'.program (r.slTu₀ d) :=
    widthOK_of_split _ (RTree.nodesBelow_le hle _ hTb0) (fun o ho => (hRs₀ o ho).2)
  -- the facts of the box, and its codes
  have hboxc : (∃ (π : TPt → TPt) (ta : List Item),
      Tangle (Cat.plusProgram S'.program) (Record.nodeTagged Cat K S' c) 0 π ∧
      (runSrc (Cat.plusProgram S'.program) (Record.nodeTagged Cat K S' c) 0).length = 0 ∧
      (runTgt (Cat.plusProgram S'.program) (Record.nodeTagged Cat K S' c) 0).length =
        mapTreeLen Cat S'.program (r.slTu₀ d) ∧
      (∀ j, j < mapTreeLen Cat S'.program (r.slTu₀ d) → (match mapTreePart Cat S'.program (r.slTu₀ d) j with
        | some j' => π (.t j) = .t j'
        | none => ∃ x, π (.t j) = .e x)) ∧
      S'.exprLegs K c = some ([], ta) ∧
      itemsWord S'.program ta = mapTreeWord S'.program (r.slTu₀ d) ∧
      ∀ (R' : Record) (i' : ℕ) (kf' : ℕ → ℕ), R'.program = S'.program → R'.exprs = S'.exprs →
        ∀ (wp : ℕ → ℕ × Bool), Record.BoxPorts Cat R' (r.slTu₀ d) wp (r.sbParts d).sLL.2.length →
        (∀ j, j < (r.slTu₀ d).ritems.length → (Record.crossingInvs (R'.treeBoxed i' (r.slTu₀ d) kf' c)).lookup
          (kf' j) = some (!Record.sideDual R' (tItem (r.slTu₀ d) j).key (tItem (r.slTu₀ d) j).sideCode)) →
        (∀ j, j < (r.slTu₀ d).ritems.length → (tItem (r.slTu₀ d) j).node < R'.program.length) →
        boxPortList (r.slTu₀ d) wp = Cat.ports R'.program ta →
        (∀ q, (r.sbParts d).sLL.2.length ≤ q → q < R'.program.length → ∀ B B',
          Record.WBlockAt Cat K (R'.treeBoxed i' (r.slTu₀ d) kf' c) q B →
          Record.WBlockAt Cat K (R'.treeBoxed i' (r.slTu₀ d) kf' c) q B' →
          Record.WChainLinked Cat K (R'.treeBoxed i' (r.slTu₀ d) kf' c) q B B') →
        Record.TreeBox Cat K R' (R'.treeBoxed i' (r.slTu₀ d) kf' c) (r.slTu₀ d) kf' π →
        Record.TreeBoxBlocks Cat K R' (R'.treeBoxed i' (r.slTu₀ d) kf' c) (r.slTu₀ d) kf'
          (r.sbParts d).sLL.2.length) ∧
      (codesAt (Record.nodeTagged Cat K S' c) 0).Nodup ∧
      ∀ y ∈ codesAt (Record.nodeTagged Cat K S' c) 0,
        (legOfCode y).1 = (r.slRf₂ ops d).1.exprs.length ∨ (legOfCode y).1 = (r.slRf₂ ops d).1.exprs.length + 1 := by
    cases hl : (r.slLeafTree d).isEmptyEquality
    · obtain ⟨hne, -, hcl, -, -, hext, -, hcol, hok, hwL, -, hnorm, hBk, hcov⟩ :=
        slLeafBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N hH hA hfs
          hRS hop hH' hcov' hN hWF.typed hWF.covered hl
      have hns : (r.slLeafTree d).ReadoutsNodeShape S'.program := by
        show (r.slLeafTree d).ReadoutsNodeShape r'.program
        exact Record.slLeafTree_readoutsNodeShape hI hRS hNS d ⟨more, hmore⟩
      have hext' : (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1).1.Extends S' := ⟨hext.program, hext.exprs⟩
      have hcEq : c = (coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slRf₂ ops d).1).2.node := by rw [hcd, slCoarse_eq ops scale r d N hl]
      rw [hcEq]
      refine ⟨coarseBox_treeBoxed_inputs ops scale _ _ _ N _ _ hne hnodes₂ hcl hkt hmine hext' hTT hsome hcol hok
        hwL hw₀ hnorm hF hBk hcov hns hn₀
        (Record.slBox_hM (Cat := Cat) (r' := r') ops scale hF Kt (r.graph.slSide d) test hI hI'.backward hop hN hl)
        (Record.slBox_hM' (Cat := Cat) (r' := r') ops scale hF Kt (r.graph.slSide d) test hI hI'.backward hop hN
          hl), ?_⟩
      exact coarseBox_codes ops scale _ _ _ N _ _ hne hnodes₂ hkt hmine hext' hTT hsome hcol hok hwL
    · have hcs := hunit hl
      have hcEq : c = (unitCoarse ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1).2.node := by
        rw [hcd, slCoarse_eq_unit ops scale r d N hl]
      have hext' : (unitCoarse ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1).1.Extends S' := by
        have h := hCext; rw [slCoarse_eq_unit ops scale r d N hl] at h; exact h
      rw [hcEq]
      obtain ⟨x₀, ta₀, hx, hs, hw, hFr, hRr, hG⟩ :=
        unitCoarse_facts ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1 hcs hnodes₂ hkt hmine hext' hTT hsome hw₀
          hn₀
      refine ⟨treeBoxed_inputs_of_facts hn₀ hx hs hw hFr hRr hG, ?_⟩
      rw [unitCoarse_codes ops _ _ _ hnodes₂ hkt hmine hext' hTT hsome]
      exact ⟨List.nodup_nil, fun y hy => by simp at hy⟩
  obtain ⟨hbox, hcnd, hcS⟩ := hboxc
  have htgt : (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K S c) 0).length = mapTreeLen Cat r'.program (r.slTu₀ d) := by
    obtain ⟨-, -, -, -, h3, -⟩ := hbox
    have e : Record.nodeTagged Cat K S = Record.nodeTagged Cat K S' := nodeTagged_congr rfl rfl
    rw [e]; exact h3
  -- the codes against the faces
  have hsep := Record.slTreeRec_below_sep ops scale hI hWE hRprog hI'.exprBackward
  have hcbox : ∀ e e', e ∈ markers (Record.nodeTagged Cat K S' c) → e' ∈ markers (Record.nodeTagged Cat K S' c) →
      e.2.1 = e'.2.1 → e = e' := by
    intro e e' he he' hc
    rw [← markers_codes] at hcnd
    exact List.inj_on_of_nodup_map hcnd he he' hc
  have h4 := Record.slCoarse_four_le ops scale hRprog
  have hcdisj : ∀ f, f < S'.faces.length → ∀ e ∈ markers (Record.nodeTagged Cat K S' (Record.faceContent S' f)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K S' c), e.2.1 ≠ e'.2.1 := by
    intro f hf e he e' he' hc
    have h₁ := markers_code_reach_len htr hcovT _ e he
    have hm : e'.2.1 ∈ codesAt (Record.nodeTagged Cat K S' c) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he'
    have h₂ := hcS _ hm
    rw [← hc] at h₂
    rcases hsep f hf _ h₁ with h | h <;> rcases h₂ with h' | h' <;> omega
  -- the link of the box
  obtain ⟨wp, hP, hW⟩ := hPorts x r r' d N hAt
  have hread : ∀ f, f < S'.faces.length → ∀ it ∈ Record.faceReading (S'.faces.getD f ([], [], 0)),
      it.key ∈ (r.slTu₀ d).keys → ∃ it' ∈ (r.slTu₀ d).ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode :=
    fun f hf it hit hκ => Record.treeBoxed_read hi hk' (fun f hf it hit => by
        rcases hitems f hf it hit with ⟨b, hb, p, hp⟩ | ⟨hb, p, d', hp⟩
        · exact .inl ⟨b, hb, p, (hcr _ _).mpr hp⟩
        · exact .inr ⟨hb, p, d', (hrd _ _ _).mpr hp⟩) f hf it hit hκ
  have hinj : ∀ j j', j < (r.slTu₀ d).ritems.length → j' < (r.slTu₀ d).ritems.length →
      r.slBoxKf ops r' d j = r.slBoxKf ops r' d j' → j = j' :=
    fun j j' _ _ h => by simp only [Record.slBoxKf] at h; omega
  have hfk : ∀ j, j < (r.slTu₀ d).ritems.length → r.slBoxKf ops r' d j ∉ S'.trees.flatMap RTree.keys :=
    fun j _ hj => by
      have := hB0 _ (hpk.mem_iff.mp hj)
      have := hkf j; omega
  have hfr : ∀ j, j < (r.slTu₀ d).ritems.length → ∀ f, f < S'.faces.length →
      ∀ it ∈ Record.faceReading (S'.faces.getD f ([], [], 0)), it.key ≠ r.slBoxKf ops r' d j :=
    fun j _ f hf it hit he => by
      have h1 : it.key < S.sbKeyBound :=
        lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, mem_allItems_of_faceReading hit, rfl⟩))
      have := hkf j; omega
  obtain ⟨π, ta, htang, hsrc, htgt', hpair, hlm, hw, hBb⟩ := hbox
  have hlm' : (S'.treeBoxed (r.slTuIdx d) (r.slTu₀ d) (r.slBoxKf ops r' d) c).exprLegs K c = some ([], ta) := by
    rw [exprLegs_eq_of K (Record.treeBoxed_program (r := S') (i := r.slTuIdx d) (t := r.slTu₀ d)
      (kf := r.slBoxKf ops r' d) (c := c))
      (Record.treeBoxed_exprs (r := S') (i := r.slTuIdx d) (t := r.slTu₀ d) (kf := r.slBoxKf ops r' d) (c := c))]
    exact hlm
  -- the letters from the program of the normal forms on
  obtain ⟨mLL, hmLL⟩ := (Record.sb_sLL_spec hI d).2.2.2
  have hRpL : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more := by
    obtain ⟨m, hm⟩ := hLLp; exact ⟨mLL ++ m, by rw [hm, hmLL, List.append_assoc]⟩
  have hnewL := Record.slTreeBoxed_newLetters ops scale hCat hNew hK hF hFR hI hWE hRprog hI'.exprBackward hcov' hRpL
    hI'.backward hidx hTT hsome hnodes₂ (fun y hy => by have := hcl0 y hy; omega) hkt hmine
    (n₀ := (r.sbParts d).sLL.2.length) le_rfl
  exact Record.treeBoxed_oldOccs (Cat := Cat) (K := K) (c := c) hi hk' hslot hI'.backward hread hinj hfk hfr
    htang hsrc htgt' hpair hla htr hExp hlm' hw (fun p => Record.treeBoxed_itemNodes hi hk' p)
    (fun hr => Record.treeBoxed_codes hr.codes hcbox hcdisj) hn₀
    (fun hr H => hBb S' (r.slTuIdx d) (r.slBoxKf ops r' d) rfl rfl wp hP
      (fun j hj => Record.treeBoxed_lookup_fresh hi hinj hfk hj) (fun j hj => slotOK_ritems_lt _ hslot _ (tItem_mem hj))
      (hW ta hlm) (hChains x r r' d N hAt hNS hr π H) H) hnewL hr hnb

/-- **The box regrouped along its output list: the old nodes occur only where they occurred**, at a record of the run,
the nodes below `nb` taken as old, `nb` at most the length of the program of the record before the move: every
occurrence in the regrouped box of a node below the program of the coarse box goes back to one in the box
(`Record.slUncupped_regroup_leafOcc`). -/
theorem slRegroupOccs_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hTy : SLUncuppedTyped D Cat K Kt letters decs PM ops test scale)
    (hExp : SLUncuppedBoxExp D Cat K Kt letters decs PM ops test scale)
    (hLen : SLUncuppedTgtLen D Cat K Kt letters decs PM ops test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hNS : r.ReadoutsNodeShape)
    (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (htgt : (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d))
    (hW : PlusRunInvW Cat K (r.slUncupped ops scale r' d N)) (nb : ℕ) (hnb : nb ≤ r.program.length) :
    Record.OldOccs Cat K nb (r.slUncupped ops scale r' d N) (r.slRegrouped ops scale r' d N) := by
  by_cases hcs : r.slOutList d = []
  · rw [Record.slRegrouped_eq_of_nil ops scale r r' d N hcs]
    exact Record.OldOccs.refl _ _
  have hat : SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N :=
    ⟨hH, hA, hfs, hPG, hRS, hNS, hFCG, hop, hH', hcov', hN, htgt⟩
  obtain ⟨X, tX, hX⟩ := hExp x r r' d N hat
  obtain ⟨tl, -⟩ := hLen x r r' d N hat
  have hT := hTy x r r' d N hat
  have hc := Record.slCoarse_node_lt ops scale r d N
  have hext := Record.slBoxR_ext_uncupped ops scale (Record.slBoxR_ext_out ops scale test hop hN)
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hidx, hE, hkeys, hitems, hslot⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  have hdarts : (r.stretches.map Prod.fst).Nodup := hI.stretchesKeyed.1
  have F := slUncupFacts_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp x r r' d N
    hH hA hfs hPG hFCG hop hH' hcov' hidx hdarts hE hkeys hitems hslot htgt
  have hRprog : ∃ more, r'.program = (r.slBoxR ops scale d N).1.program ++ more :=
    (Record.slBoxR_ext_out ops scale test hop hN).program
  have hRext := Record.slR_ext_sL ops scale hI hcs hRprog
  have hseg : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d, it ∈ r.allItems := by
    obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
    have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
    intro it hit
    apply hmemW
    rw [hread]
    have : it ∈ Ms ++ r.slY₀ d := by
      rw [hMs]; simp only [List.mem_append] at hit ⊢; tauto
    simp only [List.mem_append] at this ⊢; tauto
  have hRP : (r.slProgram d).length ≤ r'.program.length := by
    obtain ⟨m₀, hm₀⟩ := hRprog
    obtain ⟨m₁, hm₁⟩ := slRegroupNodes_prog (r.slCoarse ops scale d N).1.program (r.slOutList d)
    obtain ⟨-, ⟨m₂, hm₂⟩⟩ := Record.slCoarse_good ops scale hI d N
    obtain ⟨m₃, hm₃⟩ := Record.slRf₂_prog_ex ops r d
    rw [hm₀, Record.slBoxR_program ops scale r d N hcs, hm₁, hm₂, hm₃]; simp
  have hStr := Record.slStretch_contour_lt hI d
  have hP := Record.slCr_ports ops scale r r' d N hI.backward hI'.backward hF hRext hStr
    (fun hs => Record.slUncupped_portsX (Cat := Cat) (N := N) ops scale hI h hkeys hs)
    (fun hs => Record.slUncupped_portsY (Cat := Cat) (N := N) ops scale hI h hkeys hs)
  have hn₀ : (r.slCoarse ops scale d N).1.program.length ≤ r'.program.length := by
    obtain ⟨m, hm⟩ := hRprog
    have := Record.slCoarse_le_slBoxR ops scale r d N hcs
    rw [hm]; simp; omega
  have hnbC : nb ≤ (r.slCoarse ops scale d N).1.program.length := by
    obtain ⟨-, ⟨m₂, hm₂⟩⟩ := Record.slCoarse_good ops scale hI d N
    obtain ⟨m₃, hm₃⟩ := Record.slRf₂_prog_ex ops r d
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
    rw [hm₂, hm₃, hm₀]; simp only [List.length_append]; omega
  intro q hq p z hz
  obtain ⟨y, hy, -⟩ := Record.slUncupped_regroup_leafOcc ops scale r r' d N (K₀ := 0) hcs hc hext hT hX hI'.backward hF hRprog
    (Record.slOutList_lt ops scale hI d N) (Record.slUncupped_hItems ops scale F hI h hseg hRP)
    (Record.slUncupped_hVfar ops scale F) hP.2 (Record.slCfine_lt r d hStr) hP.1
    (tl _ (Record.slUncupped_faces_length ops scale r r' d N)) hW q ⟨.inl (by omega), by omega⟩ p z hz
  exact ⟨y, hy⟩

/-- **The box of the closed tree of the leaf: the old nodes occur only where they occurred**, at a record of the run,
from the record before the box to the record after it (see the head of the file). -/
theorem slBoxOccs_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hla : Cat.LettersApart) (hFR : Cat.FlatReach)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hcp : ClosedPlane Kt letters decs PM)
    (hPorts : SLBoxPortsAt D Cat K Kt letters decs PM ops test scale)
    (hChains : SLTreeBoxedChainsAt D Cat K Kt letters decs PM ops test scale)
    (hTy : SLUncuppedTyped D Cat K Kt letters decs PM ops test scale)
    (hExp : SLUncuppedBoxExp D Cat K Kt letters decs PM ops test scale)
    (hLen : SLUncuppedTgtLen D Cat K Kt letters decs PM ops test scale) :
    SLBoxOccs D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN hpre nb hnb
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI hA
  have hWl := hWE.W_lt
  obtain ⟨hidx, hE, hkeys, hitems, hslot⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  have hdarts : (r.stretches.map Prod.fst).Nodup := hI.stretchesKeyed.1
  obtain ⟨hT, htgt⟩ := slTreeBoxedStage_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW hla
    hFR laws hBF hPorts hChains x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN
  -- the program of the record after the move
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  obtain ⟨-, -, -, ⟨mLL, hmLL⟩⟩ := Record.sb_sLL_spec hI d
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hRpL : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more :=
    ⟨mLL ++ mh ++ mp ++ m₂, by
      rw [hm₂]; show (r.slProgram d) ++ m₂ = _; rw [hmp, hmh, hmLL]; simp⟩
  -- the keys
  have hpk := Record.slTreeRec_perm ops r r' d treeAdd_keys hidx hdarts hE
  have hkeys' : ((r.slTreeRec ops r' d).trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
  have hfk : ∀ j, j < (r.slTu₀ d).ritems.length →
      r.slBoxKf ops r' d j ∉ (r.slTreeRec ops r' d).trees.flatMap RTree.keys := by
    intro j _ hm
    have h1 := Record.slPreBox_key_lt ops r r' d (hpk.mem_iff.mp hm)
    have h2 := Record.slFreshKey_ge ops r r' d j
    omega
  have hold : ∀ it ∈ (r.slPreBox ops r' d).allItems, it.key ∉ (r.slBoxPs ops scale r' d N).map Prod.fst :=
    fun it hit hm => by
      have h1 := Record.slPreBox_item_lt ops r r' d hit
      have h2 := Record.slBoxPs_key_ge ops scale r r' d N hm
      omega
  have hfr : ∀ F ∈ (r.slPreBox ops r' d).faces, ∀ it ∈ Record.faceReading F,
      it.key ∉ (r.slBoxPs ops scale r' d N).map Prod.fst :=
    fun F hF it hit => hold it (List.mem_flatMap.mpr ⟨F, hF, (faceReading_mem_iff _ _).mp hit⟩)
  have hZk : ∀ y ∈ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d, y.key ∉ (r.slBoxPs ops scale r' d N).map Prod.fst := by
    intro y hy
    refine hold y (mem_allItems_of_faceReading (g := Section14Record.faceOf r (r.graph.L d)) ?_)
    rw [Record.slPreBox_reading_W ops r r' d hWl]
    cases hs : r.graph.slSide d
    · rw [Record.slPreRead_blocks_x r d hs]
      rw [Record.slBoxCr_x r d hs] at hy
      simp only [List.mem_append] at hy ⊢
      rcases hy with ((h | h) | h | h)
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inl (.inl (.inl (.inl (.inr h))))
    · rw [Record.slPreRead_blocks_y r d hs]
      rw [Record.slBoxCr_y r d hs] at hy
      simp only [List.mem_append] at hy ⊢
      rcases hy with ((h | h) | h | h)
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inl (.inl (.inl (.inl (.inr h))))
  -- the bounds of the old nodes
  have hnbL : nb ≤ (r.sbParts d).sLL.2.length := le_trans hnb (Record.sb_le_sLL (d := d) hI)
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have hnbR : nb ≤ r'.program.length := by
    rw [hmore, hm₀]; simp only [List.length_append]; omega
  have hnbB : nb ≤ (r.slBoxR ops scale d N).1.program.length := by
    have := Record.slBoxR_prog_ge ops scale r d N
    rw [hm₀] at this; simp only [List.length_append] at this; omega
  -- the runs along the row
  have hRI := Record.slTreeRec_rerootItems ops r r' d hidx hdarts hE hkeys
  have hW₁ : PlusRunInvW Cat K (r.slTreeRec ops r' d) := (Record.RunLink.reroot hRI).plusRunInvW hpre
  have hW₂ := plusRunInvW_of_links (rs := [r.slTreeRec ops r' d, r.slTreeBoxed ops scale r' d N]) hpre hT
  simp only [List.getLastD_cons, List.getLastD_nil] at hW₂
  have F := slUncupFacts_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp x r r' d N
    hH hA hfs hPG hFCG hop hH' hcov' hidx hdarts hE hkeys hitems hslot htgt
  obtain ⟨rs, hrs, hlast⟩ := Record.slUncups_links ops scale r r' d N F
  have hW₃ := plusRunInvW_of_links hW₂ hrs
  rw [hlast] at hW₃
  -- the occurrences along the row
  have O₁ : Record.OldOccs Cat K nb (r.slPreBox ops r' d) (r.slTreeRec ops r' d) := hRI.oldOccs
  have O₂ := slTreeBoxed_oldOccs_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW hla hFR
    laws hBF hPorts hChains x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN hW₁ nb hnbL
  have O₃ := Record.slUncups_oldOccs ops scale r r' d N F nb
  have O₄ := slRegroupOccs_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp hTy hExp
    hLen x r r' d N hH hA hfs hPG hRS hNS hFCG hop hH' hcov' hN htgt hW₃ nb hnb
  have O₅ := Record.slRegrouped_oldOccs ops scale r r' d N (List.getElem?_eq_some_iff.mp hidx).1 hkeys' hfk hfr hZk
    (Record.slNV_prog ops scale test hop hN) hI'.backward hF (Record.slTreeRec_low ops scale hI d N r')
    (Record.slRegrouped_absent ops scale hCat hNew hK hI hWE (Record.slBoxR_ext_out ops scale test hop hN)
      hI'.exprBackward hcov' hRpL) hnbB hnbR
  have O₆ := Record.slRenoded_drop_oldOccs ops scale r r' d N hCat hK htr hI'.backward hI'.typed hI'.exprsBelow
    hI'.exprBackward hcov' (Record.slBoxRec_contents ops scale test hI hWE hop hN)
    (fun es hes => Record.slCup_ports ops scale test hI hop es hes) nb
  exact O₁.trans (O₂.trans (O₃.trans (O₄.trans (O₅.trans O₆))))

end Stage

end SymPlGH.Paper.Section14Record
