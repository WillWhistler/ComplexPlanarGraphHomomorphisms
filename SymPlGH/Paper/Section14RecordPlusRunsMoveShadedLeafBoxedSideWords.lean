module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedStretchWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxItemsNamed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxStart
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupFacts

/-!
# The runs of the shaded doubled leaf: the strings of the sides after the box (proof of Lemma 14.23)

After the box the trees of the stretches `I` and `J` on the side away from the leaf stay trees, and so do the new
crossings outside the closed tree of the leaf: the crossings of the trees of the left side for the leaf at `x`, the
crossing `2b` for the leaf at `y`. So, on both sides of the leaf, and with no re-keying:

* the items `C_r` that the cups pair with the graft part read the strings of the output list of the box
  (`Record.slBoxRec_Cr_words`);
* the stretch `A` on the edge of `L d` reads, before the box, what the end of `M'` reads after it: the near side of
  `2b` for the leaf at `y`, the near sides of `J` for the leaf at `x` (`Record.slBoxRec_A_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- Nodes beyond those of the trees of the left side are not read by the near sides. -/
theorem sbStretchNear_nodes_append : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (A extra : List (Option ℕ)),
    A.length = (fs.filter fun f => !f.1).length → sbStretchNear fs ks (A ++ extra) = sbStretchNear fs ks A
  | [], _, _, _, _ => rfl
  | f :: fs, ks, A, extra, hl => by
    by_cases hf : f.1 = true
    · simp only [sbStretchNear, hf, ↓reduceIte]
      rw [sbStretchNear_nodes_append fs ks A extra (by simpa [hf] using hl)]
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
        cases A with
        | nil => simp [hf'] at hl
        | cons a A' => exact ⟨a, A', rfl⟩
      have hl' : A'.length = (fs.filter fun f => !f.1).length := by simpa [hf'] using hl
      simp only [sbStretchNear, hf', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.headD_cons,
        List.tail_cons]
      cases a with
      | none => exact sbStretchNear_nodes_append fs ks.tail A' extra hl'
      | some p => rw [sbStretchNear_nodes_append fs ks.tail A' extra hl']

/-- Nodes beyond those of the trees of the left side make no crossings. -/
theorem sbStretchCross_nodes_append : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (A extra : List (Option ℕ)),
    A.length = (fs.filter fun f => !f.1).length → sbStretchCross fs ks (A ++ extra) = sbStretchCross fs ks A
  | [], _, _, _, _ => rfl
  | f :: fs, ks, A, extra, hl => by
    by_cases hf : f.1 = true
    · simp only [sbStretchCross, hf, ↓reduceIte]
      rw [sbStretchCross_nodes_append fs ks A extra (by simpa [hf] using hl)]
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
        cases A with
        | nil => simp [hf'] at hl
        | cons a A' => exact ⟨a, A', rfl⟩
      have hl' : A'.length = (fs.filter fun f => !f.1).length := by simpa [hf'] using hl
      simp only [sbStretchCross, hf', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.headD_cons,
        List.tail_cons]
      cases a with
      | none => exact sbStretchCross_nodes_append fs ks.tail A' extra hl'
      | some p => rw [sbStretchCross_nodes_append fs ks.tail A' extra hl']

namespace Record

section Box

variable {K₂ : RecordKit} {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K₂ Kt₂ letters₂ bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **A tree of `I` or `J` on the side away from the leaf is a tree after the box.** -/
theorem slBoxRec_kept_stretch {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I)
    (hf1 : f.1 ≠ r.graph.slSide d) : f.2 ∈ (r.slBoxRec ops scale R d N).rtrees := by
  show _ ∈ (r.slBoxTrees ops scale R d N).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd
  refine List.mem_append_right _ ?_
  have hsel : ∀ E, (E = r.graph.sbE₁ d ∨ E = r.graph.sbE₂ d) → f ∈ (r.stretches.lookup E).getD [] →
      f.2 ∈ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd := by
    intro E hEq hE
    cases hl : r.stretches.lookup E with
    | none => rw [hl] at hE; cases hE
    | some l =>
      rw [hl] at hE
      refine List.mem_flatMap.mpr ⟨(E, l.filter fun g => g.1 != r.graph.slSide d), ?_, ?_⟩
      · unfold Record.slBoxStretches
        exact List.mem_map.mpr ⟨(E, l), mem_of_lookup' hl, by simp [hEq]⟩
      · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hE, bne_iff_ne.mpr hf1⟩)
  rcases List.mem_append.mp hf with h1 | h1
  · exact hsel _ (.inr rfl) h1
  · exact hsel _ (.inl rfl) h1

/-- **A crossing of a tree of the left side is a tree after the box**, for the leaf at `x`. -/
theorem slBoxRec_leftCross_mem (hs : r.graph.slSide d = false) {κ p : ℕ}
    (hm : (0, RTree.crossing κ p true (.equality .nil)) ∈
      sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) :
    RTree.crossing κ p true (.equality .nil) ∈ (r.slBoxRec ops scale R d N).rtrees := by
  show _ ∈ (r.slBoxTrees ops scale R d N).map Prod.snd ++ _
  refine List.mem_append_left _ ?_
  unfold Record.slBoxTrees
  simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_append, List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨_, hm, rfl⟩))

/-- **The crossing `2b` is a tree after the box**, for the leaf at `y`. -/
theorem slBoxRec_2b_mem (hs : r.graph.slSide d = true) {p : ℕ} (hp : (r.sbParts d).sI.1 = some p) :
    RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil) ∈ (r.slBoxRec ops scale R d N).rtrees := by
  show _ ∈ (r.slBoxTrees ops scale R d N).map Prod.snd ++ _
  rw [Record.slBoxTrees_eq]
  refine List.mem_append_left _ (List.mem_map.mpr ⟨(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil)),
    List.mem_append_left _ (List.mem_append_right _ ?_), rfl⟩)
  simp [Record.slMidTrees, hs, crossTreeOf, hp]

variable {r} {d}

theorem map_slRl_id {l : List RItem} (H : ∀ it ∈ l, r.slRl d it = it) : l.map (r.slRl d) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left H

section Facts

variable {K : RecordKit} (hI : RunInv K r) (h : SLShape r d)
include hI h

theorem slStretch_tree_off {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) {it : RItem}
    (hit : it ∈ f.2.ritems) : r.slRl d it = it := by
  refine slRl_off fun hk => ?_
  have hst : f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
    have hlk : ∀ E, f ∈ (r.stretches.lookup E).getD [] → f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
      intro E hE
      cases hl : r.stretches.lookup E with
      | none => rw [hl] at hE; cases hE
      | some l =>
        rw [hl] at hE
        exact List.mem_flatMap.mpr ⟨(E, l), mem_of_lookup' hl, List.mem_map_of_mem hE⟩
    rcases List.mem_append.mp hf with h1 | h1
    · exact hlk _ h1
    · exact hlk _ h1
  exact sl_stretch_off hI h hst _ (RTree.ritems_key_mem _ it hit) hk

theorem slLeftKeys_ge : ∀ κ ∈ r.sbLeftKeys d, r.sbKeyBound ≤ κ := by
  intro κ hκ; unfold Record.sbLeftKeys at hκ
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ; omega

theorem slCross_item_ge {fs : List (Bool × RTree)} {ks : List ℕ} {ns : List (Option ℕ)} (hks : ∀ κ ∈ ks, r.sbKeyBound ≤ κ)
    (hl : ks.length = ns.length) {it : RItem}
    (hm : (0, RTree.crossing it.key it.node true (.equality .nil)) ∈ sbStretchCross fs ks ns) :
    r.slRl d it = it := by
  obtain ⟨κ', hκ', p', e⟩ := sbStretchCross_keys _ _ _ hl _ hm
  simp only [Prod.mk.injEq, RTree.crossing.injEq] at e
  exact Record.relabel_of_ge h (by rw [e.2.1]; exact hks κ' hκ')

theorem slSide2b_id (c : Bool) : ∀ it ∈ r.sbSide2b d c, r.slRl d it = it := by
  intro it hit
  unfold Record.sbSide2b at hit
  split at hit
  · simp only [List.mem_singleton] at hit
    subst hit
    exact Record.relabel_of_ge h (by simp only; omega)
  · cases hit

theorem slNear_id {fs : List (Bool × RTree)} (hfs : ∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I)
    {ks : List ℕ} {ns : List (Option ℕ)} (hks : ∀ κ ∈ ks, r.sbKeyBound ≤ κ) (hl : ks.length = ns.length) :
    ∀ it ∈ sbStretchNear fs ks ns, r.slRl d it = it := by
  intro it hit
  rcases sbStretchNear_items _ _ _ it hit with ⟨f, hf, hi⟩ | ⟨c, -, hm⟩
  · exact slStretch_tree_off hI h (hfs f hf) hi
  · exact slCross_item_ge hI h hks hl hm

theorem slFar_id {fs : List (Bool × RTree)} {ks : List ℕ} {ns : List (Option ℕ)}
    (hks : ∀ κ ∈ ks, r.sbKeyBound ≤ κ) (hl : ks.length = ns.length) :
    ∀ it ∈ sbStretchFar fs ks ns, r.slRl d it = it := by
  intro it hit
  obtain ⟨c, -, hm⟩ := sbStretchFar_items _ _ _ it hit
  exact slCross_item_ge hI h hks hl hm

theorem slLeftKeys_length : (r.sbLeftKeys d).length = (r.sbParts d).sL.1.length := by simp [Record.sbLeftKeys]

/-- The program of the strings of the trees of the left side extends the program of the string of `I`, and the
facts of the stretch on the programs before and after the strings of `J`. -/
theorem sl_strings_facts :
    Backward (r.sbParts d).sI.2 ∧ StretchOK (r.sbParts d).sI.2 (r.sbParts d).J ∧
      Backward (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 ∧
      StretchOK (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I ∧
      (r.sbParts d).sL = ((leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).1 ++
        (leftNodes (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I).1,
        (leftNodes (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I).2) ∧
      (∃ more, (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 = (r.sbParts d).sI.2 ++ more) ∧
      (∃ more, (r.sbParts d).sL.2 = (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 ++ more) := by
  obtain ⟨⟨mr, hmr⟩, hBI, -⟩ := Record.sb_sI_spec hI d
  have hok := Record.sl_JI_ok (d := d) hI
  have hsL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 (r.sbJI d) := rfl
  have hsplit := leftNodes_append (r.sbParts d).sI.2 (r.sbParts d).J (r.sbParts d).I
  have hokJ : StretchOK (r.sbParts d).sI.2 (r.sbParts d).J := fun f hf => hok f (List.mem_append_left _ hf)
  obtain ⟨mJ, emJ⟩ := leftNodes_ext hBI hokJ
  have hBJ : Backward (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 := (leftNodes_spec _ _ hBI fun f hf =>
    RTree.nodesBelow_le (by rw [hmr]; simp) f.2 (Record.sb_JI_fine hI d f (List.mem_append_left _ hf)).1).2.1
  have hokI' : StretchOK (r.sbParts d).sI.2 (r.sbParts d).I := fun f hf => hok f (List.mem_append_right _ hf)
  have hokI : StretchOK (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I :=
    StretchOK.mono hokI' (by rw [emJ]; simp)
  have hsL' : (r.sbParts d).sL = ((leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).1 ++
      (leftNodes (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I).1,
      (leftNodes (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I).2) := by
    rw [hsL]; exact hsplit
  refine ⟨hBI, hokJ, hBJ, hokI, hsL', ⟨mJ, emJ⟩, ?_⟩
  rw [hsL']
  exact leftNodes_ext hBJ hokI

omit h in
theorem slLeftJ_eq : r.slLeftJ d = (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).1.length :=
  (leftNodes_length _ _).2.symm

end Facts

section Words

variable {K : RecordKit} (hI : RunInv K r) (h : SLShape r d)
  (hP : ((r.slPreBox ops R d).rtrees.flatMap RTree.keys).Nodup)
  (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more)
include hI h hP hRL

/-- The near sides of `J` read the string of its contour after the box, for the leaf at `x`. -/
theorem slBoxRec_nearJ_words (hs : r.graph.slSide d = false) :
    (r.slNearJ d).flatMap (r.slBoxRec ops scale R d N).itemWord =
      itemsString R.program (stretchContour (r.sbParts d).J) := by
  obtain ⟨hBI, hokJ, hBJ, hokI, hsL, hJe, hLe⟩ := sl_strings_facts hI h
  have hndB := slBoxRec_keys_nodup ops scale r R d N hP
  have hlen : (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).1.length =
      ((r.sbParts d).J.filter fun f => !f.1).length := (leftNodes_length _ _).2
  have hN : r.slNearJ d = sbStretchNear (r.sbParts d).J (r.sbLeftKeys d)
      (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).1 := by
    unfold slNearJ; rw [hsL]; exact sbStretchNear_nodes_append _ _ _ _ hlen
  rw [hN]
  refine sbStretchNear_words hndB _ _ hBI hokJ ?_ ?_ ?_
  · obtain ⟨m, hm⟩ := hRL
    obtain ⟨m', hm'⟩ := hLe
    exact ⟨m' ++ m, by show R.program = _; rw [hm, hm', List.append_assoc]⟩
  · intro f hf hf1
    exact slBoxRec_kept_stretch ops scale r R d N (List.mem_append_left _ hf) (by rw [hs, hf1]; decide)
  · intro κ p hm
    refine slBoxRec_leftCross_mem ops scale r R d N hs ?_
    rw [sbStretchCross_append_rg, hsL, sbStretchCross_nodes_append _ _ _ _ hlen]
    exact List.mem_append_left _ hm

/-- The near sides of `I` read the string of its contour after the box, for the leaf at `x`. -/
theorem slBoxRec_nearI_words (hs : r.graph.slSide d = false) :
    (r.slNearI d).flatMap (r.slBoxRec ops scale R d N).itemWord =
      itemsString R.program (stretchContour (r.sbParts d).I) := by
  obtain ⟨hBI, hokJ, hBJ, hokI, hsL, hJe, hLe⟩ := sl_strings_facts hI h
  have hndB := slBoxRec_keys_nodup ops scale r R d N hP
  have hJlen := slLeftJ_eq (r := r) (d := d) hI
  have hdrop : (r.sbParts d).sL.1.drop (r.slLeftJ d) =
      (leftNodes (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I).1 := by
    rw [hsL, hJlen, List.drop_left]
  have hN : r.slNearI d = sbStretchNear (r.sbParts d).I ((r.sbLeftKeys d).drop (r.slLeftJ d))
      (leftNodes (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 (r.sbParts d).I).1 := by
    unfold slNearI; rw [hdrop]
  rw [hN]
  refine sbStretchNear_words hndB _ _ hBJ hokI ?_ ?_ ?_
  · obtain ⟨m, hm⟩ := hRL
    exact ⟨m, by show R.program = _; rw [hm, hsL]⟩
  · intro f hf hf1
    exact slBoxRec_kept_stretch ops scale r R d N (List.mem_append_right _ hf) (by rw [hs, hf1]; decide)
  · intro κ p hm
    refine slBoxRec_leftCross_mem ops scale r R d N hs ?_
    rw [sbStretchCross_append_rg]
    refine List.mem_append_right _ ?_
    have e : ((r.sbParts d).J.filter fun f => !f.1).length = r.slLeftJ d := rfl
    rw [e, hdrop]
    exact hm

/-- The far sides of the crossings of the trees of the left side read the dual of their string after the box, for
the leaf at `x`. -/
theorem slBoxRec_farL_words (hs : r.graph.slSide d = false) :
    (r.slFarL d).flatMap (r.slBoxRec ops scale R d N).itemWord =
      itemsString R.program (dualList (stretchContour ((r.sbJI d).filter fun f => !f.1))) := by
  obtain ⟨⟨mr, hmr⟩, hBI, -⟩ := Record.sb_sI_spec hI d
  have hok := Record.sl_JI_ok (d := d) hI
  have hsL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 (r.sbJI d) := rfl
  have hndB := slBoxRec_keys_nodup ops scale r R d N hP
  unfold slFarL
  rw [hsL]
  refine sbStretchFar_words hndB _ _ hBI hok ?_ ?_
  · obtain ⟨m, hm⟩ := hRL
    exact ⟨m, by show R.program = _; rw [hm, hsL]⟩
  · intro κ p hm
    refine slBoxRec_leftCross_mem ops scale r R d N hs ?_
    rw [hsL]; exact hm

/-- **The items `C_r` read the strings of the output list of the box of the leaf** (see the head of the file). -/
theorem slBoxRec_Cr_words :
    (r.slBoxCr d).flatMap (r.slBoxRec ops scale R d N).itemWord = itemsString R.program (r.slCfine d) := by
  have hndB := slBoxRec_keys_nodup ops scale r R d N hP
  have hJIs : ∀ f ∈ r.sbJI d, f ∈ (r.sbParts d).J ++ (r.sbParts d).I := fun f hf => hf
  have hkl := slLeftKeys_length (r := r) (d := d) hI h
  cases hs : r.graph.slSide d
  · have hCr : r.slBoxCr d = r.slNearI d ++ r.slFarL d := by
      unfold Record.slBoxCr; rw [hs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine map_slRl_id fun it hit => ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact slNear_id hI h (fun f hf => List.mem_append_right _ hf)
          (fun κ hκ => slLeftKeys_ge hI h κ (List.mem_of_mem_drop hκ)) (by simp [hkl]) it h1
      · exact slFar_id hI h (slLeftKeys_ge hI h) hkl it h1
    have hCf : r.slCfine d = stretchContour (r.sbParts d).I ++
        dualList (stretchContour ((r.sbJI d).filter fun f => !f.1)) := by
      unfold Record.slCfine; rw [hs]; rfl
    rw [hCr, hCf, List.flatMap_append, itemsString_append_sl, slBoxRec_nearI_words ops scale R N hI h hP hRL hs,
      slBoxRec_farL_words ops scale R N hI h hP hRL hs]
  · have hCr : r.slBoxCr d = r.sbLeftItems d ++ r.sbSide2b d true := by
      unfold Record.slBoxCr; rw [hs]
      simp only [↓reduceIte]
      refine map_slRl_id fun it hit => ?_
      rcases List.mem_append.mp hit with h1 | h1
      · unfold Record.sbLeftItems at h1
        obtain ⟨f, hf, hitf⟩ := List.mem_flatMap.mp h1
        exact slStretch_tree_off hI h (List.mem_filter.mp hf).1 hitf
      · exact slSide2b_id hI h true it h1
    have hCf : r.slCfine d = stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) ++
        dualList (stretchContour (r.sbParts d).I) := by
      unfold Record.slCfine; rw [hs]; rfl
    rw [hCr, hCf, List.flatMap_append, itemsString_append_sl]
    congr 1
    · have hmemB : ∀ f ∈ ((r.sbParts d).J ++ (r.sbParts d).I).filter (fun f => !f.1),
          f.2 ∈ (r.slBoxRec ops scale R d N).rtrees := by
        intro f hf
        obtain ⟨hf₁, hf₂⟩ := List.mem_filter.mp hf
        exact slBoxRec_kept_stretch ops scale r R d N hf₁ (by rw [hs]; simpa using hf₂)
      exact stretch_itemWords hndB _ hmemB
    · cases hsI : (r.sbParts d).sI.1 with
      | none =>
        have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
        have hs0 : r.sbSide2b d true = [] := by unfold Record.sbSide2b; rw [hsI]
        rw [hs0, hc]; rfl
      | some p =>
        have hs1 : r.sbSide2b d true = [⟨2 * r.sbKeyBound, some true, p⟩] := by
          unfold Record.sbSide2b; rw [hsI]
        rw [hs1, itemsString_dualList_sl]
        have hlb : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
          intro x hx
          obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
          exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
        obtain ⟨hBI, hokJ, hBJ, hokI, hsL, hJe, hLe⟩ := sl_strings_facts hI h
        have hW : ∃ more, R.program = (pushAll r.program (stretchContour (r.sbParts d).I)).2 ++ more := by
          obtain ⟨m, hm⟩ := hRL
          obtain ⟨m', hm'⟩ := hLe
          obtain ⟨m'', hm''⟩ := hJe
          have hsI2 : (r.sbParts d).sI.2 = (pushAll r.program (stretchContour (r.sbParts d).I)).2 := rfl
          exact ⟨m'' ++ m' ++ m, by rw [hm, hm', hm'', hsI2]; simp only [List.append_assoc]⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [itemWord_far_inv_sw hndB (slBoxRec_2b_mem ops scale r R d N hs hsI)]
        show WordNode.dualWord (R.program.word p) = _
        rw [pushAll_word_ext_sw hI.backward hlb hsI hW]

/-- **The stretch `A` before the box reads what the end of `M'` reads after it** (see the head of the file). -/
theorem slBoxRec_A_words (hRLd : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d) :
    (r.slA d).flatMap r.itemWord =
      (if r.graph.slSide d then r.sbSide2b d false else r.slNearJ d).flatMap (r.slBoxRec ops scale R d N).itemWord := by
  have hndB := slBoxRec_keys_nodup ops scale r R d N hP
  obtain ⟨hsF, hsT⟩ := Record.sl_stretch_sides (r := r) (d := d) hRLd hFF
  obtain ⟨hBI, hokJ, hBJ, hokI, hsL, hJe, hLe⟩ := sl_strings_facts hI h
  obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
  have hRr : ∃ more, R.program = r.program ++ more := by
    obtain ⟨m, hm⟩ := hRL
    obtain ⟨m', hm'⟩ := hLe
    obtain ⟨m'', hm''⟩ := hJe
    exact ⟨mr ++ m'' ++ m' ++ m, by rw [hm, hm', hm'', hmr]; simp only [List.append_assoc]⟩
  have hlb : ∀ (fs : List (Bool × RTree)), (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
      ∀ x ∈ stretchContour fs, x.1 < r.program.length := by
    intro fs hfs x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (hfs f hf)).1 x hx
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(hsF hs).2, stretch_itemWords hI.keysNodup (r.sbParts d).J
      (fun f hf => r.mem_trees_lookup (r.graph.sbE₂ d) f hf), slBoxRec_nearJ_words ops scale R N hI h hP hRL hs]
    obtain ⟨m, hm⟩ := hRr
    rw [hm, itemsString_extend _ _ _ (hlb _ fun f hf => List.mem_append_left _ hf)]
  · simp only [↓reduceIte]
    rw [(hsT hs).2, stretch_itemWords hI.keysNodup (r.sbParts d).I
      (fun f hf => r.mem_trees_lookup (r.graph.sbE₁ d) f hf)]
    cases hsI : (r.sbParts d).sI.1 with
    | none =>
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have hs0 : r.sbSide2b d false = [] := by unfold Record.sbSide2b; rw [hsI]
      rw [hs0, hc]; rfl
    | some p =>
      have hs1 : r.sbSide2b d false = [⟨2 * r.sbKeyBound, some false, p⟩] := by
        unfold Record.sbSide2b; rw [hsI]
      have hlI := hlb (r.sbParts d).I fun f hf => List.mem_append_right _ hf
      have hW : ∃ more, R.program = (pushAll r.program (stretchContour (r.sbParts d).I)).2 ++ more := by
        obtain ⟨m, hm⟩ := hRL
        obtain ⟨m', hm'⟩ := hLe
        obtain ⟨m'', hm''⟩ := hJe
        have hsI2 : (r.sbParts d).sI.2 = (pushAll r.program (stretchContour (r.sbParts d).I)).2 := rfl
        exact ⟨m'' ++ m' ++ m, by rw [hm, hm', hm'', hsI2]; simp only [List.append_assoc]⟩
      rw [hs1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [itemWord_near_inv_sw hndB (slBoxRec_2b_mem ops scale r R d N hs hsI)]
      show _ = R.program.word p
      rw [pushAll_word_ext_sw hI.backward hlI hsI hW]
      obtain ⟨m, hm⟩ := hRr
      rw [hm, itemsString_extend _ _ _ hlI]

end Words

end Box

end Record

end SymPlGH.Paper.Section14Record
