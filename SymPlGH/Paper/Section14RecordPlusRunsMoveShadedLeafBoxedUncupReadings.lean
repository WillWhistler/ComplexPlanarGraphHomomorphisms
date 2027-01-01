module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTreeStep
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesLocsState
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapIFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFresh

/-!
# The runs of the shaded doubled leaf: the readings while the cups of `W` are absorbed (proof of Lemma 14.23, Step
'the wiring record' (d))

The closed tree `tu₀` of the leaf has the items `V G₁ G₂`: for the leaf at `x` (`slSide d = false`) `G₁` are the items
of the trees of the left side and `G₂` the far side of `2b`; for the leaf at `y` `G₁` are the near sides of `I` and
`G₂` the far sides of the crossings of the trees of the left side. Put into the box, the face `W` reads the near sides
of the fresh crossings in place of these items (`slNK`) and the box reads their far sides backwards (`slFK`):

* for the leaf at `x`: `W` reads `near(V) near(G₁) far(L) S_h M' near(I) near(G₂)`, the box
  `far(G₂) far(G₁) far(V)`;
* for the leaf at `y`: `W` reads `near(V) near(G₁) 2b⁺ S_h M' ℓ near(G₂)`, the box `far(G₂) far(G₁) far(V)`.

So the record with the closed tree in the box is a record of the shape `Record.boxStage`
(`Record.slTreeBoxed_eq_stage`), and so is the record with the cups absorbed (`Record.slUncupped_eq_stage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Items of a tree put into a box -/

/-- The key and the side code of an item. -/
def itemKC (it : RItem) : ℕ × ℕ := (it.key, it.sideCode)

/-- **A block of the items of a tree, in the box**: the near sides of the fresh crossings of its indices. -/
theorem boxNear_block {t : RTree} (kf : ℕ → ℕ) {A B C : List RItem} (ht : t.ritems = A ++ B ++ C)
    (hnd : (t.ritems.map itemKC).Nodup) :
    B.map (boxNear t kf) = (List.range B.length).map fun i =>
      (⟨kf (A.length + i), some false, (tItem t (A.length + i)).node⟩ : RItem) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map] at h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  have hlt : A.length + i < t.ritems.length := by rw [ht]; simp; omega
  have hget : t.ritems[A.length + i] = B[i] := by
    simp only [ht, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
    simp
  have hmem : B[i] ∈ t.ritems := by rw [← hget]; exact List.getElem_mem _
  have hkey : B[i].key ∈ t.keys := RTree.vac_ritems_key_mem t _ hmem
  have hidx : tIdx t B[i].key B[i].sideCode = A.length + i := by
    unfold tIdx
    rw [List.findIdx_eq hlt]
    refine ⟨by simp [hget], fun j hj => ?_⟩
    simp only [decide_eq_false_iff_not, not_and]
    intro hk hc
    have hlj : j < t.ritems.length := by omega
    have e : (t.ritems.map itemKC)[j]'(by simpa using hlj) =
        (t.ritems.map itemKC)[A.length + i]'(by simpa using hlt) := by
      simp only [List.getElem_map, itemKC, hget, hk, hc]
    have := (hnd.getElem_inj_iff).mp e
    omega
  have hnode : (tItem t (A.length + i)).node = B[i].node := by
    unfold tItem; rw [List.getD_eq_getElem _ _ hlt, hget]
  unfold boxNear
  rw [if_pos hkey, hidx, hnode]

/-- Items with keys outside `t` stay in the box. -/
theorem boxNear_out {t : RTree} (kf : ℕ → ℕ) {Y : List RItem} (h : ∀ it ∈ Y, it.key ∉ t.keys) :
    Y.map (boxNear t kf) = Y := by
  conv_rhs => rw [← List.map_id Y]
  refine List.map_congr_left fun it hit => ?_
  unfold boxNear; rw [if_neg (h it hit)]; rfl

theorem range_add_reverse_map {α : Type} (f : ℕ → α) (p q : ℕ) :
    (List.range (p + q)).reverse.map f =
      (List.range q).reverse.map (fun i => f (p + i)) ++ (List.range p).reverse.map f := by
  simp [List.range_add, List.map_reverse, Function.comp_def]

theorem itemKC_inj_of_vacPair {l : List RItem} (h : (l.map RItem.vacPair).Nodup) : (l.map itemKC).Nodup := by
  have e : l.map itemKC = (l.map RItem.vacPair).map fun x =>
      (x.1, match x.2 with | some false => nearSide | some true => farSide | none => readSide) := by
    rw [List.map_map]; rfl
  rw [e]
  refine h.map_on fun a _ b _ hab => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk.injEq] at hab
  obtain ⟨rfl, h2⟩ := hab
  rcases a2 with _ | _ | _ <;> rcases b2 with _ | _ | _ <;> simp_all [nearSide, farSide, readSide]

/-- Two items of disjoint parts of a list whose keys and side codes are distinct have distinct keys and side codes. -/
theorem kc_ne_of_perm {l T O : List RItem} (hnd : (l.map itemKC).Nodup) (hp : l.Perm (T ++ O)) {a b : RItem}
    (ha : a ∈ T) (hb : b ∈ O) : itemKC a ≠ itemKC b := by
  have h' := (hp.map itemKC).nodup_iff.mp hnd
  rw [List.map_append, List.nodup_append] at h'
  exact h'.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)

/-! ## Index lists -/

/-- The indices `o, …, o + m - 1`. -/
def slRem (o m : ℕ) : List ℕ := (List.range m).map (o + ·)

theorem mem_slRem {o m j : ℕ} : j ∈ slRem o m ↔ o ≤ j ∧ j < o + m := by
  unfold slRem
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨j - o, by omega, by omega⟩

theorem slRem_nodup (o m : ℕ) : (slRem o m).Nodup :=
  List.nodup_range.map fun a b h => by simpa using h

theorem keep_range_last (p q : ℕ) : keepIdx (List.range (p + q)) (slRem p q) = List.range p := by
  unfold keepIdx
  rw [List.range_add, List.filter_append]
  rw [List.filter_eq_self.mpr fun j hj => by
    simp only [decide_eq_true_eq, mem_slRem]; simp at hj; omega]
  rw [List.filter_eq_nil_iff.mpr fun j hj => by
    simp only [decide_eq_true_eq, mem_slRem, not_not]; simp at hj; omega]
  simp

theorem keep_range_mid (p q w : ℕ) :
    keepIdx (List.range (p + q + w)) (slRem p q) = List.range p ++ slRem (p + q) w := by
  unfold keepIdx
  rw [List.range_add, List.range_add, List.filter_append, List.filter_append]
  rw [List.filter_eq_self.mpr fun j hj => by
    simp only [decide_eq_true_eq, mem_slRem]; simp at hj; omega]
  rw [List.filter_eq_nil_iff.mpr fun j hj => by
    simp only [decide_eq_true_eq, mem_slRem, not_not]; simp at hj; omega]
  rw [List.filter_eq_self.mpr fun j hj => by
    simp only [decide_eq_true_eq, mem_slRem]; simp at hj; omega]
  simp [slRem]

theorem keep_after_mid (p q w : ℕ) :
    keepIdx (List.range p ++ slRem (p + q) w) (slRem (p + q) w) = List.range p := by
  unfold keepIdx
  rw [List.filter_append]
  rw [List.filter_eq_self.mpr fun j hj => by
    simp only [decide_eq_true_eq, mem_slRem]; simp at hj; omega]
  rw [List.filter_eq_nil_iff.mpr fun j hj => by
    simp only [decide_eq_true_eq, not_not]; exact hj]
  simp

namespace Record

/-! ## The blocks -/

section Blocks

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The near sides of the fresh crossings of the items `o, …, o + m - 1` of the closed tree of the leaf.** -/
def slNK (o m : ℕ) : List RItem :=
  (List.range m).map fun i => ⟨r.slBoxKf ops R d (o + i), some false, (tItem (r.slTu₀ d) (o + i)).node⟩

/-- **Their far sides, the last first.** -/
def slFK (o m : ℕ) : List RItem :=
  (List.range m).reverse.map fun i => ⟨r.slBoxKf ops R d (o + i), some true, (tItem (r.slTu₀ d) (o + i)).node⟩

/-- The items of the trees of the left side, through the re-rooting. -/
abbrev slLI : List RItem := (r.sbLeftItems d).map (r.slRl d)

/-- The far sides of the crossings of the trees of the left side, through the re-rooting. -/
abbrev slFL : List RItem := (r.slFarL d).map (r.slRl d)

/-- The near sides of `I`, through the re-rooting. -/
abbrev slNI : List RItem := (r.slNearI d).map (r.slRl d)

/-- The far side of `2b`, through the re-rooting. -/
abbrev slB2 : List RItem := (r.sbSide2b d true).map (r.slRl d)

/-- **The graft part of the closed tree of the leaf after `V`**: `ℓ 2b⁺` for the leaf at `x`, `near(I) far(L)` for
the leaf at `y`. -/
abbrev slTuG : List RItem := if r.graph.slSide d then r.slNI d ++ r.slFL d else r.slLI d ++ r.slB2 d

/-- The face `W`. -/
abbrev slIW : ℕ := Section14Record.faceOf r (r.graph.L d)

/-- The darts of the face `W`. -/
abbrev slFst : List ℕ := (r.faces.getD (r.slIW d) ([], [], 0)).1

/-- The trees before the fresh crossings, in the box and after it. -/
abbrev slVT : List (ℕ × RTree) :=
  (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil) ++ r.slMidTrees d

/-- The content of `W` with the cup of `I` and without the cups of the trees of the left side. -/
abbrev slCI : ℕ := (slCupWrite R.program (r.sbIPieces d) (r.slPosI R d) (R.exprs, (r.slRf₂ ops d).2.node)).2

/-- The box of the leaf with its cups, as a content. -/
abbrev slCB : ℕ := (r.slCoarse ops scale d N).2.node

/-- A record of the shape between the box and the cups absorbed. -/
abbrev slStage (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) : Record :=
  (r.slTreeRec ops R d).boxStage (r.slIW d) (r.slFst d) (r.slVT d) (r.slTreeRec ops R d) (r.slTu₀ d)
    (r.slBoxKf ops R d) js rdW cW rdB (r.slCB ops scale d N)

theorem freshKs_near (o m : ℕ) :
    (freshKs (r.slTreeRec ops R d) (r.slTu₀ d) (r.slBoxKf ops R d) (slRem o m)).map uncupNear = r.slNK ops R d o m := by
  simp [freshKs, slRem, slNK, uncupNear]

theorem freshKs_far (o m : ℕ) :
    ((freshKs (r.slTreeRec ops R d) (r.slTu₀ d) (r.slBoxKf ops R d) (slRem o m)).map uncupFar).reverse =
      r.slFK ops R d o m := by
  simp [freshKs, slRem, slFK, uncupFar, List.map_reverse]

theorem slFK_add (p q w : ℕ) : r.slFK ops R d 0 (p + q + w) =
    r.slFK ops R d (p + q) w ++ r.slFK ops R d p q ++ r.slFK ops R d 0 p := by
  unfold slFK
  rw [range_add_reverse_map, range_add_reverse_map]
  simp [Nat.add_assoc]

/-! ## The record with the closed tree in the box -/

/-- **The record with the closed tree of the leaf in the box has the shape between the box and the cups absorbed**,
the other faces reading no item of the tree. -/
theorem slTreeBoxed_eq_stage (hlt : r.slTuIdx d < (r.sbRrTrees d).length)
    (hW : r.slIW d < r.faces.length)
    (hout : ∀ f, f < r.faces.length → f ≠ r.slIW d → ∀ it ∈ Record.faceReading
      ((r.slPreBox ops R d).faces.getD f ([], [], 0)), it.key ∉ (r.slTu₀ d).keys) :
    r.slTreeBoxed ops scale R d N = r.slStage ops scale R d N (List.range (r.slTu₀ d).ritems.length)
      ((r.slPreRead d).map (boxNear (r.slTu₀ d) (r.slBoxKf ops R d))) (r.slCupExprs ops R d).2
      (r.slFK ops R d 0 (r.slTu₀ d).ritems.length) := by
  set S := r.slTreeRec ops R d with hS
  have hSv : S.vertexTrees = (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d := rfl
  have hSf : S.faces = (r.slPreBox ops R d).faces := rfl
  have hv : S.vertexTrees.set (r.slTuIdx d) ((S.vertexTrees.getD (r.slTuIdx d) (0, .equality .nil)).1, .equality .nil) =
      r.slVT d := by
    have hg : S.vertexTrees.getD (r.slTuIdx d) (0, .equality .nil) = (r.slTuRoot d, r.slTu₀ d) := by
      rw [hSv, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hlt),
        List.getElem?_set_self hlt]
      rfl
    rw [hg, hSv, List.set_append_left _ _ (by simpa using hlt), List.set_set]
  have hfl : (r.slPreBox ops R d).faces.length = r.faces.length := slPreBox_faces_length ops r R d
  have hf : S.faces.map (fun f => (f.1, f.2.1.map (List.map (boxNear (r.slTu₀ d) (r.slBoxKf ops R d))), f.2.2)) =
      S.faces.set (r.slIW d) (r.slFst d, [(r.slPreRead d).map (boxNear (r.slTu₀ d) (r.slBoxKf ops R d))],
        (r.slCupExprs ops R d).2) := by
    refine List.ext_getElem (by simp) fun f h1 h2 => ?_
    simp only [List.length_map] at h1
    rw [List.getElem_map]
    by_cases hfW : f = r.slIW d
    · subst hfW
      rw [List.getElem_set_self]
      have e : S.faces[r.slIW d] = (r.slFst d, [r.slPreRead d], (r.slCupExprs ops R d).2) := by
        have := slPreBox_getD_W ops r R d hW
        rw [List.getD_eq_getElem _ _ (by rw [hfl]; exact hW)] at this
        exact this
      rw [e]; simp
    · rw [List.getElem_set_ne (Ne.symm hfW)]
      have hall : ∀ L ∈ (S.faces[f]).2.1, ∀ it ∈ L, it.key ∉ (r.slTu₀ d).keys := by
        intro L hL it hit
        refine hout f (by rw [← hfl]; exact h1) hfW it ?_
        rw [faceReading_mem_iff, List.getD_eq_getElem _ _ (by rw [← hSf]; exact h1)]
        exact List.mem_flatten.mpr ⟨L, hL, hit⟩
      have e : (S.faces[f]).2.1.map (List.map (boxNear (r.slTu₀ d) (r.slBoxKf ops R d))) = (S.faces[f]).2.1 := by
        conv_rhs => rw [← List.map_id (S.faces[f]).2.1]
        exact List.map_congr_left fun L hL => boxNear_out _ (hall L hL)
      rw [e]
  have hb : r.slFK ops R d 0 (r.slTu₀ d).ritems.length = (List.range (r.slTu₀ d).ritems.length).reverse.map
      fun j => (⟨r.slBoxKf ops R d j, some true, (tItem (r.slTu₀ d) j).node⟩ : RItem) := by
    simp [slFK]
  show ({ S with
    vertexTrees := S.vertexTrees.set (r.slTuIdx d)
      ((S.vertexTrees.getD (r.slTuIdx d) (0, .equality .nil)).1, .equality .nil) ++
      S.freshTrees (r.slTu₀ d) (r.slBoxKf ops R d) (r.slTu₀ d).ritems.length
    faces := S.faces.map (fun f => (f.1, f.2.1.map (List.map (boxNear (r.slTu₀ d) (r.slBoxKf ops R d))), f.2.2)) ++
      [([], [(List.range (r.slTu₀ d).ritems.length).reverse.map fun j =>
        (⟨r.slBoxKf ops R d j, some true, (tItem (r.slTu₀ d) j).node⟩ : RItem)], r.slCB ops scale d N)] } : Record) = _
  rw [hv, hf, hb]
  rfl

/-- **The record with the cups absorbed has the shape between the box and the cups absorbed.** -/
theorem slUncupped_eq_stage : r.slUncupped ops scale R d N = r.slStage ops scale R d N (List.range (r.slNV₀ d))
    (r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)) (r.slRf₂ ops d).2.node (r.slBoxCr d ++ r.slVFar ops R d) :=
  rfl

theorem slVNear_eq : r.slVNear ops R d = r.slNK ops R d 0 (r.slNV₀ d) := by
  simp [slVNear, slNK]

theorem slVFar_eq : r.slVFar ops R d = r.slFK ops R d 0 (r.slNV₀ d) := by
  simp [slVFar, slFK]

theorem mem_slNK {o m : ℕ} {it : RItem} (h : it ∈ r.slNK ops R d o m) :
    ∃ i < m, it = ⟨r.slBoxKf ops R d (o + i), some false, (tItem (r.slTu₀ d) (o + i)).node⟩ := by
  unfold slNK at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem mem_slFK {o m : ℕ} {it : RItem} (h : it ∈ r.slFK ops R d o m) :
    ∃ i < m, it = ⟨r.slBoxKf ops R d (o + i), some true, (tItem (r.slTu₀ d) (o + i)).node⟩ := by
  unfold slFK at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp (List.mem_reverse.mp hi), rfl⟩

theorem slNK_mem {o m i : ℕ} (hi : i < m) :
    (⟨r.slBoxKf ops R d (o + i), some false, (tItem (r.slTu₀ d) (o + i)).node⟩ : RItem) ∈ r.slNK ops R d o m :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-! ## The readings of `W` in the box -/

theorem slBoxL_x (hs : r.graph.slSide d = false) : r.slBoxL d = r.slLI d ++ r.slFL d := by
  simp [slBoxL, hs]

theorem slBoxX_x (hs : r.graph.slSide d = false) : r.slBoxX d = r.slNI d ++ r.slB2 d := by
  simp [slBoxX, hs]

theorem slBoxL_y (hs : r.graph.slSide d = true) : r.slBoxL d = r.slNI d ++ r.slB2 d := by
  simp [slBoxL, hs]

theorem slBoxX_y (hs : r.graph.slSide d = true) : r.slBoxX d = r.slLI d ++ r.slFL d := by
  simp [slBoxX, hs]

theorem slBoxCr_x (hs : r.graph.slSide d = false) : r.slBoxCr d = r.slNI d ++ r.slFL d := by
  simp [slBoxCr, hs]

theorem slBoxCr_y (hs : r.graph.slSide d = true) : r.slBoxCr d = r.slLI d ++ r.slB2 d := by
  simp [slBoxCr, hs]

theorem slPreRead_blocks_x (hs : r.graph.slSide d = false) : r.slPreRead d =
    r.slBoxV d ++ r.slLI d ++ r.slFL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++ r.slB2 d := by
  rw [slPreRead_blocks, slBoxL_x r d hs, slBoxX_x r d hs]; simp

theorem slPreRead_blocks_y (hs : r.graph.slSide d = true) : r.slPreRead d =
    r.slBoxV d ++ r.slNI d ++ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slLI d ++ r.slFL d := by
  rw [slPreRead_blocks, slBoxL_y r d hs, slBoxX_y r d hs]; simp

/-- **The reading of `W` with the closed tree in the box, for the leaf at `x`.** -/
theorem slBoxedRead_x (hs : r.graph.slSide d = false) (htu : (r.slTu₀ d).ritems = r.slBoxV d ++ r.slTuG d)
    (hnd : ((r.slTu₀ d).ritems.map itemKC).Nodup)
    (hout : ∀ it ∈ r.slFL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slNI d, it.key ∉ (r.slTu₀ d).keys) :
    (r.slPreRead d).map (boxNear (r.slTu₀ d) (r.slBoxKf ops R d)) =
      r.slNK ops R d 0 (r.slBoxV d).length ++ r.slNK ops R d (r.slBoxV d).length (r.slLI d).length ++ r.slFL d ++
        r.slBoxSg d ++ r.slBoxM d ++ r.slNI d ++
        r.slNK ops R d ((r.slBoxV d).length + (r.slLI d).length) (r.slB2 d).length := by
  have ht : (r.slTu₀ d).ritems = r.slBoxV d ++ r.slLI d ++ r.slB2 d := by
    rw [htu]; simp [slTuG, hs]
  have h1 := boxNear_block (r.slBoxKf ops R d) (A := []) (B := r.slBoxV d) (C := r.slLI d ++ r.slB2 d)
    (by rw [ht]; simp) hnd
  have h2 := boxNear_block (r.slBoxKf ops R d) (A := r.slBoxV d) (B := r.slLI d) (C := r.slB2 d) ht hnd
  have h3 := boxNear_block (r.slBoxKf ops R d) (A := r.slBoxV d ++ r.slLI d) (B := r.slB2 d) (C := []) (by rw [ht]; simp) hnd
  have o1 := boxNear_out (r.slBoxKf ops R d) (Y := r.slFL d) fun it h => hout it (by simp [h])
  have o2 := boxNear_out (r.slBoxKf ops R d) (Y := r.slBoxSg d) fun it h => hout it (by simp [h])
  have o3 := boxNear_out (r.slBoxKf ops R d) (Y := r.slBoxM d) fun it h => hout it (by simp [h])
  have o4 := boxNear_out (r.slBoxKf ops R d) (Y := r.slNI d) fun it h => hout it (by simp [h])
  rw [slPreRead_blocks_x r d hs]
  simp only [List.map_append, h1, h2, h3, o1, o2, o3, o4, List.length_append, List.length_nil]
  simp [slNK]

/-- **The reading of `W` with the closed tree in the box, for the leaf at `y`.** -/
theorem slBoxedRead_y (hs : r.graph.slSide d = true) (htu : (r.slTu₀ d).ritems = r.slBoxV d ++ r.slTuG d)
    (hnd : ((r.slTu₀ d).ritems.map itemKC).Nodup)
    (hout : ∀ it ∈ r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slLI d, it.key ∉ (r.slTu₀ d).keys) :
    (r.slPreRead d).map (boxNear (r.slTu₀ d) (r.slBoxKf ops R d)) =
      r.slNK ops R d 0 (r.slBoxV d).length ++ r.slNK ops R d (r.slBoxV d).length (r.slNI d).length ++ r.slB2 d ++
        r.slBoxSg d ++ r.slBoxM d ++ r.slLI d ++
        r.slNK ops R d ((r.slBoxV d).length + (r.slNI d).length) (r.slFL d).length := by
  have ht : (r.slTu₀ d).ritems = r.slBoxV d ++ r.slNI d ++ r.slFL d := by
    rw [htu]; simp [slTuG, hs]
  have h1 := boxNear_block (r.slBoxKf ops R d) (A := []) (B := r.slBoxV d) (C := r.slNI d ++ r.slFL d)
    (by rw [ht]; simp) hnd
  have h2 := boxNear_block (r.slBoxKf ops R d) (A := r.slBoxV d) (B := r.slNI d) (C := r.slFL d) ht hnd
  have h3 := boxNear_block (r.slBoxKf ops R d) (A := r.slBoxV d ++ r.slNI d) (B := r.slFL d) (C := []) (by rw [ht]; simp) hnd
  have o1 := boxNear_out (r.slBoxKf ops R d) (Y := r.slB2 d) fun it h => hout it (by simp [h])
  have o2 := boxNear_out (r.slBoxKf ops R d) (Y := r.slBoxSg d) fun it h => hout it (by simp [h])
  have o3 := boxNear_out (r.slBoxKf ops R d) (Y := r.slBoxM d) fun it h => hout it (by simp [h])
  have o4 := boxNear_out (r.slBoxKf ops R d) (Y := r.slLI d) fun it h => hout it (by simp [h])
  rw [slPreRead_blocks_y r d hs]
  simp only [List.map_append, h1, h2, h3, o1, o2, o3, o4, List.length_append, List.length_nil]
  simp [slNK]

end Blocks

/-! ## The trees and keys before the box -/

section Keys

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (r R : Record) (d : ℕ)

/-- **The trees beside the fresh crossings are trees of the record before the box**, or the emptied tree. -/
theorem slBase_trees {tr : RTree} (h : tr ∈ (r.slTreeRec ops R d).boxBase (r.slVT d)) :
    tr = .equality .nil ∨ tr ∈ (r.slPreBox ops R d).trees := by
  have hpre : (r.slPreBox ops R d).trees = (r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++
      r.stretches.flatMap fun s => s.2.map Prod.snd := rfl
  rw [hpre]
  simp only [Record.boxBase, List.mem_append, List.mem_map, List.mem_flatMap] at h ⊢
  rcases h with ⟨x, hx, rfl⟩ | ⟨s, hs, x, hx, rfl⟩
  · rcases hx with hx | hx
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact .inr (.inl ⟨x, .inl hx, rfl⟩)
      · exact .inl rfl
    · refine .inr (.inl ⟨x, .inr ?_, rfl⟩)
      rw [sbNewCross_eq]
      unfold slMidTrees at hx
      split at hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ hx
  · have hs' : s ∈ r.slBoxStretches d := hs
    unfold slBoxStretches at hs'
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs'
    refine .inr (.inr ⟨s₀, hs₀, x, ?_, rfl⟩)
    split at hx
    · exact (List.mem_filter.mp hx).1
    · exact hx

theorem slBase_cross {x : ℕ × ℕ} (h : x ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.crossingsKN) :
    x ∈ (r.slPreBox ops R d).trees.flatMap RTree.crossingsKN := by
  obtain ⟨tr, htr, hx⟩ := List.mem_flatMap.mp h
  rcases slBase_trees ops r R d htr with rfl | htr'
  · simp [RTree.crossingsKN, RForest.crossingsKN] at hx
  · exact List.mem_flatMap.mpr ⟨tr, htr', hx⟩

theorem slBase_read {x : ℕ × ℕ × ℕ} (h : x ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.readoutsKND) :
    x ∈ (r.slPreBox ops R d).trees.flatMap RTree.readoutsKND := by
  obtain ⟨tr, htr, hx⟩ := List.mem_flatMap.mp h
  rcases slBase_trees ops r R d htr with rfl | htr'
  · simp [RTree.readoutsKND, RForest.readoutsKND] at hx
  · exact List.mem_flatMap.mpr ⟨tr, htr', hx⟩

theorem slBase_cross_lt {x : ℕ × ℕ}
    (h : x ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.crossingsKN) :
    x.1 < (r.slPreBox ops R d).sbKeyBound := by
  obtain ⟨tr, htr, hx⟩ := List.mem_flatMap.mp (slBase_cross ops r R d h)
  exact slPreBox_key_lt ops r R d (List.mem_flatMap.mpr ⟨tr, htr, RTree.crossKey_mem tr x hx⟩)

theorem slBase_read_lt {x : ℕ × ℕ × ℕ}
    (h : x ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.readoutsKND) :
    x.1 < (r.slPreBox ops R d).sbKeyBound := by
  obtain ⟨tr, htr, hx⟩ := List.mem_flatMap.mp (slBase_read ops r R d h)
  exact slPreBox_key_lt ops r R d (List.mem_flatMap.mpr ⟨tr, htr, RTree.readKey_mem tr x hx⟩)

theorem slBase_keyNode (hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup) {κ p p' : ℕ}
    (h : (κ, p) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.crossingsKN ∨
      ∃ e, (κ, p, e) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.readoutsKND)
    (h' : (κ, p') ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.crossingsKN ∨
      ∃ e, (κ, p', e) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.readoutsKND) : p = p' := by
  refine trees_keyNode_unique (κ := κ) hkeys ?_ ?_
  · rcases h with h | ⟨e, h⟩
    · exact .inl (slBase_cross ops r R d h)
    · exact .inr ⟨e, slBase_read ops r R d h⟩
  · rcases h' with h | ⟨e, h⟩
    · exact .inl (slBase_cross ops r R d h)
    · exact .inr ⟨e, slBase_read ops r R d h⟩

theorem slFreshKey_ge (j : ℕ) : (r.slPreBox ops R d).sbKeyBound ≤ r.slBoxKf ops R d j := by
  simp only [slBoxKf, slFreshKey]; omega

/-! ## The items of the closed tree in the readings -/

/-- **A reading item with a key of the closed tree of the leaf is one of its items**, by key and side. -/
theorem slTwin
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d)
    (hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup)
    (hitems : ∀ f, f < (r.slPreBox ops R d).faces.length →
      ∀ it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)),
      (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems (r.slPreBox ops R d)) ∨
        (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems (r.slPreBox ops R d)))
    {f : ℕ} (hf : f < (r.slPreBox ops R d).faces.length) {it : RItem}
    (hit : it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)))
    (hκ : it.key ∈ (r.slTu₀ d).keys) : ∃ it' ∈ (r.slTu₀ d).ritems, itemKC it' = itemKC it := by
  set S' := r.slTreeRec ops R d with hS'
  have hpk := slTreeRec_perm ops r R d treeAdd_keys hidx hdarts hE
  have hpc := slTreeRec_perm ops r R d treeAdd_crossT hidx hdarts hE
  have hpr := slTreeRec_perm ops r R d treeAdd_readouts hidx hdarts hE
  have hk' : (S'.trees.flatMap RTree.keys).Nodup := hpk.nodup_iff.mpr hkeys
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp hidx).1
  have hi : S'.vertexTrees[r.slTuIdx d]? = some (r.slTuRoot d, r.slTu₀ d) := by
    show ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d)[r.slTuIdx d]? = _
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_self hlt]
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems S' ↔ (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d) := by
    intro κ p
    unfold Record.crossingItems
    rw [flatMap_crossingsKN_T, flatMap_crossingsKN_T]
    exact (hpc.map _).mem_iff
  have hrd : ∀ κ p d', (κ, p, d') ∈ Record.readoutItems S' ↔
      (κ, p, d') ∈ Record.readoutItems (r.slPreBox ops R d) := fun κ p d' => hpr.mem_iff
  obtain ⟨it', h1, h2, h3⟩ := treeBoxed_read hi hk' (fun f hf it hit => by
      rcases hitems f hf it hit with ⟨b, hb, p, hp⟩ | ⟨hb, p, d', hp⟩
      · exact .inl ⟨b, hb, p, (hcr _ _).mpr hp⟩
      · exact .inr ⟨hb, p, d', (hrd _ _ _).mpr hp⟩) f hf it hit hκ
  exact ⟨it', h1, by simp [itemKC, h2, h3]⟩

theorem side_eq_of_itemKC {a b : RItem} (h : itemKC a = itemKC b) : a.vacPair = b.vacPair := by
  simp only [itemKC, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  unfold RItem.vacPair
  rw [h1]
  congr 1
  unfold RItem.sideCode at h2
  rcases ha : a.side with _ | _ | _ <;> rcases hb : b.side with _ | _ | _ <;>
    simp_all [nearSide, farSide, readSide]

/-- **No other face reads an item of the closed tree of the leaf**, the items of `W` being among the items of the
closed tree and the items of the record having distinct keys and sides. -/
theorem slOut_other (hW : r.slIW d < r.faces.length)
    (hk : ((r.slPreBox ops R d).allItems.map RItem.vacPair).Nodup)
    (hsub : ∀ it ∈ (r.slTu₀ d).ritems, it ∈ r.slPreRead d)
    (twin : ∀ {f : ℕ}, f < (r.slPreBox ops R d).faces.length → ∀ {it : RItem},
      it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)) →
      it.key ∈ (r.slTu₀ d).keys → ∃ it' ∈ (r.slTu₀ d).ritems, itemKC it' = itemKC it) :
    ∀ f, f < r.faces.length → f ≠ r.slIW d → ∀ it ∈ Record.faceReading
      ((r.slPreBox ops R d).faces.getD f ([], [], 0)), it.key ∉ (r.slTu₀ d).keys := by
  intro f hf hfW it hit hκ
  have hfl : (r.slPreBox ops R d).faces.length = r.faces.length := slPreBox_faces_length ops r R d
  obtain ⟨it', h1, h2⟩ := twin (by rw [hfl]; exact hf) hit hκ
  have hv := side_eq_of_itemKC h2
  have hit' : it' ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD (r.slIW d) ([], [], 0)) := by
    rw [slPreBox_reading_W ops r R d hW]; exact hsub it' h1
  rw [allItems_pairs_eq] at hk
  have hpw := (List.nodup_flatMap.mp hk).2
  rw [List.pairwise_iff_getElem] at hpw
  have hf' : f < (r.slPreBox ops R d).faces.length := by rw [hfl]; exact hf
  have hW' : r.slIW d < (r.slPreBox ops R d).faces.length := by rw [hfl]; exact hW
  rw [faceReading_mem_iff, List.getD_eq_getElem _ _ hf'] at hit
  rw [faceReading_mem_iff, List.getD_eq_getElem _ _ hW'] at hit'
  rcases Nat.lt_or_gt_of_ne hfW with hlt | hlt
  · exact hpw f (r.slIW d) hf' hW' hlt (List.mem_map_of_mem hit) (by rw [← hv]; exact List.mem_map_of_mem hit')
  · exact hpw (r.slIW d) f hW' hf' hlt (List.mem_map_of_mem hit') (by rw [hv]; exact List.mem_map_of_mem hit)

/-- **The items of `W` outside the closed tree of the leaf have keys outside it**, and its items have distinct keys
and sides. -/
theorem slOut_W (hW : r.slIW d < r.faces.length)
    (hk : ((r.slPreBox ops R d).allItems.map RItem.vacPair).Nodup)
    {T O : List RItem} (hp : (r.slPreRead d).Perm (T ++ O)) (ht : (r.slTu₀ d).ritems = T)
    (twin : ∀ {f : ℕ}, f < (r.slPreBox ops R d).faces.length → ∀ {it : RItem},
      it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)) →
      it.key ∈ (r.slTu₀ d).keys → ∃ it' ∈ (r.slTu₀ d).ritems, itemKC it' = itemKC it) :
    (∀ it ∈ O, it.key ∉ (r.slTu₀ d).keys) ∧ ((r.slTu₀ d).ritems.map itemKC).Nodup ∧
      ∀ it ∈ (r.slTu₀ d).ritems, it ∈ r.slPreRead d := by
  have hfl : (r.slPreBox ops R d).faces.length = r.faces.length := slPreBox_faces_length ops r R d
  have hW' : r.slIW d < (r.slPreBox ops R d).faces.length := by rw [hfl]; exact hW
  have hnd : ((r.slPreRead d).map itemKC).Nodup := by
    have := faceReading_nodup_of_keyed hk hW'
    rw [slPreBox_reading_W ops r R d hW] at this
    exact itemKC_inj_of_vacPair this
  refine ⟨fun it hit hκ => ?_, ?_, fun it hit => hp.mem_iff.mpr (List.mem_append_left _ (ht ▸ hit))⟩
  · have hitW : it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD (r.slIW d) ([], [], 0)) := by
      rw [slPreBox_reading_W ops r R d hW]; exact hp.mem_iff.mpr (List.mem_append_right _ hit)
    obtain ⟨it', h1, h2⟩ := twin hW' hitW hκ
    rw [ht] at h1
    exact kc_ne_of_perm hnd hp h1 hit h2
  · have h' := (hp.map itemKC).nodup_iff.mp hnd
    rw [List.map_append] at h'
    rw [ht]
    exact (List.nodup_append.mp h').1

end Keys

end Record

end SymPlGH.Paper.Section14Record
