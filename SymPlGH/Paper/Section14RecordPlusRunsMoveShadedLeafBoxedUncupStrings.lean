module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStringReach
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePay
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareGraft

/-!
# The runs of the shaded doubled leaf: the strings of the trees of the left side (Lemma
14.39(d))

Along a stretch, the nodes of the strings of its trees of the left side (`leftNodes`) read the strings of their
contours. So:

* the near sides of a stretch (`sbStretchNear`) read as many letters as its items, and the far sides of its crossings
  (`sbStretchFar`) as many as the items of its trees of the left side (`sbStretch_near_len`, `sbStretch_far_len`);
* the pieces of these strings read as many letters as the items of the trees of the left side
  (`leftPieces_letters`);
* a letter that an item of a tree of the left side reaches is reached from the far side of its crossing
  (`sbStretch_far_reach`); a letter of the program that a near side reaches is reached from an item of a tree of the
  left side, or the near side is an item of the contour of the stretch (`sbStretch_near_reach`).

For the record before the box these are the string facts used to absorb the cups of `W` (`Record.slUncup_strings`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## One tree -/

theorem crossWord_len_us (ws : WordProgram) (p : ℕ) (b : Bool) : (crossWord ws p b).length = (ws.word p).length := by
  unfold crossWord; split <;> simp [dualWord_length]

theorem itemsString_len_us (ws : WordProgram) (l : List (ℕ × Bool)) :
    (itemsString ws l).length = (l.map fun x => (ws.word x.1).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [itemsString, crossWord_len_us] at ih ⊢

/-- **The items of a tree read as many letters as the string of its contour.** -/
theorem tree_items_len {ws W : WordProgram} {t : RTree} (hnd : t.keys.Nodup) (hl : ∀ x ∈ t.contour, x.1 < ws.length)
    (hW : ∃ more, W = ws ++ more) : sbItemsLen W t.ritems = (itemsString ws t.contour).length := by
  obtain ⟨more, rfl⟩ := hW
  rw [itemsString_len_us, ← RTree.zitems_fst, ← RTree.zitems_snd]
  unfold sbItemsLen
  rw [List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨hnode, -⟩ := RTree.zitems_inv t hnd z hz
  have hz2 : z.2 ∈ t.contour := by rw [← RTree.zitems_snd]; exact List.mem_map_of_mem hz
  simp only [Function.comp_apply, hnode]
  rw [word_prefix _ _ _ (hl _ hz2)]

/-- An item of a tree stands at an entry of its contour, with its node. -/
theorem item_in_contour {t : RTree} (hnd : t.keys.Nodup) {it : RItem} (h : it ∈ t.ritems) :
    ∃ x ∈ t.contour, x.1 = it.node := by
  rw [← RTree.zitems_fst] at h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  exact ⟨z.2, by rw [← RTree.zitems_snd]; exact List.mem_map_of_mem hz, (RTree.zitems_inv t hnd z hz).1.symm⟩

/-- An entry of the contour of a tree is the node of one of its items. -/
theorem contour_in_items {t : RTree} (hnd : t.keys.Nodup) {x : ℕ × Bool} (h : x ∈ t.contour) :
    ∃ it ∈ t.ritems, it.node = x.1 := by
  rw [← RTree.zitems_snd] at h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  exact ⟨z.1, by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hz, (RTree.zitems_inv t hnd z hz).1⟩

theorem pushAll_word_eq {ws : WordProgram} (hB : Backward ws) {l : List (ℕ × Bool)} (hl : ∀ x ∈ l, x.1 < ws.length)
    {P : ℕ} (hP : (pushAll ws l).1 = some P) : (pushAll ws l).2.word P = itemsString ws l := by
  obtain ⟨-, -, -, hw, -⟩ := pushAll_spec hB l hl
  rw [← hw, hP]; rfl

/-! ## Along a stretch -/

/-- The facts of the trees of a stretch on a program. -/
def StretchOK (ws : WordProgram) (fs : List (Bool × RTree)) : Prop :=
  ∀ f ∈ fs, (∀ x ∈ f.2.contour, x.1 < ws.length) ∧ f.2.keys.Nodup

theorem StretchOK.tail {ws : WordProgram} {f : Bool × RTree} {fs : List (Bool × RTree)} (h : StretchOK ws (f :: fs)) :
    StretchOK ws fs := fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem StretchOK.mono {ws ws' : WordProgram} {fs : List (Bool × RTree)} (h : StretchOK ws fs)
    (hle : ws.length ≤ ws'.length) : StretchOK ws' fs := fun g hg =>
  ⟨fun x hx => lt_of_lt_of_le ((h g hg).1 x hx) hle, (h g hg).2⟩

/-- The program after the strings of a stretch extends the program before them. -/
theorem leftNodes_ext {ws : WordProgram} (hB : Backward ws) {fs : List (Bool × RTree)} (h : StretchOK ws fs) :
    ∃ more, (leftNodes ws fs).2 = ws ++ more := by
  induction fs generalizing ws with
  | nil => exact ⟨[], by simp [leftNodes]⟩
  | cons f fs ih =>
    by_cases hf : f.1 = true
    · simp only [leftNodes, hf, ↓reduceIte]; exact ih hB h.tail
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour (h f List.mem_cons_self).1
      obtain ⟨m₂, e₂⟩ := ih hB₁ (h.tail.mono (by rw [e₁]; simp))
      simp only [leftNodes, hf', Bool.false_eq_true, ↓reduceIte, stringNode]
      exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩

theorem wordsExt_trans_us {a b c : WordProgram} (h₁ : ∃ m, b = a ++ m) (h₂ : ∃ m, c = b ++ m) : ∃ m, c = a ++ m := by
  obtain ⟨m₁, rfl⟩ := h₁; obtain ⟨m₂, rfl⟩ := h₂; exact ⟨m₁ ++ m₂, by simp⟩

/-- **The near sides of a stretch read as many letters as its items.** -/
theorem sbStretch_near_len : ∀ {ws W : WordProgram} (fs : List (Bool × RTree)) (ks : List ℕ), Backward ws →
    StretchOK ws fs → (∃ more, W = (leftNodes ws fs).2 ++ more) →
    sbItemsLen W (sbStretchNear fs ks (leftNodes ws fs).1) = sbItemsLen W (stretchItemsOf fs)
  | _, _, [], _, _, _, _ => rfl
  | ws, W, f :: fs, ks, hB, h, hW => by
    by_cases hf : f.1 = true
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [e] at hW ⊢
      have ih := sbStretch_near_len fs ks hB h.tail hW
      simp only [sbStretchNear, hf, ↓reduceIte, stretchItemsOf, List.flatMap_cons, sbItemsLen_append] at ih ⊢
      rw [ih]
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨hl, hnd⟩ := h f List.mem_cons_self
      obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour hl
      have h₁ : StretchOK (pushAll ws f.2.contour).2 fs := h.tail.mono (by rw [e₁]; simp)
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf', stringNode]
      rw [e] at hW ⊢
      have ih := sbStretch_near_len fs ks.tail hB₁ h₁ hW
      have hWp : ∃ more, W = (pushAll ws f.2.contour).2 ++ more := wordsExt_trans_us (leftNodes_ext hB₁ h₁) hW
      have hWs : ∃ more, W = ws ++ more := wordsExt_trans_us ⟨m₁, e₁⟩ hWp
      simp only [sbStretchNear, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      rw [show stretchItemsOf (f :: fs) = f.2.ritems ++ stretchItemsOf fs by simp [stretchItemsOf],
        sbItemsLen_append, ← ih]
      cases hP : (pushAll ws f.2.contour).1 with
      | none =>
        have hc := pushAll_none_iff ws _ hP
        rw [ritems_nil_of_contour hc]; simp [sbItemsLen]
      | some P =>
        have hPl : P < (pushAll ws f.2.contour).2.length := (pushAll_spec hB f.2.contour hl).2.2.1 P hP
        obtain ⟨mp, hmp⟩ := hWp
        have hwP : (W.word P).length = (itemsString ws f.2.contour).length := by
          rw [hmp, word_prefix _ _ _ hPl, pushAll_word_eq hB hl hP]
        rw [tree_items_len hnd hl hWs]
        simp only [sbItemsLen, List.map_cons, List.sum_cons]
        rw [hwP]

/-- **The far sides of the crossings of a stretch read as many letters as the items of its trees of the left side.** -/
theorem sbStretch_far_len : ∀ {ws W : WordProgram} (fs : List (Bool × RTree)) (ks : List ℕ), Backward ws →
    StretchOK ws fs → (∃ more, W = (leftNodes ws fs).2 ++ more) →
    sbItemsLen W (sbStretchFar fs ks (leftNodes ws fs).1) =
      sbItemsLen W ((fs.filter fun f => !f.1).flatMap fun f => f.2.ritems)
  | _, _, [], _, _, _, _ => rfl
  | ws, W, f :: fs, ks, hB, h, hW => by
    by_cases hf : f.1 = true
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [e] at hW ⊢
      have ih := sbStretch_far_len fs ks hB h.tail hW
      simp only [sbStretchFar, hf, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true] at ih ⊢
      exact ih
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨hl, hnd⟩ := h f List.mem_cons_self
      obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour hl
      have h₁ : StretchOK (pushAll ws f.2.contour).2 fs := h.tail.mono (by rw [e₁]; simp)
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf', stringNode]
      rw [e] at hW ⊢
      have ih := sbStretch_far_len fs ks.tail hB₁ h₁ hW
      have hWp : ∃ more, W = (pushAll ws f.2.contour).2 ++ more := wordsExt_trans_us (leftNodes_ext hB₁ h₁) hW
      have hWs : ∃ more, W = ws ++ more := wordsExt_trans_us ⟨m₁, e₁⟩ hWp
      simp only [sbStretchFar, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        List.filter_cons, Bool.not_false, List.flatMap_cons]
      rw [sbItemsLen_append, ← ih]
      cases hP : (pushAll ws f.2.contour).1 with
      | none =>
        have hc := pushAll_none_iff ws _ hP
        rw [ritems_nil_of_contour hc]; simp [sbItemsLen]
      | some P =>
        have hPl : P < (pushAll ws f.2.contour).2.length := (pushAll_spec hB f.2.contour hl).2.2.1 P hP
        obtain ⟨mp, hmp⟩ := hWp
        have hwP : (W.word P).length = (itemsString ws f.2.contour).length := by
          rw [hmp, word_prefix _ _ _ hPl, pushAll_word_eq hB hl hP]
        rw [sbItemsLen_append, tree_items_len hnd hl hWs]
        simp only [sbItemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [hwP]
        omega

/-- **The pieces of the strings of the trees of the left side read as many letters as their items.** -/
theorem leftPieces_letters {ws W : WordProgram} (fs : List (Bool × RTree)) (hB : Backward ws) (h : StretchOK ws fs)
    (hW : ∃ more, W = (leftNodes ws fs).2 ++ more) :
    (itemsWord W (fwdItems (leftPieces ws fs))).length =
      sbItemsLen W ((fs.filter fun f => !f.1).flatMap fun f => f.2.ritems) := by
  have hl : ∀ x ∈ stretchContour (fs.filter fun f => !f.1), x.1 < ws.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact (h f (List.mem_filter.mp hf).1).1 x hx
  obtain ⟨hpw, -⟩ := flatMap_word_of_forall₂ (leftPieces_forall₂ fs hB hl hW)
  have hWs : ∃ more, W = ws ++ more := wordsExt_trans_us (leftNodes_ext hB h) hW
  rw [itemsWord_fwdItems']
  have e1 : ((leftPieces ws fs).map W.word).flatten = (leftPieces ws fs).flatMap W.word := by simp [List.flatMap]
  rw [e1, hpw]
  unfold stretchContour
  rw [show ((fs.filter fun f => !f.1).flatMap fun f => f.2.ritems) =
    stretchItemsOf (fs.filter fun f => !f.1) from rfl]
  generalize hg : fs.filter (fun f => !f.1) = gs
  have hgs : ∀ g ∈ gs, (∀ x ∈ g.2.contour, x.1 < ws.length) ∧ g.2.keys.Nodup := by
    intro g hg'; rw [← hg] at hg'; exact h g (List.mem_filter.mp hg').1
  clear hg hpw e1 hl
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have ih' := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hlg, hndg⟩ := hgs g List.mem_cons_self
    simp only [List.flatMap_cons, itemsString, List.flatMap_append, List.length_append, stretchItemsOf,
      sbItemsLen_append] at ih' ⊢
    rw [ih']
    congr 1
    obtain ⟨more, rfl⟩ := hWs
    rw [tree_items_len hndg (ws := ws ++ more) (fun x hx => by have := hlg x hx; simp; omega) ⟨[], by simp⟩]
    rfl

/-- **A letter that an item of a tree of the left side reaches is reached from the far side of its crossing.** -/
theorem sbStretch_far_reach : ∀ {ws W : WordProgram} (fs : List (Bool × RTree)) (ks : List ℕ), Backward ws →
    StretchOK ws fs → (∃ more, W = (leftNodes ws fs).2 ++ more) →
    ∀ it ∈ (fs.filter fun f => !f.1).flatMap (fun f => f.2.ritems), ∀ q, ProgReach W it.node q →
      ∃ it' ∈ sbStretchFar fs ks (leftNodes ws fs).1, ProgReach W it'.node q
  | _, _, [], _, _, _, _, it, hit, _, _ => by simp at hit
  | ws, W, f :: fs, ks, hB, h, hW, it, hit, q, hR => by
    by_cases hf : f.1 = true
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [e] at hW ⊢
      simp only [List.filter_cons, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hit
      simp only [sbStretchFar, hf, ↓reduceIte]
      exact sbStretch_far_reach fs ks hB h.tail hW it hit q hR
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨hl, hnd⟩ := h f List.mem_cons_self
      obtain ⟨⟨m₁, e₁⟩, hB₁, hacc, -, -⟩ := pushAll_spec hB f.2.contour hl
      have h₁ : StretchOK (pushAll ws f.2.contour).2 fs := h.tail.mono (by rw [e₁]; simp)
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf', stringNode]
      rw [e] at hW ⊢
      have hWp : ∃ more, W = (pushAll ws f.2.contour).2 ++ more := wordsExt_trans_us (leftNodes_ext hB₁ h₁) hW
      simp only [List.filter_cons, hf', Bool.not_false, ↓reduceIte, List.flatMap_cons, List.mem_append] at hit
      simp only [sbStretchFar, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      rcases hit with hit | hit
      · obtain ⟨x, hx, hxn⟩ := item_in_contour hnd hit
        obtain ⟨P, hP⟩ := pushAll_some ws (l := f.2.contour) (List.ne_nil_of_mem hx)
        rw [hP]
        refine ⟨⟨ks.headD 0, some true, P⟩, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        obtain ⟨mp, hmp⟩ := hWp
        have hr := pushAll_reach_items hB f.2.contour hl P hP x hx
        have hr' : ProgReach W P x.1 := by
          rw [hmp]; exact (progReach_append hB₁ mp (hacc P hP)).mpr hr
        rw [← hxn] at hR
        exact progReach_trans hr' hR
      · obtain ⟨it', h1, h2⟩ := sbStretch_far_reach fs ks.tail hB₁ h₁ hW it hit q hR
        cases hP : (pushAll ws f.2.contour).1 with
        | none => exact ⟨it', h1, h2⟩
        | some P => exact ⟨it', List.mem_append_left _ h1, h2⟩

/-- **A letter that a near side of a stretch reaches** is reached from an item of a tree of the left side, or the near
side has the node of an entry of the contour of the stretch. -/
theorem sbStretch_near_reach : ∀ {ws W : WordProgram} (fs : List (Bool × RTree)) (ks : List ℕ), Backward ws →
    StretchOK ws fs → (∃ more, W = (leftNodes ws fs).2 ++ more) →
    ∀ it ∈ sbStretchNear fs ks (leftNodes ws fs).1, ∀ q c o, W.getD q .empty = .letter c o →
      ProgReach W it.node q →
      (∃ it' ∈ (fs.filter fun f => !f.1).flatMap (fun f => f.2.ritems), ProgReach W it'.node q) ∨
        ∃ x ∈ stretchContour fs, x.1 = it.node
  | _, _, [], _, _, _, _, it, hit, _, _, _, _, _ => by simp [sbStretchNear] at hit
  | ws, W, f :: fs, ks, hB, h, hW, it, hit, q, c, o, hq, hR => by
    by_cases hf : f.1 = true
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [e] at hW hit
      simp only [sbStretchNear, hf, ↓reduceIte, List.mem_append] at hit
      rcases hit with hit | hit
      · obtain ⟨x, hx, hxn⟩ := item_in_contour (h f List.mem_cons_self).2 hit
        exact .inr ⟨x, List.mem_flatMap.mpr ⟨f, List.mem_cons_self, hx⟩, hxn⟩
      · rcases sbStretch_near_reach fs ks hB h.tail hW it hit q c o hq hR with ⟨it', h1, h2⟩ | ⟨x, hx, hxn⟩
        · refine .inl ⟨it', ?_, h2⟩
          simp only [List.filter_cons, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h1
        · exact .inr ⟨x, List.mem_flatMap.mpr (by
            obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
            exact ⟨g, List.mem_cons_of_mem _ hg, hxg⟩), hxn⟩
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨hl, hnd⟩ := h f List.mem_cons_self
      obtain ⟨⟨m₁, e₁⟩, hB₁, hacc, -, -⟩ := pushAll_spec hB f.2.contour hl
      have h₁ : StretchOK (pushAll ws f.2.contour).2 fs := h.tail.mono (by rw [e₁]; simp)
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf', stringNode]
      rw [e] at hW hit
      have hWp : ∃ more, W = (pushAll ws f.2.contour).2 ++ more := wordsExt_trans_us (leftNodes_ext hB₁ h₁) hW
      have lift : ∀ (it' : RItem), (∃ it'' ∈ (fs.filter fun f => !f.1).flatMap (fun f => f.2.ritems),
          ProgReach W it''.node q) →
          ∃ it'' ∈ ((f :: fs).filter fun f => !f.1).flatMap (fun f => f.2.ritems), ProgReach W it''.node q := by
        rintro - ⟨it'', h1, h2⟩
        refine ⟨it'', ?_, h2⟩
        simp only [List.filter_cons, hf', Bool.not_false, ↓reduceIte, List.flatMap_cons]
        exact List.mem_append_right _ h1
      simp only [sbStretchNear, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons] at hit
      have rest : it ∈ sbStretchNear fs ks.tail (leftNodes (pushAll ws f.2.contour).2 fs).1 →
          (∃ it' ∈ ((f :: fs).filter fun f => !f.1).flatMap (fun f => f.2.ritems), ProgReach W it'.node q) ∨
            ∃ x ∈ stretchContour (f :: fs), x.1 = it.node := by
        intro hit
        rcases sbStretch_near_reach fs ks.tail hB₁ h₁ hW it hit q c o hq hR with h1 | ⟨x, hx, hxn⟩
        · exact .inl (lift it h1)
        · exact .inr ⟨x, List.mem_flatMap.mpr (by
            obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
            exact ⟨g, List.mem_cons_of_mem _ hg, hxg⟩), hxn⟩
      cases hP : (pushAll ws f.2.contour).1 with
      | none => rw [hP] at hit; exact rest hit
      | some P =>
        rw [hP] at hit
        rcases List.mem_cons.mp hit with rfl | hit
        · left
          obtain ⟨mp, hmp⟩ := hWp
          rcases pushAll_reach_back hB f.2.contour hl ⟨mp, hmp⟩ P hP hR with ⟨hq1, hq2⟩ | ⟨x, hx, hxr⟩
          · exfalso
            have hget : W.getD q .empty = (pushAll ws f.2.contour).2.getD q .empty := by
              rw [hmp]; exact List.getD_append _ _ _ _ hq2
            exact pushAll_noLetterS ws f.2.contour q hq1 hq2 c o (hget ▸ hq)
          · obtain ⟨it', hit', hn⟩ := contour_in_items hnd hx
            refine ⟨it', ?_, by rw [hn]; exact hxr⟩
            simp only [List.filter_cons, hf', Bool.not_false, ↓reduceIte, List.flatMap_cons]
            exact List.mem_append_left _ hit'
        · exact rest hit

/-- The strings of a stretch cut in two: those of the first part, then those of the second on the program after the
first. -/
theorem leftNodes_append : ∀ (ws : WordProgram) (A B : List (Bool × RTree)),
    leftNodes ws (A ++ B) = ((leftNodes ws A).1 ++ (leftNodes (leftNodes ws A).2 B).1,
      (leftNodes (leftNodes ws A).2 B).2)
  | ws, [], B => by simp [leftNodes]
  | ws, f :: A, B => by
    by_cases hf : f.1 = true
    · simp only [List.cons_append, leftNodes, hf, ↓reduceIte]; exact leftNodes_append ws A B
    · simp only [List.cons_append, leftNodes, hf, Bool.false_eq_true, ↓reduceIte,
        leftNodes_append (stringNode ws f.2.contour).2 A B, List.cons_append]

/-! ## The record before the box -/

section Rec

variable {K : RecordKit} {r : Record} {d : ℕ}

theorem Record.sl_JI_ok (hI : RunInv K r) : StretchOK (r.sbParts d).sI.2 (r.sbJI d) := by
  obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
  intro f hf
  have hft : f.2 ∈ r.trees := by
    rcases List.mem_append.mp hf with hf | hf
    · exact r.mem_trees_lookup _ f hf
    · exact r.mem_trees_lookup _ f hf
  refine ⟨fun x hx => ?_, (List.nodup_flatMap.mp hI.keysNodup).1 _ hft⟩
  have := RTree.contour_below f.2 (Record.sb_JI_fine hI d f hf).1 x hx
  rw [hmr, List.length_append]; omega

/-- **The string facts of the record before the box** for absorbing the cups of `W`, on a program extending the
program of the strings of the trees of the left side. -/
theorem Record.slUncup_strings (hI : RunInv K r) {W : WordProgram}
    (hW : ∃ more, W = (r.sbParts d).sL.2 ++ more) :
    (itemsWord W (fwdItems (r.sbLeftPieces d))).length = sbItemsLen W (r.sbLeftItems d) ∧
    sbItemsLen W (r.slFarL d) = sbItemsLen W (r.sbLeftItems d) ∧
    sbItemsLen W (r.slNearI d) = sbItemsLen W (stretchItemsOf (r.sbParts d).I) ∧
    (∀ it ∈ r.sbLeftItems d, ∀ q c o, W.getD q .empty = .letter c o →
      ProgReach W it.node q → ∃ it' ∈ r.slFarL d, ProgReach W it'.node q) ∧
    (∀ it ∈ r.slNearI d, ∀ q c o, W.getD q .empty = .letter c o →
      ProgReach W it.node q → ∃ it' ∈ r.sbLeftItems d ++ r.sbSide2b d true, ProgReach W it'.node q) := by
  obtain ⟨⟨mr, hmr⟩, hBI, hPI⟩ := Record.sb_sI_spec hI d
  have hok := Record.sl_JI_ok (d := d) hI
  have hsL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 (r.sbJI d) := rfl
  rw [hsL] at hW
  have hLI : r.sbLeftItems d = ((r.sbJI d).filter fun f => !f.1).flatMap fun f => f.2.ritems := rfl
  -- the part `I`
  set wsJ := (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).2 with hwsJ
  have hsplit := leftNodes_append (r.sbParts d).sI.2 (r.sbParts d).J (r.sbParts d).I
  have hJlen : (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).1.length = r.slLeftJ d :=
    (leftNodes_length _ _).2
  have hokJ : StretchOK (r.sbParts d).sI.2 (r.sbParts d).J := fun f hf => hok f (List.mem_append_left _ hf)
  obtain ⟨mJ, emJ⟩ := leftNodes_ext hBI hokJ
  have hBJ : Backward wsJ := (leftNodes_spec _ _ hBI fun f hf =>
    RTree.nodesBelow_le (by rw [hmr]; simp) f.2 (Record.sb_JI_fine hI d f (List.mem_append_left _ hf)).1).2.1
  have hokI' : StretchOK (r.sbParts d).sI.2 (r.sbParts d).I := fun f hf => hok f (List.mem_append_right _ hf)
  have hokI : StretchOK wsJ (r.sbParts d).I := StretchOK.mono hokI' (by rw [hwsJ, emJ]; simp)
  have hWI : ∃ more, W = (leftNodes wsJ (r.sbParts d).I).2 ++ more := by rw [hsplit] at hW; exact hW
  have hNI : r.slNearI d = sbStretchNear (r.sbParts d).I ((r.sbLeftKeys d).drop (r.slLeftJ d))
      (leftNodes wsJ (r.sbParts d).I).1 := by
    unfold slNearI
    congr 1
    rw [hsL, hsplit, ← hJlen, List.drop_left]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hLI, sbLeftPieces_eq]; exact leftPieces_letters _ hBI hok hW
  · rw [hLI]; exact sbStretch_far_len _ _ hBI hok hW
  · rw [hNI]; exact sbStretch_near_len _ _ hBJ hokI hWI
  · intro it hit q c o _ hR
    rw [hLI] at hit
    exact sbStretch_far_reach _ _ hBI hok hW it hit q hR
  · intro it hit q c o hq hR
    rw [hNI] at hit
    rcases sbStretch_near_reach _ _ hBJ hokI hWI it hit q c o hq hR with ⟨it', h1, h2⟩ | ⟨x, hx, hxn⟩
    · refine ⟨it', List.mem_append_left _ ?_, h2⟩
      rw [hLI]
      obtain ⟨g, hg, hit'⟩ := List.mem_flatMap.mp h1
      refine List.mem_flatMap.mpr ⟨g, ?_, hit'⟩
      obtain ⟨hgI, hgl⟩ := List.mem_filter.mp hg
      exact List.mem_filter.mpr ⟨List.mem_append_right _ hgI, hgl⟩
    · have hlb : ∀ y ∈ stretchContour (r.sbParts d).I, y.1 < r.program.length := by
        intro y hy
        obtain ⟨f, hf, hy⟩ := List.mem_flatMap.mp hy
        exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 y hy
      obtain ⟨p, hp⟩ := pushAll_some r.program (l := stretchContour (r.sbParts d).I) (List.ne_nil_of_mem hx)
      have hsI : (r.sbParts d).sI = pushAll r.program (stretchContour (r.sbParts d).I) := rfl
      have hp' : (r.sbParts d).sI.1 = some p := by rw [hsI]; exact hp
      refine ⟨⟨2 * r.sbKeyBound, some true, p⟩, List.mem_append_right _ (by unfold sbSide2b; rw [hp']; simp), ?_⟩
      have hr := pushAll_reach_items hI.backward _ hlb p hp x hx
      obtain ⟨mW, hmW⟩ := wordsExt_trans_us (leftNodes_ext hBI hok) hW
      have hr' : ProgReach W p x.1 := by
        rw [hmW]
        exact (progReach_append hBI mW (hPI p hp')).mpr (by rw [hsI]; exact hr)
      rw [hxn] at hr'
      exact progReach_trans hr' hR

end Rec

end SymPlGH.Paper.Section14Record
