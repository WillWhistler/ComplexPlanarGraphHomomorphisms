module

public import SymPlGH.Even.Direct.BandMarkWord

/-!
# Single coordinates of a band system

See Section 14: the positions are computed from the finished diagram, without scanning the expanded
list. To mark one transition, or to cut a strand at a letter, the band of a coordinate is
split so that the coordinate is a band of its own (`splitBand`, `isolate`): the permutation, the size and the marks of
the transitions do not change (`splitBand_spec`, `isolate_spec`). The marks of chosen bands can then be set
(`setMarks`, `setMarks_spec`), and two bands of one coordinate each can exchange their images (`swapImg`), which changes
the permutation at the two coordinates only (`swapImg_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Replacing a name on a line -/

/-- A name of a line replaced by a list of names. -/
def replaceOn (l : List ℕ) (i : ℕ) (new : List ℕ) : List ℕ := l.flatMap fun j => if j = i then new else [j]

/-- Replacing a coordinate that does not occur leaves the list unchanged. -/
theorem replaceOn_of_not_mem {l : List ℕ} {i : ℕ} (h : i ∉ l) (new : List ℕ) : replaceOn l i new = l := by
  unfold replaceOn
  induction l with
  | nil => rfl
  | cons j l ih =>
      rw [List.flatMap_cons, ih (fun h' => h (List.mem_cons_of_mem _ h'))]
      have hj : j ≠ i := fun e => h (e ▸ List.mem_cons_self)
      simp [hj]

/-- Replacing a coordinate that occurs once splices the new list in its place. -/
theorem replaceOn_split {l₁ l₂ : List ℕ} {i : ℕ} (h₁ : i ∉ l₁) (h₂ : i ∉ l₂) (new : List ℕ) :
    replaceOn (l₁ ++ i :: l₂) i new = l₁ ++ new ++ l₂ := by
  unfold replaceOn
  rw [List.flatMap_append, List.flatMap_cons]
  have e1 := replaceOn_of_not_mem h₁ new
  have e2 := replaceOn_of_not_mem h₂ new
  unfold replaceOn at e1 e2
  rw [e1, e2]
  simp

/-! ## Splitting a band -/

namespace System

variable (S : System Bool)

/-- **A band split at an offset** `t`: the first `t` coordinates of its source interval and the others become two new
bands with its sign and its mark, in the order of its image interval on the image line. -/
def splitBand (i t : ℕ) : System Bool :=
  (S.bands ++ [(t, S.revOf i, S.markOf i), (S.lenOf i - t, S.revOf i, S.markOf i)],
    replaceOn S.src i [S.bands.length, S.bands.length + 1],
    replaceOn S.img i
      (if S.revOf i then [S.bands.length + 1, S.bands.length] else [S.bands.length, S.bands.length + 1]))

variable {S}

/-- A band of positive length has an index below the number of bands. -/
theorem lt_length_of_pos {i : ℕ} (h : 0 < S.lenOf i) : i < S.bands.length := by
  by_contra hi
  unfold lenOf at h
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

/-- Splitting a band leaves the length of every old band unchanged. -/
theorem lenOf_splitBand_old (i t : ℕ) {j : ℕ} (hj : j < S.bands.length) :
    (S.splitBand i t).lenOf j = S.lenOf j := by
  unfold lenOf splitBand
  simp only [bands]
  rw [List.getElem?_append_left hj]

/-- Splitting a band leaves the reversal flag of every old band unchanged. -/
theorem revOf_splitBand_old (i t : ℕ) {j : ℕ} (hj : j < S.bands.length) :
    (S.splitBand i t).revOf j = S.revOf j := by
  unfold revOf splitBand
  simp only [bands]
  rw [List.getElem?_append_left hj]

/-- Splitting a band leaves the image of every old band unchanged. -/
theorem fnOf_splitBand_old (i t : ℕ) {j : ℕ} (hj : j < S.bands.length) :
    (S.splitBand i t).fnOf j = S.fnOf j := by
  unfold fnOf splitBand
  simp only [bands]
  rw [List.getElem?_append_left hj]

/-- The first new band of a split has length `t` and the reversal flag and mark of the split band. -/
theorem getElem?_splitBand_first (i t : ℕ) : (S.splitBand i t).bands[S.bands.length]? =
    some (t, S.revOf i, S.markOf i) := by
  show (S.bands ++ [(t, S.revOf i, S.markOf i), (S.lenOf i - t, S.revOf i, S.markOf i)])[S.bands.length]? = _
  simp

/-- The second new band of a split has the remaining length and the reversal flag and mark of the
split band. -/
theorem getElem?_splitBand_second (i t : ℕ) : (S.splitBand i t).bands[S.bands.length + 1]? =
    some (S.lenOf i - t, S.revOf i, S.markOf i) := by
  show (S.bands ++ [(t, S.revOf i, S.markOf i), (S.lenOf i - t, S.revOf i, S.markOf i)])[S.bands.length + 1]? = _
  simp

/-- The first new band of a split has length `t`. -/
theorem lenOf_splitBand_first (i t : ℕ) : (S.splitBand i t).lenOf S.bands.length = t := by
  unfold lenOf
  rw [getElem?_splitBand_first]
  rfl

/-- The second new band of a split has the remaining length of the split band. -/
theorem lenOf_splitBand_second (i t : ℕ) : (S.splitBand i t).lenOf (S.bands.length + 1) = S.lenOf i - t := by
  unfold lenOf
  rw [getElem?_splitBand_second]
  rfl

/-- The first new band of a split inherits the reversal flag of the split band. -/
theorem revOf_splitBand_first (i t : ℕ) : (S.splitBand i t).revOf S.bands.length = S.revOf i := by
  unfold revOf
  rw [getElem?_splitBand_first]
  rfl

/-- The second new band of a split inherits the reversal flag of the split band. -/
theorem revOf_splitBand_second (i t : ℕ) : (S.splitBand i t).revOf (S.bands.length + 1) = S.revOf i := by
  unfold revOf
  rw [getElem?_splitBand_second]
  rfl

/-- The first new band of a split carries the mark of the split band. -/
theorem fnOf_splitBand_first (i t : ℕ) : (S.splitBand i t).fnOf S.bands.length = some (S.markOf i) := by
  unfold fnOf
  rw [getElem?_splitBand_first]
  rfl

/-- The second new band of a split carries the mark of the split band. -/
theorem fnOf_splitBand_second (i t : ℕ) : (S.splitBand i t).fnOf (S.bands.length + 1) = some (S.markOf i) := by
  unfold fnOf
  rw [getElem?_splitBand_second]
  rfl

end System

/-! ## The starts after a replacement -/

section Starts

variable {len len' : ℕ → ℕ}

/-- **The start of a name kept by a replacement of `i` by names of the same total length.** -/
theorem startOn_replace_old {l₁ l₂ new : List ℕ} {i j : ℕ} (hnd : (l₁ ++ i :: l₂).Nodup) (hjn : j ∉ new)
    (hj : j ∈ l₁ ++ l₂) (hagree : ∀ k ∈ l₁ ++ l₂, len' k = len k) (hsum : (new.map len').sum = len i) :
    startOn len' (l₁ ++ new ++ l₂) j = startOn len (l₁ ++ i :: l₂) j := by
  have hag1 : ∀ k ∈ l₁, len' k = len k := fun k hk => hagree k (List.mem_append_left _ hk)
  have hag2 : ∀ k ∈ l₂, len' k = len k := fun k hk => hagree k (List.mem_append_right _ hk)
  rw [List.append_assoc, startOn_append len' l₁ (new ++ l₂) j, startOn_append len l₁ (i :: l₂) j]
  by_cases h1 : j ∈ l₁
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact startOn_congr len' (fun k hk _ => hag1 k hk)
  · rw [ite_eq_right h1, ite_eq_right h1, startOn_append len' new l₂ j, ite_eq_right hjn]
    have hj2 : j ∈ l₂ := by
      rcases List.mem_append.mp hj with h | h
      · exact absurd h h1
      · exact h
    have hji : j ≠ i := by
      intro e
      subst e
      have := List.nodup_middle.mp hnd
      rw [List.nodup_cons] at this
      exact this.1 (List.mem_append_right _ hj2)
    rw [startOn_cons_of_ne len (Ne.symm hji), hsum, startOn_congr len' (fun k hk _ => hag2 k hk)]
    have e1 : (l₁.map len').sum = (l₁.map len).sum := by
      rw [List.map_congr_left hag1]
    rw [e1]

/-- The start of the first name replacing `i`. -/
theorem startOn_replace_first {l₁ l₂ rest : List ℕ} {i a : ℕ} (ha : a ∉ l₁) (hi : i ∉ l₁)
    (hagree : ∀ k ∈ l₁, len' k = len k) :
    startOn len' (l₁ ++ (a :: rest) ++ l₂) a = startOn len (l₁ ++ i :: l₂) i := by
  rw [List.append_assoc, startOn_append len' l₁ ((a :: rest) ++ l₂) a, startOn_append len l₁ (i :: l₂) i,
    ite_eq_right ha, ite_eq_right hi, List.cons_append, startOn_cons_self, startOn_cons_self]
  rw [List.map_congr_left hagree]

/-- The start of the second name replacing `i`. -/
theorem startOn_replace_second {l₁ l₂ : List ℕ} {i a b : ℕ} (hb : b ∉ l₁) (hi : i ∉ l₁) (hab : a ≠ b)
    (hagree : ∀ k ∈ l₁, len' k = len k) :
    startOn len' (l₁ ++ [a, b] ++ l₂) b = startOn len (l₁ ++ i :: l₂) i + len' a := by
  rw [List.append_assoc, startOn_append len' l₁ ([a, b] ++ l₂) b, startOn_append len l₁ (i :: l₂) i,
    ite_eq_right hb, ite_eq_right hi, List.cons_append, startOn_cons_of_ne len' hab, List.cons_append,
    List.nil_append, startOn_cons_self, startOn_cons_self]
  rw [List.map_congr_left hagree]
  omega

end Starts

namespace System

variable {S : System Bool}

/-- In a well-formed band system every source band has an index below the number of bands. -/
theorem lt_of_mem_src (hS : S.WF) {j : ℕ} (hj : j ∈ S.src) : j < S.bands.length := lt_length_of_pos (hS.pos j hj)

/-- **Splitting a band keeps the system**: a well-formed system of the same size, with the same permutation and the
same marks on `[0, M)`, the two halves at the start of the band and `t` later. -/
theorem splitBand_spec (hS : S.WF) {i t : ℕ} (hi : i ∈ S.src) (ht0 : 0 < t) (ht : t < S.lenOf i) :
    (S.splitBand i t).WF ∧ (S.splitBand i t).size = S.size ∧
      (∀ x < S.size, (S.splitBand i t).perm x = S.perm x) ∧
      (∀ x < S.size, (S.splitBand i t).markAt x = S.markAt x) ∧
      S.bands.length ∈ (S.splitBand i t).src ∧ S.bands.length + 1 ∈ (S.splitBand i t).src ∧
      (S.splitBand i t).srcStart S.bands.length = S.srcStart i ∧
      (S.splitBand i t).srcStart (S.bands.length + 1) = S.srcStart i + t ∧
      (S.splitBand i t).lenOf S.bands.length = t ∧ (S.splitBand i t).lenOf (S.bands.length + 1) = S.lenOf i - t ∧
      (∀ j ∈ S.src, j ≠ i → j ∈ (S.splitBand i t).src ∧ (S.splitBand i t).lenOf j = S.lenOf j ∧
        (S.splitBand i t).srcStart j = S.srcStart j ∧ (S.splitBand i t).imgStart j = S.imgStart j ∧
        (S.splitBand i t).revOf j = S.revOf j ∧ (S.splitBand i t).fnOf j = S.fnOf j) ∧
      S.bands.length ≤ (S.splitBand i t).bands.length := by
  set N := S.bands.length with hN
  have hiN : i < N := lt_of_mem_src hS hi
  obtain ⟨l₁, l₂, hsrc, hi1, hi2⟩ := exists_split_of_mem hS.nodup hi
  obtain ⟨m₁, m₂, himg, hm1, hm2⟩ := exists_split_of_mem hS.img_nodup (hS.mem_img.mpr hi)
  have hsrc' : (S.splitBand i t).src = l₁ ++ [N, N + 1] ++ l₂ := by
    show replaceOn S.src i [N, N + 1] = _
    rw [hsrc, replaceOn_split hi1 hi2]
  have himg' : (S.splitBand i t).img = m₁ ++ (if S.revOf i then [N + 1, N] else [N, N + 1]) ++ m₂ := by
    show replaceOn S.img i _ = _
    rw [himg, replaceOn_split hm1 hm2]
  -- the old names are below `N`
  have hlt : ∀ j ∈ S.src, j < N := fun j hj => lt_of_mem_src hS hj
  have hl12 : ∀ j ∈ l₁ ++ l₂, j < N := by
    intro j hj
    apply hlt
    rw [hsrc]
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hm12 : ∀ j ∈ m₁ ++ m₂, j < N := by
    intro j hj
    apply hlt
    rw [← hS.mem_img, himg]
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hlen_old : ∀ j < N, (S.splitBand i t).lenOf j = S.lenOf j := fun j hj => lenOf_splitBand_old i t hj
  have hlenA := lenOf_splitBand_first (S := S) i t
  have hlenB := lenOf_splitBand_second (S := S) i t
  rw [← hN] at hlenA hlenB
  have hsum2 : ([N, N + 1].map (S.splitBand i t).lenOf).sum = S.lenOf i := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlenA, hlenB]
    omega
  have hsum2' : ((if S.revOf i then [N + 1, N] else [N, N + 1]).map (S.splitBand i t).lenOf).sum = S.lenOf i := by
    split_ifs
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlenA, hlenB]
      omega
    · exact hsum2
  -- well formed
  have hnd : (S.splitBand i t).src.Nodup := by
    rw [hsrc']
    have hnd0 := hS.nodup
    rw [hsrc] at hnd0
    have h0 := List.nodup_middle.mp hnd0
    rw [List.nodup_cons] at h0
    have hnN : N ∉ l₁ ++ l₂ := fun h => Nat.lt_irrefl _ (hl12 N h)
    have hnN1 : N + 1 ∉ l₁ ++ l₂ := fun h => by have := hl12 (N + 1) h; omega
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨(List.nodup_append.mp h0.2).1, by simp, ?_⟩, (List.nodup_append.mp h0.2).2.1, ?_⟩
    · intro a ha b hb e
      subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hnN (List.mem_append_left _ ha)
      · exact hnN1 (List.mem_append_left _ ha)
    · intro a ha b hb e
      subst e
      rcases List.mem_append.mp ha with h | h
      · exact (List.nodup_append.mp h0.2).2.2 a h a hb rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hnN (List.mem_append_right _ hb)
        · exact hnN1 (List.mem_append_right _ hb)
  have hperm : (S.splitBand i t).img.Perm (S.splitBand i t).src := by
    rw [himg', hsrc']
    have hp0 := hS.perm
    rw [himg, hsrc] at hp0
    have hp1 : (m₁ ++ m₂).Perm (l₁ ++ l₂) := by
      have := (List.perm_middle.symm.trans hp0).trans List.perm_middle
      exact List.Perm.cons_inv this
    have hpair : (if S.revOf i then [N + 1, N] else [N, N + 1]).Perm [N, N + 1] := by
      split_ifs
      · exact List.Perm.swap _ _ _
      · exact List.Perm.refl _
    have q1 : (m₁ ++ (if S.revOf i then [N + 1, N] else [N, N + 1]) ++ m₂).Perm
        ((if S.revOf i then [N + 1, N] else [N, N + 1]) ++ (m₁ ++ m₂)) := by
      rw [List.append_assoc]
      exact List.perm_append_comm.trans (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
    have q3 : ([N, N + 1] ++ (l₁ ++ l₂)).Perm (l₁ ++ [N, N + 1] ++ l₂) := by
      rw [List.append_assoc]
      exact List.perm_append_comm.trans (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
    exact q1.trans ((List.Perm.append hpair hp1).trans q3)
  have hpos : ∀ j ∈ (S.splitBand i t).src, 0 < (S.splitBand i t).lenOf j := by
    intro j hj
    rw [hsrc'] at hj
    rcases List.mem_append.mp hj with h | h
    · rcases List.mem_append.mp h with h | h
      · rw [hlen_old j (hl12 j (List.mem_append_left _ h))]
        exact hS.pos j (by rw [hsrc]; exact List.mem_append_left _ h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · rw [hlenA]; exact ht0
        · rw [hlenB]; omega
    · rw [hlen_old j (hl12 j (List.mem_append_right _ h))]
      exact hS.pos j (by rw [hsrc]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hWF : (S.splitBand i t).WF := ⟨hnd, hperm, hpos⟩
  -- the size
  have hsize : (S.splitBand i t).size = S.size := by
    unfold size
    rw [hsrc', hsrc]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [List.map_congr_left (fun k hk => hlen_old k (hl12 k (List.mem_append_left _ hk))),
      List.map_congr_left (fun k hk => hlen_old k (hl12 k (List.mem_append_right _ hk)))]
    simp only [List.map_nil, List.sum_nil, hlenA, hlenB]
    omega
  -- the starts
  have hNl1 : N ∉ l₁ := fun h => Nat.lt_irrefl _ (hl12 N (List.mem_append_left _ h))
  have hN1l1 : N + 1 ∉ l₁ := fun h => by have := hl12 (N + 1) (List.mem_append_left _ h); omega
  have hNm1 : N ∉ m₁ := fun h => Nat.lt_irrefl _ (hm12 N (List.mem_append_left _ h))
  have hN1m1 : N + 1 ∉ m₁ := fun h => by have := hm12 (N + 1) (List.mem_append_left _ h); omega
  have hagl : ∀ k ∈ l₁ ++ l₂, (S.splitBand i t).lenOf k = S.lenOf k := fun k hk => hlen_old k (hl12 k hk)
  have hagm : ∀ k ∈ m₁ ++ m₂, (S.splitBand i t).lenOf k = S.lenOf k := fun k hk => hlen_old k (hm12 k hk)
  have hsA : (S.splitBand i t).srcStart N = S.srcStart i := by
    unfold srcStart
    rw [hsrc', hsrc]
    exact startOn_replace_first hNl1 hi1 (fun k hk => hagl k (List.mem_append_left _ hk))
  have hsB : (S.splitBand i t).srcStart (N + 1) = S.srcStart i + t := by
    unfold srcStart
    rw [hsrc', hsrc, startOn_replace_second hN1l1 hi1 (by omega) (fun k hk => hagl k (List.mem_append_left _ hk)),
      hlenA]
  have hmemA : N ∈ (S.splitBand i t).src := by rw [hsrc']; simp
  have hmemB : N + 1 ∈ (S.splitBand i t).src := by rw [hsrc']; simp
  have hsrc_old : ∀ j ∈ l₁ ++ l₂, (S.splitBand i t).srcStart j = S.srcStart j := by
    intro j hj
    have hjN : j ∉ [N, N + 1] := by
      have := hl12 j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    unfold srcStart
    rw [hsrc', hsrc]
    exact startOn_replace_old (by rw [← hsrc]; exact hS.nodup) hjN hj hagl hsum2
  have himg_old : ∀ j ∈ m₁ ++ m₂, (S.splitBand i t).imgStart j = S.imgStart j := by
    intro j hj
    have hjN : j ∉ (if S.revOf i then [N + 1, N] else [N, N + 1]) := by
      have := hm12 j hj
      split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
    unfold imgStart
    rw [himg', himg]
    exact startOn_replace_old (by rw [← himg]; exact hS.img_nodup) hjN hj hagm hsum2'
  have hmem_l : ∀ j ∈ S.src, j ≠ i → j ∈ l₁ ++ l₂ := by
    intro j hj hji
    rw [hsrc] at hj
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h hji
      · exact List.mem_append_right _ h
  have hmem_m : ∀ j ∈ S.src, j ≠ i → j ∈ m₁ ++ m₂ := by
    intro j hj hji
    rw [← hS.mem_img, himg] at hj
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h hji
      · exact List.mem_append_right _ h
  have hsrc'_mem : ∀ j ∈ l₁ ++ l₂, j ∈ (S.splitBand i t).src := by
    intro j hj
    rw [hsrc']
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  -- the images of the halves
  have hrA := revOf_splitBand_first (S := S) i t
  have hrB := revOf_splitBand_second (S := S) i t
  have hfA := fnOf_splitBand_first (S := S) i t
  have hfB := fnOf_splitBand_second (S := S) i t
  rw [← hN] at hrA hrB hfA hfB
  have hiA : (S.splitBand i t).imgStart N = if S.revOf i then S.imgStart i + (S.lenOf i - t) else S.imgStart i := by
    unfold imgStart
    rw [himg', himg]
    split_ifs
    · rw [startOn_replace_second hNm1 hm1 (by omega) (fun k hk => hagm k (List.mem_append_left _ hk)), hlenB]
    · exact startOn_replace_first hNm1 hm1 (fun k hk => hagm k (List.mem_append_left _ hk))
  have hiB : (S.splitBand i t).imgStart (N + 1) = if S.revOf i then S.imgStart i else S.imgStart i + t := by
    unfold imgStart
    rw [himg', himg]
    split_ifs
    · exact startOn_replace_first hN1m1 hm1 (fun k hk => hagm k (List.mem_append_left _ hk))
    · rw [startOn_replace_second hN1m1 hm1 (by omega) (fun k hk => hagm k (List.mem_append_left _ hk)), hlenA]
  -- the permutation and the marks
  have hpm : ∀ x < S.size, (S.splitBand i t).perm x = S.perm x ∧ (S.splitBand i t).markAt x = S.markAt x := by
    intro x hx
    obtain ⟨j, hj, s, hs, rfl⟩ := exists_src hS hx
    rw [perm_srcStart_add hS hj hs]
    have hmk : S.markAt (S.srcStart j + s) = S.markOf j := by
      unfold markAt
      rw [bandAt_srcStart_add hS hj hs]
      rfl
    rw [hmk]
    by_cases hji : j = i
    · subst hji
      by_cases hst : s < t
      · have hs' : s < (S.splitBand j t).lenOf N := by rw [hlenA]; exact hst
        rw [← hsA, perm_srcStart_add hWF hmemA hs']
        refine ⟨?_, ?_⟩
        · rw [hiA]
          unfold offsetImg
          rw [hrA, hlenA]
          split_ifs <;> omega
        · unfold markAt
          rw [bandAt_srcStart_add hWF hmemA hs']
          simp only [hfA]
          rfl
      · have hs' : s - t < (S.splitBand j t).lenOf (N + 1) := by rw [hlenB]; omega
        have e : S.srcStart j + s = (S.splitBand j t).srcStart (N + 1) + (s - t) := by rw [hsB]; omega
        rw [e, perm_srcStart_add hWF hmemB hs']
        refine ⟨?_, ?_⟩
        · rw [hiB]
          unfold offsetImg
          rw [hrB, hlenB]
          split_ifs <;> omega
        · unfold markAt
          rw [bandAt_srcStart_add hWF hmemB hs']
          simp only [hfB]
          rfl
    · have hjl := hmem_l j hj hji
      have hjm := hmem_m j hj hji
      have hjN := hl12 j hjl
      have hs' : s < (S.splitBand i t).lenOf j := by rw [hlen_old j hjN]; exact hs
      rw [← hsrc_old j hjl, perm_srcStart_add hWF (hsrc'_mem j hjl) hs', himg_old j hjm]
      refine ⟨?_, ?_⟩
      · unfold offsetImg
        rw [hlen_old j hjN, revOf_splitBand_old i t hjN]
      · unfold markAt
        rw [bandAt_srcStart_add hWF (hsrc'_mem j hjl) hs']
        show ((S.splitBand i t).fnOf j).getD false = _
        rw [fnOf_splitBand_old i t hjN]
        rfl
  refine ⟨hWF, hsize, fun x hx => (hpm x hx).1, fun x hx => (hpm x hx).2, hmemA, hmemB, hsA, hsB, hlenA, hlenB,
    fun j hj hji => ?_, ?_⟩
  · have hjl := hmem_l j hj hji
    have hjN := hl12 j hjl
    exact ⟨hsrc'_mem j hjl, hlen_old j hjN, hsrc_old j hjl, himg_old j (hmem_m j hj hji), revOf_splitBand_old i t hjN,
      fnOf_splitBand_old i t hjN⟩
  · show S.bands.length ≤ (S.bands ++ _).length
    simp

/-- **A band kept by an edit of the system**: on the source line of the new system, with its length, its starts, its
sign and its mark. -/
def Kept (S S' : System Bool) (j : ℕ) : Prop :=
  j ∈ S'.src ∧ S'.lenOf j = S.lenOf j ∧ S'.srcStart j = S.srcStart j ∧ S'.imgStart j = S.imgStart j ∧
    S'.revOf j = S.revOf j ∧ S'.fnOf j = S.fnOf j

/-- Keeping a band is transitive along two surgeries. -/
theorem Kept.trans {S S' S'' : System Bool} {j : ℕ} (h : Kept S S' j) (h' : Kept S' S'' j) : Kept S S'' j :=
  ⟨h'.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.1.trans h.2.2.2.2.1,
    h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- Every source band is kept by the identity surgery. -/
theorem Kept.refl {S : System Bool} {j : ℕ} (h : j ∈ S.src) : Kept S S j := ⟨h, rfl, rfl, rfl, rfl, rfl⟩

variable (S) in
/-- The bands of the source line covering a coordinate, each with the offset of the coordinate in it. -/
def coverList (x : ℕ) : List (ℕ × ℕ) :=
  S.src.flatMap fun j => if S.srcStart j ≤ x ∧ x < S.srcStart j + S.lenOf j then [(j, x - S.srcStart j)] else []

variable (S) in
/-- The band and the offset of a coordinate: the first band of the source line covering it (band `0` at offset `0` off
the line). -/
def locate (x : ℕ) : ℕ × ℕ := (S.coverList x).getD 0 (0, 0)

variable (S) in
/-- **A coordinate isolated**: its band split before it and after it, so that the coordinate is a band of its own; the
system and the name of that band. -/
def isolate (x : ℕ) : System Bool × ℕ :=
  let i := (S.locate x).1
  let t := (S.locate x).2
  let S1 := if 0 < t then S.splitBand i t else S
  let j := if 0 < t then S.bands.length + 1 else i
  (if 1 < S1.lenOf j then S1.splitBand j 1 else S1, if 1 < S1.lenOf j then S1.bands.length else j)

/-- In a well-formed band system, `locate` inverts the start-plus-offset coordinate of a source
band. -/
theorem locate_eq (hS : S.WF) {i t : ℕ} (hi : i ∈ S.src) (ht : t < S.lenOf i) :
    S.locate (S.srcStart i + t) = (i, t) := by
  have hmem : ∀ e ∈ S.coverList (S.srcStart i + t), e = (i, t) := by
    intro e he
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp he
    by_cases hc : S.srcStart j ≤ S.srcStart i + t ∧ S.srcStart i + t < S.srcStart j + S.lenOf j
    · rw [ite_eq_left hc, List.mem_singleton] at he
      subst he
      obtain ⟨e1, e2⟩ := eq_of_srcStart_add_eq hS hj hi (t := S.srcStart i + t - S.srcStart j) (by omega) ht (by omega)
      exact Prod.ext e1 e2
    · rw [ite_eq_right hc] at he
      exact absurd he List.not_mem_nil
  have hin : (i, t) ∈ S.coverList (S.srcStart i + t) := by
    refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    exact List.mem_singleton_self _
  unfold locate
  cases hL : S.coverList (S.srcStart i + t) with
  | nil => rw [hL] at hin; exact absurd hin List.not_mem_nil
  | cons e l =>
      rw [List.getD_cons_zero]
      exact hmem e (by rw [hL]; exact List.mem_cons_self)

/-- The split of the band at a coordinate covering it at a later offset: the coordinate starts the second half, which
ends where the band ended. -/
theorem isolate_step2 (hS : S.WF) {j : ℕ} (hj : j ∈ S.src) :
    let S' := if 1 < S.lenOf j then S.splitBand j 1 else S
    let j' := if 1 < S.lenOf j then S.bands.length else j
    S'.WF ∧ S'.size = S.size ∧ (∀ y < S.size, S'.perm y = S.perm y) ∧ (∀ y < S.size, S'.markAt y = S.markAt y) ∧
      j' ∈ S'.src ∧ S'.srcStart j' = S.srcStart j ∧ (S.lenOf j = 1 ∨ 1 < S.lenOf j → S'.lenOf j' = 1) ∧
      (∀ k ∈ S.src, k ≠ j → Kept S S' k) := by
  intro S' j'
  by_cases h1 : 1 < S.lenOf j
  · obtain ⟨w1, w2, w3, w4, w5, -, w7, -, w9, -, w11, -⟩ := splitBand_spec hS hj (by omega) h1
    have hS' : S' = S.splitBand j 1 := ite_eq_left h1
    have hj' : j' = S.bands.length := ite_eq_left h1
    rw [hS', hj']
    exact ⟨w1, w2, w3, w4, w5, w7, fun _ => w9, fun k hk hkj => w11 k hk hkj⟩
  · have hS' : S' = S := ite_eq_right h1
    have hj' : j' = j := ite_eq_right h1
    rw [hS', hj']
    refine ⟨hS, rfl, fun _ _ => rfl, fun _ _ => rfl, hj, rfl, fun h => ?_, fun k hk _ => Kept.refl hk⟩
    rcases h with h | h
    · exact h
    · exact absurd h h1

/-- **The isolation of a coordinate keeps the system**: the same permutation and marks on `[0, M)`, a band of length one
starting at the coordinate, and every band not covering the coordinate kept. -/
theorem isolate_spec (hS : S.WF) {x : ℕ} (hx : x < S.size) :
    (S.isolate x).1.WF ∧ (S.isolate x).1.size = S.size ∧ (∀ y < S.size, (S.isolate x).1.perm y = S.perm y) ∧
      (∀ y < S.size, (S.isolate x).1.markAt y = S.markAt y) ∧ (S.isolate x).2 ∈ (S.isolate x).1.src ∧
      (S.isolate x).1.lenOf (S.isolate x).2 = 1 ∧ (S.isolate x).1.srcStart (S.isolate x).2 = x ∧
      (∀ k ∈ S.src, k ≠ (S.locate x).1 → Kept S (S.isolate x).1 k) := by
  obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hx
  have hloc := locate_eq hS hi ht
  unfold isolate
  simp only [hloc]
  by_cases ht0 : 0 < t
  · simp only [ht0, ↓reduceIte]
    obtain ⟨v1, v2, v3, v4, -, v6, -, v8, -, v10, v11, v12⟩ := splitBand_spec hS hi ht0 ht
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := isolate_step2 v1 v6
    refine ⟨w1, w2.trans v2, fun y hy => (w3 y (by rw [v2]; exact hy)).trans (v3 y hy),
      fun y hy => (w4 y (by rw [v2]; exact hy)).trans (v4 y hy), w5, w7 ?_, by rw [w6, v8], fun k hk hki => ?_⟩
    · rw [v10]
      by_cases h : S.lenOf i - t = 1
      · exact Or.inl h
      · exact Or.inr (by omega)
    · have hk1 : Kept S (S.splitBand i t) k := v11 k hk hki
      have hkN : k ≠ S.bands.length + 1 := by
        have := lt_of_mem_src hS hk
        omega
      exact hk1.trans (w8 k hk1.1 hkN)
  · simp only [ht0, ↓reduceIte]
    have ht00 : t = 0 := by omega
    subst ht00
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := isolate_step2 hS hi
    refine ⟨w1, w2, w3, w4, w5, w7 ?_, by rw [w6, Nat.add_zero], fun k hk hki => w8 k hk hki⟩
    by_cases h : S.lenOf i = 1
    · exact Or.inl h
    · exact Or.inr (by have := hS.pos i hi; omega)

/-! ## Marks and images -/

variable (S) in
/-- **The marks set to a value at the bands of a predicate.** -/
def setMarks (P : ℕ → Bool) (b : Bool) : System Bool :=
  (S.bands.mapIdx fun k bd => (bd.1, bd.2.1, if P k then b else bd.2.2), S.src, S.img)

/-- Setting marks does not change the band lengths. -/
theorem lenOf_setMarks (P : ℕ → Bool) (b : Bool) : (S.setMarks P b).lenOf = S.lenOf := by
  funext k
  unfold lenOf setMarks
  simp only [bands, List.getElem?_mapIdx]
  cases S.1[k]? <;> rfl

/-- Setting marks does not change the reversal flags. -/
theorem revOf_setMarks (P : ℕ → Bool) (b : Bool) : (S.setMarks P b).revOf = S.revOf := by
  funext k
  unfold revOf setMarks
  simp only [bands, List.getElem?_mapIdx]
  cases S.1[k]? <;> rfl

/-- Setting marks replaces the image of each band satisfying `P` by `b`. -/
theorem fnOf_setMarks (P : ℕ → Bool) (b : Bool) (k : ℕ) :
    (S.setMarks P b).fnOf k = (S.fnOf k).map fun f => if P k then b else f := by
  unfold fnOf setMarks
  simp only [bands, List.getElem?_mapIdx]
  cases S.1[k]? <;> rfl

/-- **Setting marks keeps the permutation and the well-formedness.** -/
theorem setMarks_spec (hS : S.WF) (P : ℕ → Bool) (b : Bool) :
    (S.setMarks P b).WF ∧ (S.setMarks P b).size = S.size ∧ (S.setMarks P b).perm = S.perm ∧
      (∀ x, (S.setMarks P b).markAt x =
        match S.bandAt x with
        | some j => if P j then (S.fnOf j).map (fun _ => b) |>.getD false else S.markAt x
        | none => false) := by
  have hl := lenOf_setMarks (S := S) P b
  have hr := revOf_setMarks (S := S) P b
  have hsrc : (S.setMarks P b).src = S.src := rfl
  have himg : (S.setMarks P b).img = S.img := rfl
  refine ⟨⟨by rw [hsrc]; exact hS.nodup, by rw [hsrc, himg]; exact hS.perm, fun j hj => by rw [hl]; exact hS.pos j hj⟩,
    by unfold size; rw [hl, hsrc], ?_, fun x => ?_⟩
  · funext x
    unfold perm imgStart offsetImg
    rw [hl, hr, hsrc, himg]
  · have hband : (S.setMarks P b).bandAt x = S.bandAt x := by
      unfold bandAt
      rw [hl, hsrc]
    unfold markAt
    rw [hband]
    cases h : S.bandAt x with
    | none => rfl
    | some j =>
        simp only [fnOf_setMarks]
        by_cases hp : P j
        · simp only [hp, ↓reduceIte]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_id']

variable (S) in
/-- **Two names exchanged on the image line.** -/
def swapImg (a b : ℕ) : System Bool :=
  (S.bands, S.src, S.img.map fun k => if k = a then b else if k = b then a else k)

/-- The exchange of two names. -/
def swapNat (a b k : ℕ) : ℕ := if k = a then b else if k = b then a else k

/-- Swapping `a` and `b` twice is the identity. -/
theorem swapNat_swapNat (a b k : ℕ) : swapNat a b (swapNat a b k) = k := by
  unfold swapNat
  by_cases h1 : k = a <;> by_cases h2 : k = b <;> simp_all

/-- Swapping `a` and `b` is injective. -/
theorem swapNat_eq_iff (a b k k' : ℕ) : swapNat a b k = swapNat a b k' ↔ k = k' := by
  constructor
  · intro h
    rw [← swapNat_swapNat a b k, h, swapNat_swapNat]
  · rintro rfl
    rfl

/-- **The starts of a line with two names of one length exchanged.** -/
theorem startOn_map_swap (len : ℕ → ℕ) {a b : ℕ} (hab : len a = len b) :
    ∀ (l : List ℕ) (k : ℕ), startOn len (l.map (swapNat a b)) (swapNat a b k) = startOn len l k
  | [], _ => rfl
  | j :: l, k => by
      have hlen : len (swapNat a b j) = len j := by
        unfold swapNat
        split_ifs with h1 h2
        · rw [h1, hab]
        · rw [h2, hab]
        · rfl
      rw [List.map_cons]
      unfold startOn
      by_cases hjk : j = k
      · subst hjk
        simp
      · have h' : swapNat a b j ≠ swapNat a b k := fun h => hjk ((swapNat_eq_iff a b j k).mp h)
        rw [ite_eq_right h', ite_eq_right hjk, hlen, startOn_map_swap len hab l k]

/-- **Exchanging the images of two bands of length one** keeps a well-formed system, exchanges the images of their
coordinates and keeps the permutation elsewhere. -/
theorem swapImg_spec (hS : S.WF) {a b : ℕ} (ha : a ∈ S.src) (hb : b ∈ S.src) (hla : S.lenOf a = 1)
    (hlb : S.lenOf b = 1) :
    (S.swapImg a b).WF ∧ (S.swapImg a b).size = S.size ∧
      (S.swapImg a b).perm (S.srcStart a) = S.perm (S.srcStart b) ∧
      (S.swapImg a b).perm (S.srcStart b) = S.perm (S.srcStart a) ∧
      (∀ x < S.size, x ≠ S.srcStart a → x ≠ S.srcStart b → (S.swapImg a b).perm x = S.perm x) ∧
      (∀ x, (S.swapImg a b).markAt x = S.markAt x) := by
  have hl : (S.swapImg a b).lenOf = S.lenOf := rfl
  have hr : (S.swapImg a b).revOf = S.revOf := rfl
  have hsrc : (S.swapImg a b).src = S.src := rfl
  have himg : (S.swapImg a b).img = S.img.map (swapNat a b) := rfl
  have hlab : S.lenOf a = S.lenOf b := by rw [hla, hlb]
  have hist : ∀ k, (S.swapImg a b).imgStart k = S.imgStart (swapNat a b k) := by
    intro k
    unfold imgStart
    rw [hl, himg, ← startOn_map_swap S.lenOf hlab S.img (swapNat a b k), swapNat_swapNat]
  -- well formed
  have hσmem : ∀ k ∈ S.src, swapNat a b k ∈ S.src := by
    intro k hk
    unfold swapNat
    split_ifs
    · exact hb
    · exact ha
    · exact hk
  have hperm' : (S.img.map (swapNat a b)).Perm S.src := by
    have h1 : (S.img.map (swapNat a b)).Perm (S.src.map (swapNat a b)) := hS.perm.map _
    refine h1.trans ?_
    have hinj : Function.Injective (swapNat a b) := fun k k' h => (swapNat_eq_iff a b k k').mp h
    have hnd1 : (S.src.map (swapNat a b)).Nodup := hS.nodup.map hinj
    refine (List.perm_ext_iff_of_nodup hnd1 hS.nodup).mpr fun k => ?_
    constructor
    · intro hk
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
      exact hσmem k' hk'
    · intro hk
      exact List.mem_map.mpr ⟨swapNat a b k, hσmem k hk, swapNat_swapNat a b k⟩
  have hWF : (S.swapImg a b).WF := ⟨by rw [hsrc]; exact hS.nodup, by rw [hsrc, himg]; exact hperm',
    fun j hj => by rw [hl]; exact hS.pos j hj⟩
  have hsize : (S.swapImg a b).size = S.size := rfl
  -- the permutation
  have hp : ∀ k ∈ S.src, ∀ t < S.lenOf k, (S.swapImg a b).perm (S.srcStart k + t) =
      S.imgStart (swapNat a b k) + S.offsetImg k t := by
    intro k hk t ht
    have e : S.srcStart k = (S.swapImg a b).srcStart k := rfl
    rw [e, perm_srcStart_add hWF hk ht, hist]
    rfl
  have h0a : S.offsetImg a 0 = 0 := by unfold offsetImg; rw [hla]; split_ifs <;> rfl
  have h0b : S.offsetImg b 0 = 0 := by unfold offsetImg; rw [hlb]; split_ifs <;> rfl
  have hsa : swapNat a b a = b := by unfold swapNat; simp
  have hsb : swapNat a b b = a := by
    unfold swapNat
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  refine ⟨hWF, hsize, ?_, ?_, ?_, fun x => rfl⟩
  · have := hp a ha 0 (by rw [hla]; omega)
    rw [Nat.add_zero] at this
    rw [this, hsa, h0a, ← Nat.add_zero (S.srcStart b), perm_srcStart_add hS hb (by rw [hlb]; omega), h0b]
  · have := hp b hb 0 (by rw [hlb]; omega)
    rw [Nat.add_zero] at this
    rw [this, hsb, h0b, ← Nat.add_zero (S.srcStart a), perm_srcStart_add hS ha (by rw [hla]; omega), h0a]
  · intro x hx hxa hxb
    obtain ⟨k, hk, t, ht, rfl⟩ := exists_src hS hx
    have hka : k ≠ a := by
      rintro rfl
      have : t = 0 := by rw [hla] at ht; omega
      subst this
      exact hxa (Nat.add_zero _)
    have hkb : k ≠ b := by
      rintro rfl
      have : t = 0 := by rw [hlb] at ht; omega
      subst this
      exact hxb (Nat.add_zero _)
    have hsk : swapNat a b k = k := by unfold swapNat; simp [hka, hkb]
    rw [hp k hk t ht, hsk, perm_srcStart_add hS hk ht]

end System

end SymPlGH.Algorithm.Bands
