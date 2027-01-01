module

public import SymPlGH.Paper.Section14RecordMoveShadedOtherFaces
public import SymPlGH.Paper.Section14RecordMoveShadedFacesDead

/-!
# The removed crossings of a grafted tree lie next to the graft corner (proof of Lemma 14.23)

A tree is *live* when every crossing stands over a subtree with a leaf (`RTree.Live`); trees in normal form are live
(`RTree.normal_live`), and re-rooting keeps a tree live (`RTree.rerootIn_live`). In a live tree with a tree `g` in
place of the corner leaf `kP`, a crossing over a subtree without leaves is a crossing of `g`, or a crossing of the
tree whose subtree had the corner `kP` as its only corners (`RTree.dead_loc`): its two sides lie in the runs of the
contour next to `kP`. So a run of the contour between two corners other than `kP` holds no side of a crossing that
the normal form removes (`run_avoids_dead`), and the normal form deletes nothing from it (`DelR.eq_of_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Live trees -/

mutual
/-- **A live tree**: every crossing stands over a subtree with a leaf. -/
def RTree.Live : RTree → Prop
  | .equality cs => RForest.Live cs
  | .crossing _ _ _ c => 0 < c.leaves ∧ RTree.Live c
  | .readout _ _ _ _ => True
  | .corner _ => True

/-- Every tree of a forest is live. -/
def RForest.Live : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.Live t ∧ RForest.Live rest
end

mutual
/-- **A tree in normal form has a leaf and is live.** -/
theorem RTree.normal_live : ∀ t : RTree, t.Normal → 0 < t.leaves ∧ t.Live
  | .equality cs, h => by
    simp only [RTree.Normal] at h
    obtain ⟨h₁, -, h₃⟩ := h
    obtain ⟨a, b⟩ := RForest.normal_live cs h₃
    exact ⟨by simp only [RTree.leaves]; exact a (by omega), b⟩
  | .crossing _ _ _ c, h => by
    simp only [RTree.Normal] at h
    obtain ⟨a, b⟩ := RTree.normal_live c h.2
    exact ⟨by simpa [RTree.leaves] using a, a, b⟩
  | .readout _ _ _ _, _ => ⟨by simp [RTree.leaves], trivial⟩
  | .corner _, _ => ⟨by simp [RTree.leaves], trivial⟩

theorem RForest.normal_live : ∀ cs : RForest, cs.Normal → (0 < cs.length → 0 < cs.leaves) ∧ cs.Live
  | .nil, _ => ⟨by simp [RForest.length], trivial⟩
  | .cons t rest, h => by
    simp only [RForest.Normal] at h
    obtain ⟨a, b⟩ := RTree.normal_live t h.1
    obtain ⟨-, d⟩ := RForest.normal_live rest h.2
    exact ⟨fun _ => by simp only [RForest.leaves]; omega, b, d⟩
end

theorem RTree.VertexNormal.live {t : RTree} (h : t.VertexNormal) : t.Live := by
  rcases h with h | rfl
  · exact (RTree.normal_live t h).2
  · trivial

theorem RForest.live_ofTrees : ∀ l : List RTree, (∀ t ∈ l, t.Live) → (RForest.ofTrees l).Live
  | [], _ => trivial
  | t :: l, h => ⟨h t List.mem_cons_self, RForest.live_ofTrees l fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RForest.leaves_ofTrees_sl : ∀ l : List RTree, (RForest.ofTrees l).leaves = (l.map RTree.leaves).sum
  | [] => rfl
  | t :: l => by simp [RForest.ofTrees, RForest.leaves, RForest.leaves_ofTrees_sl l]

theorem RForest.live_trees : ∀ cs : RForest, cs.Live → ∀ t ∈ cs.trees, t.Live
  | .nil, _, t, ht => by simp [RForest.trees] at ht
  | .cons u rest, h, t, ht => by
    simp only [RForest.trees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact RForest.live_trees rest h.2 t ht

mutual
/-- **Re-rooting keeps a tree live**, the part above attached as a live tree with a leaf. -/
theorem RTree.rerootIn_live (b k : ℕ) : ∀ (t H : RTree), t.Live → H.Live → 0 < H.leaves →
    (t.rerootIn b k H).Live
  | .equality cs, H, ht, hH, hp => RForest.rerootIn_live b k cs H [] ht hH hp (by simp)
  | .crossing _ _ _ c, H, ht, hH, hp => by
    simp only [RTree.rerootIn]
    exact RTree.rerootIn_live b k c _ ht.2 ⟨hp, hH⟩ (by simpa [RTree.leaves] using hp)
  | .readout _ _ _ _, _, _, hH, _ => by simpa [RTree.rerootIn] using hH
  | .corner _, _, _, hH, _ => by simpa [RTree.rerootIn] using hH

theorem RForest.rerootIn_live (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), cs.Live → H.Live →
    0 < H.leaves → (∀ t ∈ pre, t.Live) → (RForest.rerootIn b k cs H pre).Live
  | .nil, _, _, _, hH, _, _ => by simpa [RForest.rerootIn] using hH
  | .cons t rest, H, pre, h, hH, hp, hpre => by
    simp only [RForest.rerootIn]
    split
    · refine RTree.rerootIn_live b k t _ h.1 ?_ ?_
      · refine RForest.live_ofTrees _ fun u hu => ?_
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
        rcases hu with hu | rfl | hu
        · exact RForest.live_trees rest h.2 u hu
        · exact hH
        · exact hpre u hu
      · simp only [RTree.leaves, RForest.leaves_ofTrees_sl, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons]
        omega
    · exact RForest.rerootIn_live b k rest H (t :: pre) h.2 hH hp fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h.1
        · exact hpre u hu
end

/-! ## The leaves after a graft -/

mutual
/-- **A tree whose graft leaves no leaf**: all its corners are the graft corner, and it has the graft corner when it
had a leaf. -/
theorem RTree.leafless_subst (kP : ℕ) (g : RTree) : ∀ c : RTree, (RTree.sbSubstCorner kP g c).leaves = 0 →
    (∀ k', Sum.inr k' ∈ c.citems → k' = kP) ∧ (0 < c.leaves → Sum.inr kP ∈ c.citems)
  | .equality cs, h => by
    simp only [RTree.sbSubstCorner, RTree.leaves] at h
    simpa only [RTree.citems, RTree.leaves] using RForest.leafless_subst kP g cs h
  | .crossing _ _ _ c, h => by
    simp only [RTree.sbSubstCorner, RTree.leaves] at h
    obtain ⟨a, b⟩ := RTree.leafless_subst kP g c h
    refine ⟨fun k' hk => a k' ?_, fun hp => ?_⟩
    · simpa [RTree.citems] using hk
    · simp only [RTree.citems, List.mem_cons, List.mem_append, reduceCtorEq, false_or]
      exact Or.inl (b (by simpa [RTree.leaves] using hp))
  | .readout _ _ _ _, h => by simp [RTree.sbSubstCorner, RTree.leaves] at h
  | .corner c₀, h => by
    simp only [RTree.sbSubstCorner] at h
    split at h
    · rename_i hc
      subst hc
      exact ⟨fun k' hk => by simpa [RTree.citems] using hk, fun _ => by simp [RTree.citems]⟩
    · simp [RTree.leaves] at h

theorem RForest.leafless_subst (kP : ℕ) (g : RTree) : ∀ cs : RForest, (cs.sbSubstCorner kP g).leaves = 0 →
    (∀ k', Sum.inr k' ∈ cs.citems → k' = kP) ∧ (0 < cs.leaves → Sum.inr kP ∈ cs.citems)
  | .nil, _ => ⟨by simp [RForest.citems], by simp [RForest.leaves]⟩
  | .cons t rest, h => by
    simp only [RForest.sbSubstCorner, RForest.leaves] at h
    obtain ⟨a, b⟩ := RTree.leafless_subst kP g t (by omega)
    obtain ⟨a', b'⟩ := RForest.leafless_subst kP g rest (by omega)
    refine ⟨fun k' hk => ?_, fun hp => ?_⟩
    · simp only [RForest.citems, List.mem_append] at hk
      rcases hk with hk | hk
      · exact a k' hk
      · exact a' k' hk
    · simp only [RForest.leaves] at hp
      simp only [RForest.citems, List.mem_append]
      by_cases ht : 0 < t.leaves
      · exact Or.inl (b ht)
      · exact Or.inr (b' (by omega))
end

mutual
theorem RTree.deadCross_keys : ∀ t : RTree, ∀ x ∈ t.deadCross, x.1 ∈ t.keys
  | .equality cs, x, h => RForest.deadCross_keys cs x h
  | .crossing key _ _ c, x, h => by
    simp only [RTree.deadCross, List.mem_append] at h
    rcases h with h | h
    · simp [RTree.keys, RTree.deadCross_keys c x h]
    · split at h
      · simp only [List.mem_singleton] at h; subst h; simp [RTree.keys]
      · simp at h
  | .readout _ _ _ _, _, h => by simp [RTree.deadCross] at h
  | .corner _, _, h => by simp [RTree.deadCross] at h

theorem RForest.deadCross_keys : ∀ cs : RForest, ∀ x ∈ cs.deadCross, x.1 ∈ cs.keys
  | .nil, _, h => by simp [RForest.deadCross] at h
  | .cons t rest, x, h => by
    simp only [RForest.deadCross, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact Or.inl (RTree.deadCross_keys t x h)
    · exact Or.inr (RForest.deadCross_keys rest x h)
end

/-! ## Where the removed crossings stand -/

/-- **A crossing standing over the graft corner only**, in a contour: its near side, a part whose corners are all
the graft corner `kP` and which has `kP`, and its far side; no other item of the contour has its key. -/
def DeadAt (kP κ : ℕ) (L : List (RItem ⊕ ℕ)) : Prop :=
  ∃ (X C Y : List (RItem ⊕ ℕ)) (n f : RItem), L = X ++ .inl n :: (C ++ .inl f :: Y) ∧ n.key = κ ∧ f.key = κ ∧
    n.side = some false ∧ f.side = some true ∧ Sum.inr kP ∈ C ∧ (∀ c, Sum.inr c ∈ C → c = kP) ∧
    ∀ it, Sum.inl it ∈ X ++ C ++ Y → it.key ≠ κ

theorem DeadAt.lift {kP κ : ℕ} {L : List (RItem ⊕ ℕ)} (h : DeadAt kP κ L) (P Q : List (RItem ⊕ ℕ))
    (hPQ : ∀ it, Sum.inl it ∈ P ++ Q → it.key ≠ κ) : DeadAt kP κ (P ++ L ++ Q) := by
  obtain ⟨X, C, Y, n, f, rfl, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨P ++ X, C, Y ++ Q, n, f, by simp, h₁, h₂, h₃, h₄, h₅, h₆, fun it hit => ?_⟩
  simp only [List.mem_append] at hit
  rcases hit with ((h | h) | h) | (h | h)
  · exact hPQ it (List.mem_append_left _ h)
  · exact h₇ it (by simp [h])
  · exact h₇ it (by simp [h])
  · exact h₇ it (by simp [h])
  · exact hPQ it (List.mem_append_right _ h)

mutual
/-- **A crossing of a live tree with a graft that the normal form removes** is a crossing of the graft, or stands in
the tree over the graft corner only. -/
theorem RTree.dead_loc (kP : ℕ) (g : RTree) : ∀ t : RTree, t.Live → t.keys.Nodup →
    ∀ x ∈ (RTree.sbSubstCorner kP g t).deadCross, x.1 ∈ g.keys ∨ DeadAt kP x.1 t.citems
  | .equality cs, hl, hnd, x, hx => by
    simp only [RTree.sbSubstCorner, RTree.deadCross] at hx
    exact RForest.dead_loc kP g cs hl hnd x hx
  | .crossing key p inv c, hl, hnd, x, hx => by
    simp only [RTree.keys, List.nodup_cons] at hnd
    simp only [RTree.sbSubstCorner, RTree.deadCross, List.mem_append] at hx
    have hcit : RTree.citems (.crossing key p inv c) =
        [Sum.inl ⟨key, some false, p⟩] ++ c.citems ++ [Sum.inl ⟨key, some true, p⟩] := by
      simp [RTree.citems]
    rcases hx with hx | hx
    · rcases RTree.dead_loc kP g c hl.2 hnd.2 x hx with h | h
      · exact Or.inl h
      · right
        rw [hcit]
        have hκ : x.1 ∈ c.keys := by
          obtain ⟨X, C, Y, n, f, e, h₁, -⟩ := h
          rw [← h₁]
          exact RTree.citems_key c n (by rw [e]; simp)
        refine h.lift _ _ fun it hit => ?_
        simp only [List.mem_append, List.mem_singleton, Sum.inl.injEq] at hit
        rcases hit with rfl | rfl <;> exact fun e => hnd.1 (by simp only at e; rw [e]; exact hκ)
    · split at hx
      · rename_i hz
        simp only [List.mem_singleton] at hx
        subst hx
        right
        obtain ⟨a, b⟩ := RTree.leafless_subst kP g c hz
        refine ⟨[], c.citems, [], ⟨key, some false, p⟩, ⟨key, some true, p⟩, by simp [RTree.citems], rfl, rfl, rfl,
          rfl, b hl.1, a, fun it hit => ?_⟩
        simp only [List.nil_append, List.append_nil] at hit
        exact fun e => hnd.1 (by simp only at e; rw [← e]; exact RTree.citems_key c it hit)
      · simp at hx
  | .readout _ _ _ _, _, _, x, hx => by simp [RTree.sbSubstCorner, RTree.deadCross] at hx
  | .corner c₀, _, _, x, hx => by
    simp only [RTree.sbSubstCorner] at hx
    split at hx
    · exact Or.inl (RTree.deadCross_keys g x hx)
    · simp [RTree.deadCross] at hx

theorem RForest.dead_loc (kP : ℕ) (g : RTree) : ∀ cs : RForest, cs.Live → cs.keys.Nodup →
    ∀ x ∈ (cs.sbSubstCorner kP g).deadCross, x.1 ∈ g.keys ∨ DeadAt kP x.1 cs.citems
  | .nil, _, _, x, hx => by simp [RForest.sbSubstCorner, RForest.deadCross] at hx
  | .cons t rest, hl, hnd, x, hx => by
    simp only [RForest.keys, List.nodup_append] at hnd
    simp only [RForest.sbSubstCorner, RForest.deadCross, List.mem_append] at hx
    have hcit' : RForest.citems (.cons t rest) = [] ++ t.citems ++ rest.citems := by simp [RForest.citems]
    have hcit : RForest.citems (.cons t rest) = t.citems ++ rest.citems ++ [] := by simp [RForest.citems]
    rcases hx with hx | hx
    · rcases RTree.dead_loc kP g t hl.1 hnd.1 x hx with h | h
      · exact Or.inl h
      · right
        rw [hcit']
        have hκ : x.1 ∈ t.keys := by
          obtain ⟨X, C, Y, n, f, e, h₁, -⟩ := h
          rw [← h₁]
          exact RTree.citems_key t n (by rw [e]; simp)
        refine h.lift _ _ fun it hit => ?_
        simp only [List.nil_append] at hit
        exact fun e => hnd.2.2 _ hκ _ (RForest.citems_key rest it hit) e.symm
    · rcases RForest.dead_loc kP g rest hl.2 hnd.2.1 x hx with h | h
      · exact Or.inl h
      · right
        rw [hcit]
        have hκ : x.1 ∈ rest.keys := by
          obtain ⟨X, C, Y, n, f, e, h₁, -⟩ := h
          rw [← h₁]
          exact RForest.citems_key rest n (by rw [e]; simp)
        refine h.lift _ _ fun it hit => ?_
        simp only [List.append_nil] at hit
        exact fun e => hnd.2.2 _ (RTree.citems_key t it hit) _ hκ e
end

/-! ## Runs away from the graft corner -/

/-- A run of items followed by a corner end, against a part followed by the corner `k`. -/
theorem corner_first_dr {k : ℕ} : ∀ (A : List RItem) (CB C₁ R : List (RItem ⊕ ℕ)),
    A.map Sum.inl ++ CB = C₁ ++ .inr k :: R → (∀ c, Sum.inr c ∉ C₁) →
    (CB = [] ∨ ∃ c CB₀, CB = .inr c :: CB₀) → ∃ CB₀, CB = .inr k :: CB₀
  | [], CB, C₁, R, h, hC, hCB => by
    simp only [List.map_nil, List.nil_append] at h
    rcases hCB with rfl | ⟨c, CB₀, rfl⟩
    · cases C₁ <;> simp at h
    · cases C₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Sum.inr.injEq] at h
        exact ⟨CB₀, by rw [h.1]⟩
      | cons x C₁ =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) (hC c)
  | a :: A, CB, C₁, R, h, hC, hCB => by
    cases C₁ with
    | nil => simp at h
    | cons x C₁ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      exact corner_first_dr A CB C₁ R h.2 (fun c hc => hC c (List.mem_cons_of_mem _ hc)) hCB

theorem exists_first_corner_dr {k : ℕ} : ∀ (C : List (RItem ⊕ ℕ)), Sum.inr k ∈ C → (∀ c, Sum.inr c ∈ C → c = k) →
    ∃ C₁ R, C = C₁ ++ .inr k :: R ∧ ∀ c, Sum.inr c ∉ C₁
  | [], h, _ => by simp at h
  | x :: C, h, hall => by
    rcases x with it | c
    · have h' : Sum.inr k ∈ C := by simpa using h
      obtain ⟨C₁, R, e, hC₁⟩ := exists_first_corner_dr C h' fun c hc => hall c (List.mem_cons_of_mem _ hc)
      exact ⟨.inl it :: C₁, R, by rw [e]; rfl, fun c hc => by
        rcases List.mem_cons.mp hc with hc | hc
        · cases hc
        · exact hC₁ c hc⟩
    · have hc := hall c List.mem_cons_self
      subst hc
      exact ⟨[], C, rfl, by simp⟩

/-- **A run between two corners other than `kP` holds no side of a crossing standing over `kP` only.** -/
theorem run_avoids_dead {kP κ : ℕ} {L : List (RItem ⊕ ℕ)} (hD : DeadAt kP κ L) {c₁ c₂ : Option ℕ} {G : List RItem}
    (hG : Delim c₁ c₂ G L) (h₁ : c₁ ≠ some kP) (h₂ : c₂ ≠ some kP) : ∀ it ∈ G, it.key ≠ κ := by
  intro it hit hk
  obtain ⟨X, C, Y, n, f, eL, hn, hf, hns, hfs, hkC, hallC, hother⟩ := hD
  obtain ⟨CA, CB, eG, hCA, hCB⟩ := hG
  obtain ⟨G₁, G₂, rfl⟩ := List.append_of_mem hit
  have hL : L = (CA ++ G₁.map Sum.inl) ++ Sum.inl it :: (G₂.map Sum.inl ++ CB) := by
    rw [eG]; simp
  have hin : Sum.inl it ∈ L := by rw [hL]; simp
  have hnf : n ≠ f := fun e => by rw [e, hfs] at hns; cases hns
  -- the item is the near or the far side
  have hcase : it = n ∨ it = f := by
    rw [eL] at hin
    simp only [List.mem_append, List.mem_cons, Sum.inl.injEq] at hin
    rcases hin with h | rfl | h | rfl | h
    · exact absurd hk (hother it (by simp [h]))
    · exact Or.inl rfl
    · exact absurd hk (hother it (by simp [h]))
    · exact Or.inr rfl
    · exact absurd hk (hother it (by simp [h]))
  have hnot : ∀ it' ∈ X ++ C ++ Y, it' ≠ Sum.inl n ∧ it' ≠ Sum.inl f := by
    intro it' hit'
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; exact hother n hit' hn
    · subst e; exact hother f hit' hf
  rcases hcase with rfl | rfl
  · -- the near side: the next corner after it is `kP`
    have e₂ : L = X ++ Sum.inl it :: (C ++ Sum.inl f :: Y) := eL
    have hsplit := split_of_once (hL.symm.trans e₂)
      (fun hm => (hnot _ (by simp [hm])).1 rfl)
      (fun hm => by
        simp only [List.mem_append, List.mem_cons, Sum.inl.injEq] at hm
        rcases hm with hm | hm | hm
        · exact (hnot _ (by simp [hm])).1 rfl
        · exact hnf hm
        · exact (hnot _ (by simp [hm])).1 rfl)
    obtain ⟨C₁, R, eC, hC₁⟩ := exists_first_corner_dr C hkC hallC
    have e₃ : G₂.map Sum.inl ++ CB = C₁ ++ Sum.inr kP :: (R ++ Sum.inl f :: Y) := by rw [hsplit.2, eC]; simp
    have hCB' : CB = [] ∨ ∃ c CB₀, CB = Sum.inr c :: CB₀ := by
      cases c₂ with
      | none => exact Or.inl hCB
      | some c => obtain ⟨CB₀, e⟩ := hCB; exact Or.inr ⟨c, CB₀, e⟩
    obtain ⟨CB₀, eCB⟩ := corner_first_dr G₂ CB C₁ _ e₃ hC₁ hCB'
    cases c₂ with
    | none => rw [hCB] at eCB; cases eCB
    | some c =>
      obtain ⟨CB₁, e⟩ := hCB
      rw [e] at eCB
      simp only [List.cons.injEq, Sum.inr.injEq] at eCB
      exact h₂ (by rw [eCB.1])
  · -- the far side: the corner before it is `kP`
    have e₂ : L = (X ++ Sum.inl n :: C) ++ Sum.inl it :: Y := by rw [eL]; simp
    have hsplit := split_of_once (hL.symm.trans e₂)
      (fun hm => by
        simp only [List.mem_append, List.mem_cons, Sum.inl.injEq] at hm
        rcases hm with hm | hm | hm
        · exact (hnot _ (by simp [hm])).2 rfl
        · exact hnf hm.symm
        · exact (hnot _ (by simp [hm])).2 rfl)
      (fun hm => (hnot _ (by simp [hm])).2 rfl)
    obtain ⟨C₁, R, eC, hC₁⟩ := exists_first_corner_dr C.reverse (by simpa using hkC)
      (fun c hc => hallC c (by simpa using hc))
    have e₃ : G₁.reverse.map Sum.inl ++ CA.reverse =
        C₁ ++ Sum.inr kP :: (R ++ [Sum.inl n] ++ X.reverse) := by
      calc G₁.reverse.map Sum.inl ++ CA.reverse = (CA ++ G₁.map Sum.inl).reverse := by simp [List.map_reverse]
        _ = (X ++ Sum.inl n :: C).reverse := by rw [hsplit.1]
        _ = C.reverse ++ Sum.inl n :: X.reverse := by simp
        _ = _ := by rw [eC]; simp
    have hCA' : CA.reverse = [] ∨ ∃ c CB₀, CA.reverse = Sum.inr c :: CB₀ := by
      cases c₁ with
      | none => exact Or.inl (by rw [hCA]; rfl)
      | some c => obtain ⟨CA₀, e⟩ := hCA; exact Or.inr ⟨c, CA₀.reverse, by rw [e]; simp⟩
    obtain ⟨CB₀, eCA⟩ := corner_first_dr G₁.reverse CA.reverse C₁ _ e₃ hC₁ hCA'
    cases c₁ with
    | none => rw [hCA] at eCA; cases eCA
    | some c =>
      obtain ⟨CA₀, e⟩ := hCA
      rw [e] at eCA
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.cons.injEq, Sum.inr.injEq] at eCA
      exact h₁ (by rw [eCA.1])

/-- **The normal form of a live tree with a graft deletes nothing from a run between corners other than the graft
corner** whose keys are not those of the graft. -/
theorem DelR.eq_of_run {kP : ℕ} {g T₀ : RTree} (hl : T₀.Live) (hnd : T₀.keys.Nodup) {c₁ c₂ : Option ℕ}
    {G : List RItem} (hD : Delim c₁ c₂ G T₀.citems) (h₁ : c₁ ≠ some kP) (h₂ : c₂ ≠ some kP)
    (hg : ∀ it ∈ G, it.key ∉ g.keys) (s : WordProgram × ℕ) {G₀ : List RItem}
    (hR : DelR ((RTree.sbSubstCorner kP g T₀).norm s).2.2 G G₀) : G₀ = G := by
  have key : ∀ it ∈ G, ∀ p inv, NormStep.stub it.key p inv ∉ ((RTree.sbSubstCorner kP g T₀).norm s).2.2 := by
    intro it hit p inv hm
    have hs : (it.key, p, inv) ∈ NormStep.stubs ((RTree.sbSubstCorner kP g T₀).norm s).2.2 :=
      List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    rw [RTree.stubs_norm] at hs
    rcases RTree.dead_loc kP g T₀ hl hnd _ hs with h | h
    · exact hg it hit h
    · exact run_avoids_dead h hD h₁ h₂ it hit rfl
  clear hD h₁ h₂ hg
  induction hR with
  | nil => rfl
  | keep it _ ih => rw [ih fun it' h => key it' (List.mem_cons_of_mem _ h)]
  | drop it _ hst _ _ _ =>
    obtain ⟨p, inv, hm⟩ := hst
    exact absurd hm (key it List.mem_cons_self p inv)

end SymPlGH.Paper.Section14Record
