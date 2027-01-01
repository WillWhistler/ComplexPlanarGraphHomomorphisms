module

public import SymPlGH.Paper.Section14RecordMoveM2Lift

/-!
# Cleaning and re-rooting (Lemma 14.23)

The trees of the open state are compared with those of the record after cleaning (`CTree.clean`). Re-rooting a tree
at a leaf and cleaning gives the same tree as re-rooting the cleaned tree at that leaf, with the cleaned attached
part, and cleaning (`CTree.clean_rerootIn`). The cleaned re-rooted tree depends on the attached part only through
its cleaned tree (`CTree.clean_rerootIn_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem CTree.clean_leaf (k : ℕ) : (CTree.leaf k).clean = .leaf k := rfl

theorem CTree.clean_strip_eq (W : Word) (a b : List ℕ) (c : CTree) :
    (CTree.strip W a b c).clean = if W = [] ∧ a = [] ∧ b = [] then c.clean else .strip W a b c.clean := by
  simp only [CTree.clean]

/-- Strips over trees that clean alike clean alike. -/
theorem CTree.clean_strip_congr (W : Word) (a b : List ℕ) {c c' : CTree} (h : c.clean = c'.clean) :
    (CTree.strip W a b c).clean = (CTree.strip W a b c').clean := by
  rw [CTree.clean_strip_eq, CTree.clean_strip_eq, h]

theorem length_dualWord_m2 (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

theorem CForest.clean_cons (t : CTree) (rest : CForest) :
    (CForest.cons t rest).clean = if t.clean.isEmptyCopy then rest.clean else .cons t.clean rest.clean := rfl

/-- The children of a forest cleaned, the empty ones dropped. -/
def cleanList (L : List CTree) : List CTree := (L.map CTree.clean).filter fun t => !t.isEmptyCopy

theorem cleanList_append (A B : List CTree) : cleanList (A ++ B) = cleanList A ++ cleanList B := by
  simp [cleanList, List.filter_append]

theorem cleanList_cons (t : CTree) (L : List CTree) :
    cleanList (t :: L) = if t.clean.isEmptyCopy then cleanList L else t.clean :: cleanList L := by
  simp only [cleanList, List.map_cons, List.filter_cons]
  split_ifs <;> simp_all

theorem cleanList_reverse (L : List CTree) : cleanList L.reverse = (cleanList L).reverse := by
  simp [cleanList, List.map_reverse, List.filter_reverse]

theorem cleanList_cleanList : ∀ L : List CTree, cleanList (cleanList L) = cleanList L
  | [] => rfl
  | t :: L => by
    rw [cleanList_cons]
    split_ifs with h
    · exact cleanList_cleanList L
    · rw [cleanList_cons, CTree.clean_clean, if_neg h, cleanList_cleanList L]

theorem CForest.clean_ofList : ∀ L : List CTree, (CForest.ofList L).clean = CForest.ofList (cleanList L)
  | [] => rfl
  | t :: L => by
    rw [CForest.ofList, CForest.clean_cons, CForest.clean_ofList L, cleanList_cons]
    split_ifs <;> rfl

theorem CForest.toList_clean : ∀ cs : CForest, cs.clean.toList = cleanList cs.toList
  | .nil => rfl
  | .cons t rest => by
    rw [CForest.clean_cons, CForest.toList, cleanList_cons]
    split_ifs
    · exact CForest.toList_clean rest
    · rw [CForest.toList, CForest.toList_clean rest]

/-- Two copies whose children clean alike clean alike. -/
theorem CTree.clean_copy_ofList {L L' : List CTree} (h : cleanList L = cleanList L') :
    (CTree.copy (CForest.ofList L)).clean = (CTree.copy (CForest.ofList L')).clean := by
  rw [CTree.clean_copy, CTree.clean_copy, CForest.clean_ofList, CForest.clean_ofList, h]

mutual
/-- **The cleaned re-rooted tree depends on the attached part only through its cleaned tree.** -/
theorem CTree.clean_rerootIn_congr (k : ℕ) : ∀ (A : CTree) {Q Q' : CTree}, Q.clean = Q'.clean →
    (A.rerootIn k Q).clean = (A.rerootIn k Q').clean
  | .copy cs, Q, Q', h => CForest.clean_rerootIn_congr k cs [] h
  | .strip W a b c, Q, Q', h => by
    simp only [CTree.rerootIn]
    exact CTree.clean_rerootIn_congr k c (CTree.clean_strip_congr _ _ _ h)
  | .decoder _ _, _, _, h => h
  | .leaf _, _, _, h => h

theorem CForest.clean_rerootIn_congr (k : ℕ) : ∀ (cs : CForest) (pre : List CTree) {Q Q' : CTree},
    Q.clean = Q'.clean → (cs.rerootIn k Q pre).clean = (cs.rerootIn k Q' pre).clean
  | .nil, _, _, _, h => h
  | .cons t rest, pre, Q, Q', h => by
    simp only [CForest.rerootIn]
    split_ifs
    · refine CTree.clean_rerootIn_congr k t ?_
      refine CTree.clean_copy_ofList ?_
      rw [cleanList_append, cleanList_append, cleanList_cons, cleanList_cons, h]
    · exact CForest.clean_rerootIn_congr k rest (t :: pre) h
end

theorem CTree.leaves_eq_nil_of_isEmptyCopy {t : CTree} (h : t.clean.isEmptyCopy = true) : t.leaves = [] := by
  rw [← CTree.leaves_clean, CTree.eq_of_isEmptyCopy h]; rfl

/-- A copy of one tree cleans to that tree cleaned. -/
theorem clean_copy_one (H : CTree) : (CTree.copy (CForest.ofList [H])).clean = H.clean := by
  rw [CTree.clean_copy, CForest.clean_ofList, cleanList_cons]
  split_ifs with hH
  · rw [CTree.eq_of_isEmptyCopy hH]; rfl
  · rfl

mutual
/-- **Re-rooting commutes with cleaning, up to cleaning.** -/
theorem CTree.clean_rerootIn (k : ℕ) : ∀ (X H : CTree), k ∈ X.leaves →
    (X.rerootIn k H).clean = (X.clean.rerootIn k H.clean).clean
  | .copy cs, H, hk => by
    have hk' : k ∈ cs.leaves := by simpa [CTree.leaves] using hk
    have hF := CForest.clean_rerootIn k cs H [] [] rfl hk'
    simp only [CTree.rerootIn] at hF ⊢
    rw [hF, CTree.clean_copy]
    unfold CForest.collapse
    split
    · next t ht =>
      rw [ht]
      simp only [CForest.rerootIn]
      have htk : k ∈ t.leaves := by
        have := CForest.leaves_clean cs; rw [ht] at this
        simpa [CForest.leaves, ← this] using hk'
      rw [if_pos htk]
      refine CTree.clean_rerootIn_congr k t ?_
      have := clean_copy_one H.clean
      simp only [CForest.toList, List.nil_append, List.reverse_nil] at this ⊢
      rw [this, CTree.clean_clean]
    · rfl
  | .strip W a b c, H, hk => by
    have hk' : k ∈ c.leaves := by simpa [CTree.leaves] using hk
    simp only [CTree.rerootIn]
    rw [CTree.clean_rerootIn k c _ hk', CTree.clean_strip_eq W a b c]
    by_cases hW : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := hW
      simp only [and_self, ite_true]
      refine CTree.clean_rerootIn_congr k c.clean ?_
      rw [CTree.clean_strip_eq, CTree.clean_clean]
      simp [WordNode.dualWord, CTree.clean_clean]
    · rw [if_neg hW]
      simp only [CTree.rerootIn]
      refine CTree.clean_rerootIn_congr k c.clean ?_
      have hW' : ¬ (WordNode.dualWord W = [] ∧ b = [] ∧ a = []) := by
        rintro ⟨h₁, h₂, h₃⟩
        exact hW ⟨List.eq_nil_of_length_eq_zero (by rw [← length_dualWord_m2, h₁]; rfl), h₃, h₂⟩
      rw [CTree.clean_strip_eq, CTree.clean_strip_eq, if_neg hW', if_neg hW', CTree.clean_clean,
        CTree.clean_strip_eq, if_neg hW', CTree.clean_clean]
  | .decoder _ _, _, hk => by simp [CTree.leaves] at hk
  | .leaf _, H, _ => by simp only [CTree.rerootIn, CTree.clean_leaf, CTree.clean_clean]

/-- Re-rooting at a COPY vertex commutes with cleaning, the children passed cleaned and the empty ones dropped. -/
theorem CForest.clean_rerootIn (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre pre' : List CTree),
    cleanList pre = pre' → k ∈ cs.leaves →
      (cs.rerootIn k H pre).clean = (cs.clean.rerootIn k H.clean pre').clean
  | .nil, _, _, _, _, hk => by simp [CForest.leaves] at hk
  | .cons t rest, H, pre, pre', hp, hk => by
    simp only [CForest.rerootIn]
    rw [CForest.clean_cons]
    by_cases hkt : k ∈ t.leaves
    · have hne : t.clean.isEmptyCopy = false := by
        cases h : t.clean.isEmptyCopy
        · rfl
        · rw [CTree.leaves_eq_nil_of_isEmptyCopy h] at hkt; simp at hkt
      have hkt' : k ∈ t.clean.leaves := by rw [CTree.leaves_clean]; exact hkt
      rw [if_pos hkt, hne, if_neg (by simp), CForest.rerootIn, if_pos hkt', CTree.clean_rerootIn k t _ hkt]
      refine CTree.clean_rerootIn_congr k t.clean ?_
      rw [CTree.clean_clean]
      refine CTree.clean_copy_ofList ?_
      rw [cleanList_append, cleanList_append, ← CForest.toList_clean, ← CForest.toList_clean, CForest.clean_clean,
        cleanList_cons, cleanList_cons, CTree.clean_clean, cleanList_reverse, cleanList_reverse, ← hp,
        cleanList_cleanList]
    · have hkr : k ∈ rest.leaves := by
        simp only [CForest.leaves, List.mem_append] at hk; exact hk.resolve_left hkt
      rw [if_neg hkt]
      split_ifs with he
      · exact CForest.clean_rerootIn k rest H (t :: pre) pre' (by rw [cleanList_cons, if_pos he, hp]) hkr
      · rw [CForest.rerootIn, if_neg (by rw [CTree.leaves_clean]; exact hkt)]
        exact CForest.clean_rerootIn k rest H (t :: pre) (t.clean :: pre')
          (by rw [cleanList_cons, if_neg he, hp]) hkr
end

/-! ## Clean trees stay clean when re-rooted -/

mutual
/-- **A clean tree**: no empty strip, the subtree of a strip clean or empty, the children of an equality tensor
clean, not empty, and at least two. -/
def CTree.IsClean : CTree → Prop
  | .copy cs => 2 ≤ cs.toList.length ∧ CForest.IsCleanF cs
  | .strip W a b c => ¬ (W = [] ∧ a = [] ∧ b = []) ∧ (c = .copy .nil ∨ CTree.IsClean c)
  | .decoder _ _ => True
  | .leaf _ => True

/-- Clean children, none of them empty. -/
def CForest.IsCleanF : CForest → Prop
  | .nil => True
  | .cons t rest => t.isEmptyCopy = false ∧ CTree.IsClean t ∧ CForest.IsCleanF rest
end

theorem CForest.isCleanF_ofList : ∀ L : List CTree, (∀ t ∈ L, t.isEmptyCopy = false ∧ t.IsClean) →
    (CForest.ofList L).IsCleanF
  | [], _ => trivial
  | t :: L, h => ⟨(h t List.mem_cons_self).1, (h t List.mem_cons_self).2,
      CForest.isCleanF_ofList L fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem CForest.mem_isCleanF : ∀ {cs : CForest}, cs.IsCleanF → ∀ t ∈ cs.toList, t.isEmptyCopy = false ∧ t.IsClean
  | .nil, _, _, h => by simp [CForest.toList] at h
  | .cons u rest, hc, t, h => by
    simp only [CForest.toList, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨hc.1, hc.2.1⟩
    · exact CForest.mem_isCleanF hc.2.2 t h

theorem CForest.toList_ofList' : ∀ L : List CTree, (CForest.ofList L).toList = L
  | [] => rfl
  | t :: L => by simp [CForest.ofList, CForest.toList, CForest.toList_ofList' L]

mutual
/-- A clean tree is its own clean tree. -/
theorem CTree.clean_of_isClean : ∀ t : CTree, t.IsClean → t.clean = t
  | .copy cs, ⟨hl, hc⟩ => by
    rw [CTree.clean_copy, CForest.clean_of_isCleanF cs hc]
    unfold CForest.collapse
    split
    · next u => simp [CForest.toList] at hl
    · rfl
  | .strip W a b c, ⟨hW, hc⟩ => by
    rw [CTree.clean_strip_eq, if_neg hW]
    rcases hc with rfl | hc
    · rfl
    · rw [CTree.clean_of_isClean c hc]
  | .decoder _ _, _ => rfl
  | .leaf _, _ => rfl

theorem CForest.clean_of_isCleanF : ∀ cs : CForest, cs.IsCleanF → cs.clean = cs
  | .nil, _ => rfl
  | .cons t rest, ⟨he, ht, hr⟩ => by
    rw [CForest.clean_cons, CTree.clean_of_isClean t ht, he, if_neg (by simp),
      CForest.clean_of_isCleanF rest hr]
end

theorem length_dualWord_eq_zero {W : Word} (h : WordNode.dualWord W = []) : W = [] :=
  List.eq_nil_of_length_eq_zero (by rw [← length_dualWord_m2, h]; rfl)

theorem isEmptyCopy_copy_ofList : ∀ L : List CTree, L ≠ [] → (CTree.copy (CForest.ofList L)).isEmptyCopy = false
  | [], h => (h rfl).elim
  | _ :: _, _ => rfl

mutual
/-- **A clean tree re-rooted at a leaf, with a clean attached part, is clean.** -/
theorem CTree.isClean_rerootIn (k : ℕ) : ∀ (X H : CTree), X.IsClean → H.IsClean → H.isEmptyCopy = false →
    k ∈ X.leaves → (X.rerootIn k H).IsClean
  | .copy cs, H, ⟨hl, hc⟩, hH, hHe, hk => by
    simp only [CTree.rerootIn]
    exact CForest.isClean_rerootIn k cs H [] hc (by simp) hH hHe (by simpa using hl)
      (by simpa [CTree.leaves] using hk)
  | .strip W a b c, H, ⟨hW, hc⟩, hH, hHe, hk => by
    have hk' : k ∈ c.leaves := by simpa [CTree.leaves] using hk
    have hc' : c.IsClean := by
      rcases hc with rfl | hc
      · simp [CTree.leaves, CForest.leaves] at hk'
      · exact hc
    simp only [CTree.rerootIn]
    refine CTree.isClean_rerootIn k c _ hc' ⟨?_, Or.inr hH⟩ rfl hk'
    rintro ⟨h₁, h₂, h₃⟩
    exact hW ⟨length_dualWord_eq_zero h₁, h₃, h₂⟩
  | .decoder _ _, _, _, _, _, hk => by simp [CTree.leaves] at hk
  | .leaf _, H, _, hH, _, _ => hH

/-- Re-rooting a clean forest with clean passed children keeps it clean. -/
theorem CForest.isClean_rerootIn (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre : List CTree), cs.IsCleanF →
    (∀ t ∈ pre, t.isEmptyCopy = false ∧ t.IsClean) → H.IsClean → H.isEmptyCopy = false →
    2 ≤ cs.toList.length + pre.length → k ∈ cs.leaves → (cs.rerootIn k H pre).IsClean
  | .nil, _, _, _, _, _, _, _, hk => by simp [CForest.leaves] at hk
  | .cons t rest, H, pre, ⟨hte, htc, hrc⟩, hpre, hH, hHe, hlen, hk => by
    simp only [CForest.rerootIn]
    split_ifs with hkt
    · refine CTree.isClean_rerootIn k t _ htc ⟨?_, ?_⟩ (isEmptyCopy_copy_ofList _ (by simp)) hkt
      · rw [CForest.toList_ofList']
        simp only [CForest.toList, List.length_cons] at hlen
        simp only [List.length_append, List.length_cons, List.length_reverse]
        omega
      · refine CForest.isCleanF_ofList _ fun u hu => ?_
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
        rcases hu with hu | rfl | hu
        · exact CForest.mem_isCleanF hrc u hu
        · exact ⟨hHe, hH⟩
        · exact hpre u hu
    · have hkr : k ∈ rest.leaves := by
        simp only [CForest.leaves, List.mem_append] at hk; exact hk.resolve_left hkt
      refine CForest.isClean_rerootIn k rest H (t :: pre) hrc ?_ hH hHe ?_ hkr
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨hte, htc⟩
        · exact hpre u hu
      · simp only [CForest.toList, List.length_cons] at hlen ⊢; omega
end

mutual
/-- **The cleaned tree is clean**, unless it is the empty equality tensor. -/
theorem CTree.isClean_clean : ∀ t : CTree, t.clean.isEmptyCopy = false → t.clean.IsClean
  | .copy cs, h => by
    have hF := CForest.isCleanF_clean cs
    rw [CTree.clean_copy] at h ⊢
    match hc : cs.clean with
    | .nil => rw [hc] at h; simp [CForest.collapse, CTree.isEmptyCopy] at h
    | .cons u .nil => rw [hc] at hF; exact hF.2.1
    | .cons u (.cons v rest) => rw [hc] at hF; exact ⟨by simp [CForest.toList], hF⟩
  | .strip W a b c, h => by
    rw [CTree.clean_strip_eq] at h ⊢
    split_ifs at h ⊢ with hW
    · exact CTree.isClean_clean c h
    · refine ⟨hW, ?_⟩
      cases hc : c.clean.isEmptyCopy
      · exact Or.inr (CTree.isClean_clean c hc)
      · exact Or.inl (CTree.eq_of_isEmptyCopy hc)
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

/-- The cleaned forest has clean children, none empty. -/
theorem CForest.isCleanF_clean : ∀ cs : CForest, cs.clean.IsCleanF
  | .nil => trivial
  | .cons t rest => by
    rw [CForest.clean_cons]
    split_ifs with h
    · exact CForest.isCleanF_clean rest
    · have h' : t.clean.isEmptyCopy = false := by simpa using h
      exact ⟨h', CTree.isClean_clean t h', CForest.isCleanF_clean rest⟩
end

/-- **Re-rooting a cleaned tree at a leaf, with a clean attached part, needs no further cleaning.** -/
theorem CTree.clean_rerootIn_clean (k : ℕ) (X H : CTree) (hk : k ∈ X.leaves) (hH : H.IsClean)
    (hHe : H.isEmptyCopy = false) : (X.clean.rerootIn k H).clean = X.clean.rerootIn k H := by
  have hX : X.clean.isEmptyCopy = false := by
    cases h : X.clean.isEmptyCopy
    · rfl
    · rw [CTree.leaves_eq_nil_of_isEmptyCopy h] at hk; simp at hk
  exact CTree.clean_of_isClean _ (CTree.isClean_rerootIn k _ H (CTree.isClean_clean X hX) hH hHe
    (by rw [CTree.leaves_clean]; exact hk))

/-! ## Substitution at a leaf away from the new root -/

mutual
theorem CTree.mem_leaves_substAt (m k : ℕ) (S : CTree) (hmk : m ≠ k) :
    ∀ X : CTree, (k ∈ (X.substAt m S).leaves ↔ k ∈ X.leaves ∨ (m ∈ X.leaves ∧ k ∈ S.leaves))
  | .copy cs => by simpa [CTree.substAt, CTree.leaves] using CForest.mem_leaves_substAt m k S hmk cs
  | .strip W a b c => by simpa [CTree.substAt, CTree.leaves] using CTree.mem_leaves_substAt m k S hmk c
  | .decoder _ _ => by simp [CTree.substAt, CTree.leaves]
  | .leaf j => by
    simp only [CTree.substAt, CTree.leaves]
    split_ifs with h
    · subst h; simp [Ne.symm hmk]
    · simp only [CTree.leaves, List.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (h' | ⟨h', -⟩)
        · exact h'
        · exact absurd h'.symm h

theorem CForest.mem_leaves_substAt (m k : ℕ) (S : CTree) (hmk : m ≠ k) :
    ∀ cs : CForest, (k ∈ (cs.substAt m S).leaves ↔ k ∈ cs.leaves ∨ (m ∈ cs.leaves ∧ k ∈ S.leaves))
  | .nil => by simp [CForest.substAt, CForest.leaves]
  | .cons t rest => by
    simp only [CForest.substAt, CForest.leaves, List.mem_append, CTree.mem_leaves_substAt m k S hmk t,
      CForest.mem_leaves_substAt m k S hmk rest]
    tauto
end

theorem CForest.substAt_ofList (m : ℕ) (S : CTree) : ∀ L : List CTree,
    (CForest.ofList L).substAt m S = CForest.ofList (L.map fun t => t.substAt m S)
  | [] => rfl
  | t :: L => by simp [CForest.ofList, CForest.substAt, CForest.substAt_ofList m S L]

theorem CForest.toList_substAt (m : ℕ) (S : CTree) : ∀ cs : CForest,
    (cs.substAt m S).toList = cs.toList.map fun t => t.substAt m S
  | .nil => rfl
  | .cons t rest => by simp [CForest.substAt, CForest.toList, CForest.toList_substAt m S rest]

mutual
/-- **Substituting at a leaf other than the new root commutes with re-rooting**, for a substituted tree without the
new root among its leaves. -/
theorem CTree.substAt_rerootIn (m k : ℕ) (S : CTree) (hmk : m ≠ k) (hS : k ∉ S.leaves) :
    ∀ (X H : CTree), k ∈ X.leaves → (X.rerootIn k H).substAt m S = (X.substAt m S).rerootIn k (H.substAt m S)
  | .copy cs, H, hk => by
    simp only [CTree.rerootIn, CTree.substAt]
    simpa using CForest.substAt_rerootIn m k S hmk hS cs H [] (by simpa [CTree.leaves] using hk)
  | .strip W a b c, H, hk => by
    simp only [CTree.rerootIn, CTree.substAt]
    rw [CTree.substAt_rerootIn m k S hmk hS c _ (by simpa [CTree.leaves] using hk)]
    rfl
  | .decoder _ _, _, hk => by simp [CTree.leaves] at hk
  | .leaf j, H, hk => by
    have hj : k = j := by simpa [CTree.leaves] using hk
    subst hj
    simp [CTree.rerootIn, CTree.substAt, Ne.symm hmk]

theorem CForest.substAt_rerootIn (m k : ℕ) (S : CTree) (hmk : m ≠ k) (hS : k ∉ S.leaves) :
    ∀ (cs : CForest) (H : CTree) (pre : List CTree), k ∈ cs.leaves →
      (cs.rerootIn k H pre).substAt m S =
        (cs.substAt m S).rerootIn k (H.substAt m S) (pre.map fun t => t.substAt m S)
  | .nil, _, _, hk => by simp [CForest.leaves] at hk
  | .cons t rest, H, pre, hk => by
    simp only [CForest.rerootIn, CForest.substAt]
    by_cases hkt : k ∈ t.leaves
    · have hkt' : k ∈ (t.substAt m S).leaves := (CTree.mem_leaves_substAt m k S hmk t).2 (Or.inl hkt)
      rw [if_pos hkt, if_pos hkt', CTree.substAt_rerootIn m k S hmk hS t _ hkt]
      simp only [CTree.substAt, CForest.substAt_ofList, List.map_append, List.map_cons, List.map_reverse,
        CForest.toList_substAt]
    · have hkt' : k ∉ (t.substAt m S).leaves := fun h =>
        ((CTree.mem_leaves_substAt m k S hmk t).1 h).elim hkt (fun h' => hS h'.2)
      have hkr : k ∈ rest.leaves := by
        simp only [CForest.leaves, List.mem_append] at hk; exact hk.resolve_left hkt
      rw [if_neg hkt, if_neg hkt', CForest.substAt_rerootIn m k S hmk hS rest H (t :: pre) hkr]
      rfl
end

/-- **Making the marks trivial commutes with re-rooting** at a leaf that is not a mark. -/
theorem CTree.stripMarks_rerootIn (k : ℕ) (h₁ : markOne ≠ k) (h₂ : markTwo ≠ k) (X H : CTree) (hk : k ∈ X.leaves) :
    (X.rerootIn k H).stripMarks = X.stripMarks.rerootIn k H.stripMarks := by
  unfold CTree.stripMarks
  rw [CTree.substAt_rerootIn _ _ _ h₁ (by simp [CTree.leaves, CForest.leaves]) X H hk,
    CTree.substAt_rerootIn _ _ _ h₂ (by simp [CTree.leaves, CForest.leaves]) _ _
      ((CTree.mem_leaves_substAt _ _ _ h₁ X).2 (Or.inl hk))]

end SymPlGH.Decision.Even.Open
