module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOrbit
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvSpot

/-!
# The unshaded bigon on records: a reading of single items and cups (Theorem 14.10, `The diagram`)

When the two sides of every cup are read one right after the other around a face (the first side first), the items
have distinct keys and sides, and no side belongs to two cups, the reading started from the last item when a cup
wraps is made of single items and cups side by side (`cupBlocks_of_adjacent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The sides of distinct cups are distinct, and the two sides of a cup are distinct. -/
theorem cup_sides_ne {C : List (RItem × RItem)} (hs : (C.flatMap fun c => [c.1.ks, c.2.ks]).Nodup)
    {c c' : RItem × RItem} (hc : c ∈ C) (hc' : c' ∈ C) : c.2.ks ≠ c'.1.ks := by
  intro h
  have := eq_of_nodup_flatMap hs hc hc' (x := c.2.ks) (by simp) (by simp [h])
  subst this
  have hb := (List.nodup_flatMap.mp hs).1 c hc
  simp [h] at hb

theorem cup_first_inj {C : List (RItem × RItem)} (hs : (C.flatMap fun c => [c.1.ks, c.2.ks]).Nodup)
    {c c' : RItem × RItem} (hc : c ∈ C) (hc' : c' ∈ C) (h : c.1.ks = c'.1.ks) : c = c' :=
  eq_of_nodup_flatMap hs hc hc' (x := c.1.ks) (by simp) (by simp [h])

/-- **A list whose cups are read side by side, linearly, is made of single items and cups.** -/
theorem cupBlocks_of_linear {C : List (RItem × RItem)} (hs : (C.flatMap fun c => [c.1.ks, c.2.ks]).Nodup) :
    ∀ (L : List RItem), (L.map RItem.ks).Nodup →
      (∀ c ∈ C, (c.1.ks ∈ L.map RItem.ks ∨ c.2.ks ∈ L.map RItem.ks) →
        ∃ j, ∃ h : j + 1 < L.length, (L[j]'(by omega)).ks = c.1.ks ∧ L[j + 1].ks = c.2.ks) → CupBlocks C L
  | [], _, _ => .nil
  | a :: L, hnd, hadj => by
    have hndL : (L.map RItem.ks).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have hna : a.ks ∉ L.map RItem.ks := (List.nodup_cons.mp (by simpa using hnd)).1
    cases hin : WBVisitKeys.inCups C a with
    | false =>
      refine .one a L hin (cupBlocks_of_linear hs L hndL fun c hc hside => ?_)
      obtain ⟨j, hj, h₁, h₂⟩ := hadj c hc (by simp only [List.map_cons, List.mem_cons]; tauto)
      rcases j with _ | j
      · exfalso
        have : WBVisitKeys.inCups C a = true :=
          List.any_eq_true.mpr ⟨c, hc, by simp at h₁; simp [h₁]⟩
        rw [hin] at this; cases this
      · exact ⟨j, by simp at hj; omega, by simpa using h₁, by simpa using h₂⟩
    | true =>
      obtain ⟨c, hc, hca⟩ := List.any_eq_true.mp hin
      have hca' : c.1.ks = a.ks ∨ c.2.ks = a.ks := by simpa [beq_iff_eq] using hca
      obtain ⟨j, hj, h₁, h₂⟩ := hadj c hc (by
        simp only [List.map_cons, List.mem_cons]
        rcases hca' with h | h
        · exact .inl (.inl h)
        · exact .inr (.inl h))
      -- the first side of the cup is `a`
      have hj0 : j = 0 := by
        rcases hca' with h | h
        · by_contra hne
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [List.getElem_cons_succ] at h₁
          exact hna (by rw [← h, ← h₁]; exact List.mem_map_of_mem (List.getElem_mem _))
        · exfalso
          simp only [List.getElem_cons_succ] at h₂
          exact hna (by rw [← h, ← h₂]; exact List.mem_map_of_mem (List.getElem_mem _))
      subst hj0
      cases L with
      | nil => simp at hj
      | cons b L' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h₁ h₂
        have hndL' : (L'.map RItem.ks).Nodup := (List.nodup_cons.mp (by simpa using hndL)).2
        have hnb : b.ks ∉ L'.map RItem.ks := (List.nodup_cons.mp (by simpa using hndL)).1
        refine .cup a b L' c hc h₁ h₂ (cupBlocks_of_linear hs L' hndL' fun c' hc' hside => ?_)
        obtain ⟨j', hj', h₁', h₂'⟩ := hadj c' hc' (by simp only [List.map_cons, List.mem_cons]; tauto)
        rcases j' with _ | _ | j'
        · exfalso
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h₁' h₂'
          have hcc := cup_first_inj hs hc hc' (h₁.symm.trans h₁')
          subst hcc
          rcases hside with h | h
          · exact hna (by simp only [List.map_cons, List.mem_cons]; exact .inr (by rw [h₁]; exact h))
          · exact hnb (by rw [h₂]; exact h)
        · exfalso
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h₁'
          exact cup_sides_ne hs hc hc' (h₂.symm.trans h₁')
        · exact ⟨j', by simp at hj'; omega, by simpa using h₁', by simpa using h₂'⟩

theorem getElem_idx_eq {α : Type} {l : List α} {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (h : a = b) :
    l[a] = l[b] := by subst h; rfl

/-- **A reading whose cups are read side by side around the face**, started from the last item when a cup wraps, is
made of single items and cups. -/
theorem cupBlocks_of_adjacent {C : List (RItem × RItem)} (hs : (C.flatMap fun c => [c.1.ks, c.2.ks]).Nodup)
    {N : List RItem} (hnd : (N.map RItem.ks).Nodup) (hadj : ∀ c ∈ C, CycAdj c.1.ks c.2.ks (N.map RItem.ks)) :
    CupBlocks C (WBVisitKeys.startReading C N) := by
  unfold WBVisitKeys.startReading
  cases hw : WBVisitKeys.wraps C N with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine cupBlocks_of_linear hs N hnd fun c hc _ => ?_
    obtain ⟨j, hj, h₁, h₂⟩ := hadj c hc
    simp only [List.length_map] at hj
    by_cases hjn : j + 1 < N.length
    · refine ⟨j, hjn, ?_, ?_⟩
      · simpa using h₁
      · simpa [Nat.mod_eq_of_lt hjn] using h₂
    · exfalso
      have hj' : j = N.length - 1 := by omega
      have hpos : 0 < N.length := by omega
      have : WBVisitKeys.wraps C N = true := by
        unfold WBVisitKeys.wraps
        refine List.any_eq_true.mpr ⟨c, hc, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          simp only [List.getElem_map] at h₁
          simp [← h₁, hj']
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
          simp only [List.getElem_map, List.length_map, show (j + 1) % N.length = 0 by rw [hj',
            Nat.sub_add_cancel hpos, Nat.mod_self]] at h₂
          simp [← h₂]
      rw [hw] at this; cases this
  | true =>
    simp only [↓reduceIte]
    obtain ⟨c₀, hc₀, hw₀⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw₀
    obtain ⟨hl₀, hh₀⟩ := hw₀
    have hpos : 0 < N.length := by
      rcases N with _ | _ <;> simp_all
    have hlast : (N[N.length - 1]'(by omega)).ks = c₀.1.ks := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl₀
      simpa using hl₀
    have hhead : (N[0]'hpos).ks = c₀.2.ks := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hh₀
      simpa using hh₀
    have hn2 : 2 ≤ N.length := by
      by_contra h
      have h1 : N.length = 1 := by omega
      have := cup_sides_ne hs hc₀ hc₀
      apply this
      rw [← hhead, ← hlast]
      simp [h1]
    have hrot : ∀ k (hk : k < N.length), ((N.rotate (N.length - 1))[k]'(by simp; omega)) =
        N[(k + (N.length - 1)) % N.length]'(Nat.mod_lt _ hpos) := fun k hk => by rw [List.getElem_rotate]
    have hnd' : ((N.rotate (N.length - 1)).map RItem.ks).Nodup := by
      rw [List.map_rotate]; exact List.nodup_rotate.mpr hnd
    refine cupBlocks_of_linear hs _ hnd' fun c hc _ => ?_
    obtain ⟨j, hj, h₁, h₂⟩ := hadj c hc
    simp only [List.length_map, List.getElem_map] at hj h₁ h₂
    by_cases hjn : j + 1 < N.length
    · have h₂' : (N[j + 1]'hjn).ks = c.2.ks := by
        rw [getElem_idx_eq hjn (Nat.mod_lt _ hpos)
          (show j + 1 = (j + 1) % N.length by simp [Nat.mod_eq_of_lt hjn])]
        exact h₂
      clear h₂
      have h₂ := h₂'
      have hj2 : j + 2 < N.length := by
        by_contra h
        have hjl : j + 1 = N.length - 1 := by omega
        apply cup_sides_ne hs hc hc₀
        rw [← h₂, ← hlast]; simp [hjl]
      refine ⟨j + 1, by simp; omega, ?_, ?_⟩
      · rw [hrot (j + 1) (by omega), getElem_idx_eq _ (by omega) (show (j + 1 + (N.length - 1)) % N.length = j by
          rw [show j + 1 + (N.length - 1) = j + N.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])]
        exact h₁
      · rw [hrot (j + 2) hj2, getElem_idx_eq _ hjn (show (j + 1 + 1 + (N.length - 1)) % N.length = j + 1 by
          rw [show j + 1 + 1 + (N.length - 1) = (j + 1) + N.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hjn])]
        exact h₂
    · have hj' : j = N.length - 1 := by omega
      have hcc : c = c₀ := cup_first_inj hs hc hc₀ (by rw [← h₁, ← hlast]; simp [hj'])
      subst hcc
      refine ⟨0, by simp; omega, ?_, ?_⟩
      · rw [hrot 0 hpos, getElem_idx_eq _ (by omega) (show (0 + (N.length - 1)) % N.length = N.length - 1 by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])]
        exact hlast
      · rw [hrot 1 (by omega), getElem_idx_eq _ hpos (show (0 + 1 + (N.length - 1)) % N.length = 0 by
          rw [show 0 + 1 + (N.length - 1) = N.length by omega, Nat.mod_self])]
        exact hhead

end SymPlGH.Paper.Section14Record
