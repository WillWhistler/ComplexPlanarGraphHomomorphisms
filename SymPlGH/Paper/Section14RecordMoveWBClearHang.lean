module

public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvBound

/-!
# The number of hanging trees after the clearing of a white bigon (proof of Theorem 14.10, `Clearing`)

The clearing of a vertex whose tree is in normal form hangs at most one tree for each leaf of that tree
(`clearVertex_hangCount`); a pass moves hanging trees without adding any when the stretches have distinct darts
(`passRec_hangCount`), and the relisting keeps them. So the clearing of a white bigon hangs at most the leaves of the
two trees of its vertices (`wbPassFirst_hangCount`, `wbPassLast_hangCount`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem hang_sum_append (A B : List (ℕ × List (Bool × RTree))) :
    ((A ++ B).map fun s => s.2.length).sum = (A.map fun s => s.2.length).sum + (B.map fun s => s.2.length).sum := by
  simp

/-- Appending trees to a stretch adds at most their number. -/
theorem appendStretch_hang (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree)) :
    ((appendStretch ss i more).map fun s => s.2.length).sum ≤ (ss.map fun s => s.2.length).sum + more.length := by
  unfold appendStretch
  split_ifs with h₁ h₂
  · set j := ss.findIdx (fun s => s.1 == i)
    have key : ∀ (l : List (ℕ × List (Bool × RTree))) (j : ℕ),
        ((l.modify j fun s => (s.1, s.2 ++ more)).map fun s => s.2.length).sum ≤
          (l.map fun s => s.2.length).sum + more.length := by
      intro l
      induction l with
      | nil => intro j; simp
      | cons a l ih =>
        intro j
        cases j with
        | zero => simp [List.modify]; omega
        | succ j =>
          have := ih j
          simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
          omega
    exact key ss j
  · omega
  · rw [hang_sum_append]; simp

theorem lookup_mem_nodup_wb : ∀ (l : List (ℕ × List (Bool × RTree))) (s : ℕ × List (Bool × RTree)),
    (l.map Prod.fst).Nodup → s ∈ l → l.lookup s.1 = some s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | ⟨k, b⟩ :: l, s, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hne : s.1 ≠ k := fun e => hnd.1 (e ▸ List.mem_map_of_mem h)
      have hb : (s.1 == k) = false := by simp [hne]
      simp only [List.lookup, hb]
      exact lookup_mem_nodup_wb l s hnd.2 h

theorem sum_move_le (src dst n : ℕ) : ∀ (l : List (ℕ × List (Bool × RTree))), (l.map Prod.fst).Nodup →
    (∀ s ∈ l, s.1 = src → s.2.length = n) →
    (l.map fun s => if s.1 = src then 0 else s.2.length + if s.1 = dst then n else 0).sum +
        (if src ∈ l.map Prod.fst then n else 0) ≤
      (l.map fun s => s.2.length).sum + (if dst ∈ l.map Prod.fst ∧ dst ≠ src then n else 0)
  | [], _, _ => by simp
  | a :: l, hnd, hs => by
    have hnd' : a.1 ∉ l.map Prod.fst ∧ (l.map Prod.fst).Nodup :=
      List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    have ih := sum_move_le src dst n l hnd'.2 fun s h => hs s (List.mem_cons_of_mem _ h)
    have ha := hs a List.mem_cons_self
    have hnot := hnd'.1
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases h1 : a.1 = src
    · have hsl : src ∉ l.map Prod.fst := h1 ▸ hnot
      have e1 : (src = a.1 ∨ src ∈ l.map Prod.fst) := .inl h1.symm
      rw [if_pos h1, if_pos (c := src = a.1 ∨ src ∈ l.map Prod.fst) e1]
      rw [if_neg (c := src ∈ l.map Prod.fst) hsl] at ih
      have hal := ha h1
      by_cases h4 : dst ∈ l.map Prod.fst ∧ dst ≠ src
      · rw [if_pos (c := dst ∈ l.map Prod.fst ∧ dst ≠ src) h4] at ih
        rw [if_pos (c := (dst = a.1 ∨ dst ∈ l.map Prod.fst) ∧ dst ≠ src) ⟨.inr h4.1, h4.2⟩]
        omega
      · rw [if_neg (c := dst ∈ l.map Prod.fst ∧ dst ≠ src) h4] at ih
        split_ifs <;> omega
    · rw [if_neg h1]
      have e1 : (src = a.1 ∨ src ∈ l.map Prod.fst) ↔ src ∈ l.map Prod.fst :=
        ⟨fun h => h.resolve_left fun e => h1 e.symm, .inr⟩
      by_cases h2 : a.1 = dst
      · have hdl : dst ∉ l.map Prod.fst := h2 ▸ hnot
        rw [if_pos h2]
        rw [if_neg (c := dst ∈ l.map Prod.fst ∧ dst ≠ src) (fun h => hdl h.1)] at ih
        rw [if_pos (c := (dst = a.1 ∨ dst ∈ l.map Prod.fst) ∧ dst ≠ src) ⟨.inl h2.symm, fun e => h1 (h2.trans e)⟩]
        by_cases h3 : src ∈ l.map Prod.fst
        · rw [if_pos (c := src ∈ l.map Prod.fst) h3] at ih; rw [if_pos (c := src = a.1 ∨ src ∈ l.map Prod.fst) (e1.mpr h3)]; omega
        · rw [if_neg (c := src ∈ l.map Prod.fst) h3] at ih; rw [if_neg (c := src = a.1 ∨ src ∈ l.map Prod.fst) (fun h => h3 (e1.mp h))]; omega
      · rw [if_neg h2]
        have e2 : (dst = a.1 ∨ dst ∈ l.map Prod.fst) ∧ dst ≠ src ↔ dst ∈ l.map Prod.fst ∧ dst ≠ src :=
          ⟨fun h => ⟨h.1.resolve_left fun e => h2 e.symm, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩
        by_cases h3 : src ∈ l.map Prod.fst
        · rw [if_pos (c := src ∈ l.map Prod.fst) h3] at ih; rw [if_pos (c := src = a.1 ∨ src ∈ l.map Prod.fst) (e1.mpr h3)]
          by_cases h4 : dst ∈ l.map Prod.fst ∧ dst ≠ src
          · rw [if_pos (c := dst ∈ l.map Prod.fst ∧ dst ≠ src) h4] at ih; rw [if_pos (c := (dst = a.1 ∨ dst ∈ l.map Prod.fst) ∧ dst ≠ src) (e2.mpr h4)]; omega
          · rw [if_neg (c := dst ∈ l.map Prod.fst ∧ dst ≠ src) h4] at ih; rw [if_neg (c := (dst = a.1 ∨ dst ∈ l.map Prod.fst) ∧ dst ≠ src) (fun h => h4 (e2.mp h))]; omega
        · rw [if_neg (c := src ∈ l.map Prod.fst) h3] at ih; rw [if_neg (c := src = a.1 ∨ src ∈ l.map Prod.fst) (fun h => h3 (e1.mp h))]
          by_cases h4 : dst ∈ l.map Prod.fst ∧ dst ≠ src
          · rw [if_pos (c := dst ∈ l.map Prod.fst ∧ dst ≠ src) h4] at ih; rw [if_pos (c := (dst = a.1 ∨ dst ∈ l.map Prod.fst) ∧ dst ≠ src) (e2.mpr h4)]; omega
          · rw [if_neg (c := dst ∈ l.map Prod.fst ∧ dst ≠ src) h4] at ih; rw [if_neg (c := (dst = a.1 ∨ dst ∈ l.map Prod.fst) ∧ dst ≠ src) (fun h => h4 (e2.mp h))]; omega

/-- Moving a stretch onto another adds no tree when the stretches have distinct darts. -/
theorem moveStretch_hang (ss : List (ℕ × List (Bool × RTree))) (src dst : ℕ) (hnd : (ss.map Prod.fst).Nodup) :
    ((moveStretch ss src dst).map fun s => s.2.length).sum ≤ (ss.map fun s => s.2.length).sum := by
  set S := (ss.lookup src).getD [] with hS
  have hsrc : ∀ s ∈ ss, s.1 = src → s.2.length = S.length := by
    intro s hs hss
    rw [hS, ← hss, lookup_mem_nodup_wb ss s hnd hs]; rfl
  have hk := sum_move_le src dst S.length ss hnd hsrc
  have hmap : ((ss.map fun s => (s.1, if s.1 = src then [] else s.2 ++
      if s.1 = dst then S else [])).map fun s => s.2.length) =
      ss.map fun s => if s.1 = src then 0 else s.2.length + if s.1 = dst then S.length else 0 := by
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp]
    split_ifs <;> simp
  unfold moveStretch
  rw [hang_sum_append, ← hS, hmap]
  by_cases hs : src ∈ ss.map Prod.fst
  · rw [if_pos hs] at hk
    by_cases hd : dst ∈ ss.map Prod.fst
    · rw [if_pos hd]
      by_cases hds : dst ≠ src
      · rw [if_pos ⟨hd, hds⟩] at hk; simp; omega
      · rw [if_neg (fun h => hds h.2)] at hk; simp; omega
    · rw [if_neg (c := dst ∈ ss.map Prod.fst ∧ dst ≠ src) (fun h => hd h.1)] at hk
      rw [if_neg hd]; simp; omega
  · have hn0 : S = [] := by
      rw [hS]
      cases hl : ss.lookup src with
      | none => rfl
      | some l =>
        exfalso; apply hs
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
        rw [e]; simp
    rw [if_neg hs] at hk
    rw [hn0]
    split_ifs at hk ⊢ <;> simp_all

/-- **A pass adds no hanging tree** when the stretches have distinct darts. -/
theorem passRec_hangCount (r : Record) (k : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    (r.passRec k).hangCount ≤ r.hangCount := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h]
  · unfold Record.hangCount
    rw [passRec_stretches h]
    exact moveStretch_hang _ _ _ hnd

/-- **The clearing of a vertex whose tree is in normal form hangs at most one tree for each of its leaves.** -/
theorem clearVertex_hangCount (r : Record) (x : ℕ)
    (hhub : ∀ hi : r.hubIndex x < r.vertexTrees.length, (r.vertexTrees[r.hubIndex x]'hi).2.Normal) :
    (r.clearVertex x).hangCount ≤ r.hangCount + (r.hubRec x).2.leaves := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; omega
  | some val =>
    obtain ⟨ρ, ch, gp, ws⟩ := val
    obtain ⟨hi, -, hch, -⟩ := Record.clearData_some hd
    obtain ⟨-, hst, -⟩ := Record.clearVertex_some hd
    unfold Record.hangCount
    rw [hst]
    refine (appendStretch_hang _ _ _).trans ?_
    have hrec : (r.hubRec x).2 = (r.vertexTrees[r.hubIndex x]'hi).2 := by
      simp [Record.hubRec, List.getD_eq_getElem?_getD, hi]
    have hlen : ((ch.takeWhile fun t => t.cornerNames.isEmpty).map
        fun g => (r.graph.shore.getD x false, g)).length ≤ (r.hubRec x).2.leaves := by
      rw [List.length_map]
      have htw := congrArg List.length
        (List.takeWhile_append_dropWhile (p := fun t => t.cornerNames.isEmpty) (l := ch))
      rw [List.length_append] at htw
      have hcl : ch.length = (r.hubRec x).2.leaves := by
        rw [hch, RTree.bare_length, hrec]
        have hc := rerootAt_counts r.graph r.freshKey x ρ (r.vertexTrees[r.hubIndex x]'hi).2
        rw [RTree.leaves_eq, RTree.leaves_eq (r.vertexTrees[r.hubIndex x]'hi).2, hc.2.1, hc.2.2.1, hc.2.2.2,
          (hhub hi).emptyEqs, Nat.add_zero]
      omega
    omega

section Ops

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem passAuto_hangCount (r : Record) (k i : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    (r.passAuto ops k i).hangCount ≤ r.hangCount := by
  unfold Record.passAuto
  split
  · exact passRec_hangCount r k hnd
  · exact passRec_hangCount (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))) k hnd

theorem relistAuto_hangCount (r : Record) (fi j : ℕ) : (r.relistAuto ops fi j).hangCount = r.hangCount := by
  unfold Record.relistAuto
  split <;> rfl

theorem wbPassFirst_hangCount (r : Record) (k i : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    (r.wbPassFirst ops k i).hangCount ≤ r.hangCount := by
  unfold Record.wbPassFirst
  split
  · exact le_rfl
  · exact passAuto_hangCount ops r k i hnd

theorem wbPassLast_hangCount (r : Record) (k i : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    (r.wbPassLast ops k i).hangCount ≤ r.hangCount := by
  unfold Record.wbPassLast
  split
  · split
    · exact le_rfl
    · exact (relistAuto_hangCount ops r _ _).le
  · exact passAuto_hangCount ops r k i hnd

end Ops

end SymPlGH.Paper.Section14Record
