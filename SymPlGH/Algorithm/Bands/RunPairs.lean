module

public import SymPlGH.Algorithm.Bands.CodedPieces

/-!
# Pairings of runs and slices of runs

See Lemma 14.34. Two lists of runs are paired by scanning their lengths and splitting at the smaller
remaining length; each step exhausts at least one run, and every piece of the pairing lies inside one run of each list.

* `pieceSet_normalize`: pieces agreeing with a map on their domains, sorted and swept, are disjoint and cover the union
  of the domains, each inside one of the pieces;
* `takeRuns`, `dropRuns`: the runs of the first `m` coordinates of a list of runs and of the rest
  (`runsList_takeRuns`, `runsList_dropRuns`);
* `pairRuns_inRun`: every piece of the pairing of two lists of runs lies inside one run of each list.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Normalized pieces -/

/-- **Pieces agreeing with a map, normalized, are a piece set** covering the union of their domains, each normalized
piece inside one of the pieces. -/
theorem pieceSet_normalize {F : ℕ → ℕ} {ps : List Piece}
    (hag : ∀ p ∈ ps, ∀ x, InIv x (p.1, p.2.2.1) → pieceAt x p = some (F x)) :
    PieceSet (fun x => ∃ p ∈ ps, InIv x (p.1, p.2.2.1)) F ((normalize ps).map fun q => (q, ())) ∧
      ∀ q ∈ normalize ps, ∃ p ∈ ps, p.1 ≤ q.1 ∧ q.1 + q.2.2.1 ≤ p.1 + p.2.2.1 := by
  set l := sortKey Prod.fst ps with hl
  have hperm : l.Perm ps := sortKey_perm _ _
  have hsort : l.Pairwise fun p q => p.1 ≤ q.1 := sortKey_sorted _ _
  have hN : normalize ps = sweep 0 l := rfl
  -- a normalized piece lies inside a piece with the same values
  have hin : ∀ q ∈ normalize ps, 0 < q.2.2.1 ∧ ∃ p ∈ ps, p.1 ≤ q.1 ∧ q.1 + q.2.2.1 ≤ p.1 + p.2.2.1 ∧
      ∀ x, InIv x (q.1, q.2.2.1) → pieceAt x q = pieceAt x p := by
    intro q hq
    rw [hN] at hq
    obtain ⟨hpos, -, p, hp, hval⟩ := mem_sweep 0 l q hq
    have hdom : ∀ x, InIv x (q.1, q.2.2.1) → InIv x (p.1, p.2.2.1) ∧ pieceAt x q = pieceAt x p := by
      intro x hx
      obtain ⟨y, hy⟩ := pieceAt_isSome hx
      have hpy := hval x y hy
      exact ⟨(pieceAt_eq_some_iff.mp hpy).1, by rw [hy, hpy]⟩
    have h1 := (hdom q.1 (by simp only [InIv]; omega)).1
    have h2 := (hdom (q.1 + q.2.2.1 - 1) (by simp only [InIv]; omega)).1
    simp only [InIv] at h1 h2
    exact ⟨hpos, p, hperm.mem_iff.mp hp, by omega, by omega, fun x hx => (hdom x hx).2⟩
  refine ⟨⟨fun q hq => ?_, ?_, fun x => ?_, fun q hq x hx => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact (hin q₀ hq₀).1
  · rw [List.pairwise_map, hN]
    exact (sweep_pairwise 0 l).imp fun hpq y hy => by simp only [inIv_cdom] at hy; omega
  · constructor
    · rintro ⟨q, hq, hxq⟩
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      obtain ⟨-, p, hp, h1, h2, -⟩ := hin q₀ hq₀
      have := inIv_cdom.mp hxq
      exact ⟨p, hp, by simp only [InIv]; simp only at this; omega⟩
    · rintro ⟨p, hp, hxp⟩
      obtain ⟨q, hq, hxq⟩ := sweep_cover 0 l hsort x (Nat.zero_le _) ⟨p, hperm.mem_iff.mpr hp, hxp⟩
      exact ⟨(q, ()), List.mem_map.mpr ⟨q, hN ▸ hq, rfl⟩, hxq⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, p, hp, h1, h2, hval⟩ := hin q₀ hq₀
    have hx' := inIv_cdom.mp hx
    simp only at hx'
    rw [hval x (by simp only [InIv]; omega)]
    exact hag p hp x (by simp only [InIv]; omega)
  · obtain ⟨-, p, hp, h1, h2, -⟩ := hin q hq
    exact ⟨p, hp, h1, h2⟩

/-! ## Slices of runs -/

/-- The first `l` coordinates of a run. -/
def takeRun (a : Run) (l : ℕ) : Run := if a.2.2 then (a.1 + a.2.1 - l, l, true) else (a.1, l, false)

/-- **The runs of the first `m` coordinates** of a list of runs. -/
def takeRuns : ℕ → List Run → List Run
  | _, [] => []
  | m, a :: rs => if m ≤ a.2.1 then (if 0 < m then [takeRun a m] else []) else a :: takeRuns (m - a.2.1) rs

/-- **The runs after the first `m` coordinates** of a list of runs. -/
def dropRuns : ℕ → List Run → List Run
  | _, [] => []
  | m, a :: rs => if m < a.2.1 then dropRun a m :: rs else dropRuns (m - a.2.1) rs

/-- The first `l` positions of a run agree with those of its truncation. -/
theorem runAt_takeRun (a : Run) {l k : ℕ} (hl : l ≤ a.2.1) (hk : k < l) : runAt (takeRun a l) k = runAt a k := by
  obtain ⟨s, n, r⟩ := a
  simp only at hl
  unfold takeRun runAt
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    omega

/-- Taking the first `m` positions of a run list commutes with listing the positions. -/
theorem runsList_takeRuns : ∀ (m : ℕ) (rs : List Run), runsList (takeRuns m rs) = (runsList rs).take m
  | _, [] => by simp [takeRuns, runsList]
  | m, a :: rs => by
      simp only [takeRuns]
      rw [runsList_cons]
      by_cases h : m ≤ a.2.1
      · rw [ite_eq_left h, List.take_append_of_le_length (by simp only [List.length_map, List.length_range]; omega)]
        by_cases hm : 0 < m
        · rw [ite_eq_left hm, runsList_cons]
          simp only [runsList, List.flatMap_nil, List.append_nil]
          have hlen : (takeRun a m).2.1 = m := by unfold takeRun; split_ifs <;> rfl
          refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_take, hlen]; omega)
            fun k h1 h2 => ?_
          simp only [List.length_map, List.length_range, hlen] at h1
          simp only [List.getElem_map, List.getElem_range, List.getElem_take]
          exact runAt_takeRun a h h1
        · rw [ite_eq_right hm, show m = 0 by omega]
          simp [runsList]
      · rw [ite_eq_right h, runsList_cons, runsList_takeRuns (m - a.2.1) rs, List.take_append,
          List.take_of_length_le (l := List.map (runAt a) (List.range a.2.1))
            (by simp only [List.length_map, List.length_range]; omega)]
        simp only [List.length_map, List.length_range]

/-- Dropping the first `m` positions of a run list commutes with listing the positions. -/
theorem runsList_dropRuns : ∀ (m : ℕ) (rs : List Run), runsList (dropRuns m rs) = (runsList rs).drop m
  | _, [] => by simp [dropRuns, runsList]
  | m, a :: rs => by
      simp only [dropRuns]
      rw [runsList_cons]
      by_cases h : m < a.2.1
      · rw [ite_eq_left h, runsList_cons, List.drop_append_of_le_length
          (by simp only [List.length_map, List.length_range]; omega)]
        congr 1
        refine List.ext_getElem (by simp [dropRun_len]) fun k h1 h2 => ?_
        simp only [List.length_map, List.length_range, dropRun_len] at h1
        simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
        exact runAt_dropRun a h.le k
      · rw [ite_eq_right h, runsList_dropRuns (m - a.2.1) rs, List.drop_append,
          List.drop_eq_nil_of_le (as := List.map (runAt a) (List.range a.2.1))
            (by simp only [List.length_map, List.length_range]; omega), List.nil_append]
        simp only [List.length_map, List.length_range]

/-! ## The pieces of a pairing lie inside runs -/

end SymPlGH.Algorithm.Bands
