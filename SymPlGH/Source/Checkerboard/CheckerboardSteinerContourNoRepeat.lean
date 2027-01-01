module

public import SymPlGH.Source.Checkerboard.CheckerboardForestContourOrbits
public import SymPlGH.Source.NamedSteinerEdgeMarks
public import SymPlGH.Source.Permutation.PermutationFirstReturnPendantCycle

/-!
# A marked contour gap uses each kept tree edge at most once

The two subtrees beyond a kept edge both have a terminal. Crossing
that edge in both directions in one gap would visit the terminal of
the intervening subtree before the gap could finish.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation

variable {source : MapCode} (well : source.WellFormed)

private theorem contour_no_two_directions {A : Type*} [Finite A] [DecidableEq A]
    {p : Perm A} {start a b mark : A} {first last : ℕ}
    (separate : ¬p.SameCycle a b) (markedSide : p.SameCycle b mark) (notMate : mark ≠ b)
    (ordered : first < last)
    (entry : ((p * swap a b) ^ first) start = a)
    (exit : ((p * swap a b) ^ last) start = b) :
    ∃ step : ℕ, first < step ∧ step < last ∧ ((p * swap a b) ^ step) start = mark := by
  let joined := p * swap a b
  obtain ⟨visit,positive,nearby,notExited⟩ := rightSwap_visits_before_mate separate markedSide notMate
  have delta : (joined ^ (last - first)) a = b := by
    rw [← entry,← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel ordered.le]
    exact exit
  have later : visit < last - first := by
    by_contra! early
    exact notExited (last-first) (by omega) early delta
  refine ⟨visit + first,by omega,by omega,?_⟩
  rw [pow_add,Equiv.Perm.mul_apply,entry]
  exact nearby

/-- The first-return segment on the kept Steiner forest never
crosses the same original edge at two different indices.
The marking uses the original dart addresses of the terminals. -/
theorem checkerboardSteinerContour_crossing_injective {D : Type*}
    (p : Perm (Fin source.dartCount)) (full : Set source.CanonicalEdgeDart)
    (origin : D → Fin source.dartCount)
    (forest : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) full)
    (connects : ∀ a b, NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
      full ⟦origin a⟧ ⟦origin b⟧)
    (fresh : ∀ d, source.checkerboardEdgeName well (origin d) ∉ full)
    (d : D) (length : ℕ)
    (skip :
      let used := namedSteinerEdges (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
        full (Set.range (fun i => (⟦origin i⟧ : OrbitQuotient p)))
      ∀ n : ℕ, 0 < n → n < length → ∀ e, ((p * checkerboardForestDartSwap well used) ^ n) (origin d) ≠ origin e) :
    let used := namedSteinerEdges (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
      full (Set.range (fun i => (⟦origin i⟧ : OrbitQuotient p)))
    let addr (n : ℕ) := ((p * checkerboardForestDartSwap well used) ^ n) (origin d)
    Set.InjOn (fun n => source.checkerboardEdgeName well (addr n))
      {n | n < length ∧ source.checkerboardEdgeName well (addr n) ∈ used} := by
  classical
  let _ : Finite source.CanonicalEdgeDart := inferInstanceAs (Finite {x : Fin source.dartCount // x < source.pairing x})
  let terminals := Set.range (fun i => (⟦origin i⟧ : OrbitQuotient p))
  let used := namedSteinerEdges (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) full terminals
  let q := p * checkerboardForestDartSwap well used
  let addr (k : ℕ) := (q ^ k) (origin d)
  have usedSubset : used ⊆ full := namedSteinerEdges_subset _ _ _ _
  have reaches (a : OrbitQuotient p) (aMark : a ∈ terminals)
      (b : OrbitQuotient p) (bMark : b ∈ terminals) :
      NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) full a b := by
    obtain ⟨a,rfl⟩ := aMark
    obtain ⟨b,rfl⟩ := bMark
    exact connects a b
  have noRepeat (i j : ℕ) (ordered : i < j) (finish : j < length)
      (sameName : source.checkerboardEdgeName well (addr i) = source.checkerboardEdgeName well (addr j))
      (kept : source.checkerboardEdgeName well (addr j) ∈ used) : False := by
    rcases (source.checkerboardEdgeName_eq_iff_samePhysicalEdge well (addr i) (addr j)).mp sameName with same | other
    · apply skip (j-i) (by omega) (by omega) d
      apply (q ^ i).injective
      rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le ordered.le]
      exact same.symm
    · let e := source.checkerboardEdgeName well (addr j)
      let earlier := used \ {e}
      let t := p * checkerboardForestDartSwap well earlier
      let a := addr i
      let b := addr j
      have nameB : source.checkerboardEdgeName well b = e := rfl
      have retain : insert e earlier = used := by rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem kept]
      have new : e ∉ earlier := fun live => live.2 rfl
      have swipes : q = t * swap a b := by
        change p * checkerboardForestDartSwap well used =
          (p * checkerboardForestDartSwap well earlier) * swap a b
        rw [← retain,← nameB,checkerboardForestDartSwap_insert well earlier b (nameB.symm ▸ new),mul_assoc,← other]
      have without (x y : Fin source.dartCount) :=
        checkerboardForestDartSwap_sameCycle_iff well p earlier
          (forest.mono (Set.sdiff_subset.trans usedSubset)) x y
      have endpoints := source.checkerboardEdgeName_ends p well b
      have apart : ¬t.SameCycle a b := by
        intro joined
        have walk := namedEdgeConnected_mono _ _
          (Set.sdiff_subset_sdiff_left usedSubset) _ _ ((without a b).mp joined)
        apply forest e (usedSubset kept)
        rcases endpoints with ⟨left,right⟩ | ⟨left,right⟩
        · rw [left,right,← other]
          exact EqvGen.symm _ _ walk
        · rw [left,right,← other]
          exact walk
      have both := namedSteinerEdges_marks_on_both_sides (source.checkerboardEdgeSource p)
        (source.checkerboardEdgeTarget p) forest reaches kept
      have hasMark : ∃ z : D, t.SameCycle b (origin z) := by
        rcases endpoints with ⟨left,right⟩ | ⟨left,right⟩
        · obtain ⟨_,⟨z,rfl⟩,seen⟩ := both.1
          rw [nameB,left] at seen
          exact ⟨z,(without b _).mpr seen⟩
        · obtain ⟨_,⟨z,rfl⟩,seen⟩ := both.2
          rw [nameB,right] at seen
          exact ⟨z,(without b _).mpr seen⟩
      obtain ⟨z,marked⟩ := hasMark
      have notMate : origin z ≠ b := fun same => fresh z (same.symm ▸ usedSubset kept)
      obtain ⟨step,positive,early,hit⟩ := contour_no_two_directions apart marked notMate ordered
        (by rw [← swipes] : ((t * swap a b) ^ i) (origin d) = a)
        (by rw [← swipes] : ((t * swap a b) ^ j) (origin d) = b)
      rw [← swipes] at hit
      exact skip step (by omega) (early.trans finish) z hit
  dsimp only
  intro i iCross j jCross same
  by_contra unequal
  rcases lt_or_gt_of_ne unequal with before | after
  · exact noRepeat i j before jCross.1 same jCross.2
  · exact noRepeat j i after iCross.1 same.symm iCross.2

end SymPlGH.Source.MapCode
