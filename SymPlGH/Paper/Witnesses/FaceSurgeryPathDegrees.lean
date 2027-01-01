module

public import SymPlGH.Paper.Witnesses.FaceSurgeryPaths

/-!
# Degrees added by the paths through the pin corners

The `j`-th pin along the face is an end of at most two new edges: the edge to
the next pin when `j` is chosen and the edge from the previous pin when `j - 1`
is chosen. When the number of marked pins is even, the number of new edges at
each pin is odd exactly at the marked pins (Section 48: at an
intermediate pin the two new edges add degree two, at each endpoint degree one).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q) (marked : Fin input.graph.vertices → Bool)

/-- The number of marked pins among the first `j + 1` pins along the face. -/
def markedUpTo (j : ℕ) : ℕ := ((List.range (j + 1)).filter fun i => marked (input.pinAt i)).length

theorem markedUpTo_zero : input.markedUpTo marked 0 = if marked (input.pinAt 0) then 1 else 0 := by
  unfold markedUpTo
  cases h : marked (input.pinAt 0) <;> simp [h]

theorem markedUpTo_succ (j : ℕ) :
    input.markedUpTo marked (j + 1) =
      input.markedUpTo marked j + if marked (input.pinAt (j + 1)) then 1 else 0 := by
  unfold markedUpTo
  rw [@List.range_succ (j + 1), List.filter_append, List.length_append]
  cases h : marked (input.pinAt (j + 1)) <;> simp [h]

theorem mem_chordList' (j : ℕ) :
    j ∈ input.chordList marked ↔ j + 1 < input.sortedPins.length ∧ input.markedUpTo marked j % 2 =
        1 :=
  input.mem_chordList marked j

/-- **The new edges at a pin have the parity of its mark.** -/
theorem chordCount_mod_two
    (heven : ((List.range input.sortedPins.length).filter fun i => marked (input.pinAt i)).length %
        2 = 0)
    (j : ℕ) (hj : j < input.sortedPins.length) :
    ((if j ∈ input.chordList marked then 1 else 0) +
        (if 0 < j ∧ j - 1 ∈ input.chordList marked then 1 else 0)) % 2 =
      if marked (input.pinAt j) then 1 else 0 := by
  have htot : input.markedUpTo marked (input.sortedPins.length - 1) % 2 = 0 := by
    unfold markedUpTo
    rw [show input.sortedPins.length - 1 + 1 = input.sortedPins.length by omega]
    exact heven
  have e1 : (if j ∈ input.chordList marked then 1 else 0) =
      (if j + 1 < input.sortedPins.length ∧ input.markedUpTo marked j % 2 = 1 then 1 else 0) := by
    by_cases h : j ∈ input.chordList marked
    · rw [ite_eq_left h, ite_eq_left ((input.mem_chordList' marked j).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((input.mem_chordList' marked j).mpr h'))]
  rw [e1]
  rcases j with _ | j
  · have h0 := input.markedUpTo_zero marked
    rw [ite_eq_right (c := 0 < 0 ∧ 0 - 1 ∈ input.chordList marked)
        (fun h => absurd h.1 (lt_irrefl 0))]
    by_cases hk : 0 + 1 < input.sortedPins.length
    · cases hm : marked (input.pinAt 0) <;> simp only [hm, Bool.false_eq_true, ite_true, ite_false]
          at h0 ⊢ <;>
        split_ifs <;> omega
    · rw [show input.sortedPins.length - 1 = 0 by omega] at htot
      cases hm : marked (input.pinAt 0) <;> simp only [hm, Bool.false_eq_true, ite_true, ite_false]
          at h0 ⊢ <;>
        split_ifs <;> omega
  · have h1 := input.markedUpTo_succ marked j
    have e2 : (if 0 < j + 1 ∧ j + 1 - 1 ∈ input.chordList marked then 1 else 0) =
        (if input.markedUpTo marked j % 2 = 1 then 1 else 0) := by
      rw [Nat.add_sub_cancel]
      by_cases h : j ∈ input.chordList marked
      · rw [ite_eq_left ⟨Nat.succ_pos _, h⟩, ite_eq_left ((input.mem_chordList' marked j).mp h).2]
      · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right
            (fun h' => h ((input.mem_chordList' marked j).mpr ⟨hj, h'⟩))]
    rw [e2]
    by_cases hk : j + 1 + 1 < input.sortedPins.length
    · cases hm : marked (input.pinAt (j + 1)) <;>
        simp only [hm, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero] at h1 ⊢ <;>
            split_ifs <;> omega
    · rw [show input.sortedPins.length - 1 = j + 1 by omega] at htot
      cases hm : marked (input.pinAt (j + 1)) <;>
        simp only [hm, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero] at h1 ⊢ <;>
            split_ifs <;> omega

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
