module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramGraph
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramDefs
public import SymPlGH.Paper.ListFacts
public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFreeAssignmentEquiv

/-!
# The parity systems of the evaluation and their solutions

The shore system written from a pinned graph code has exactly the proper shore
assignments agreeing with the pins as solutions, so its number of solutions is
the shore count of the evaluation formula. Elimination finds it as `2` to the
number of free columns.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core

theorem boolDot_ofFn : ∀ {w : ℕ} (a b : Fin w → Bool),
    boolToF2 (boolDot (List.ofFn a) (List.ofFn b)) = ∑ i, boolToF2 (a i && b i)
  | 0, _, _ => by simp
  | w + 1, a, b => by
    rw [List.ofFn_succ, List.ofFn_succ, boolDot_cons, boolToF2_xor, Fin.sum_univ_succ,
      boolDot_ofFn (fun i => a i.succ) (fun i => b i.succ)]

theorem boolDot_unitWord {w : ℕ} (f : Fin w → Bool) (i : Fin w) :
    boolToF2 (boolDot (unitWord w i) (List.ofFn f)) = boolToF2 (f i) := by
  rw [unitWord, range_map_eq_ofFn, boolDot_ofFn]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : ¬ (j : ℕ) = i := fun h => hj (Fin.ext h)
    simp [this]
  · simp

theorem boolDot_xorUnitWord {w : ℕ} (f : Fin w → Bool) (i j : Fin w) :
    boolToF2 (boolDot (xorUnitWord w i j) (List.ofFn f)) = boolToF2 (f i) + boolToF2 (f j) := by
  rw [xorUnitWord, range_map_eq_ofFn, boolDot_ofFn]
  have hsplit : ∀ k : Fin w, boolToF2 ((decide ((k : ℕ) = i) ^^ decide ((k : ℕ) = j)) && f k) =
      (if k = i then boolToF2 (f k) else 0) + (if k = j then boolToF2 (f k) else 0) := by
    intro k
    have e1 : decide ((k : ℕ) = (i : ℕ)) = decide (k = i) := by simp [Fin.val_inj]
    have e2 : decide ((k : ℕ) = (j : ℕ)) = decide (k = j) := by simp [Fin.val_inj]
    have hif : ∀ (p : Prop) [Decidable p] (x : ZMod 2), (if p then x else 0) = boolToF2
        (decide p) * x := by
      intro p _ x
      by_cases hp : p <;> simp [hp]
    rw [e1, e2, hif, hif]
    generalize decide (k = i) = b1
    generalize decide (k = j) = b2
    generalize f k = c
    revert b1 b2 c
    decide
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem bool_eq_iff_boolToF2 (a b : Bool) : a = b ↔ boolToF2 a = boolToF2 b := by
  cases a <;> cases b <;> decide

theorem zmod_add_eq_one_iff (a b : Bool) :
    boolToF2 a + boolToF2 b = boolToF2 true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

variable (source : PinnedGraphCode 64)


/-- A shore assignment satisfies the written shore system exactly when it is a
proper shore assignment agreeing with the pinned shores. -/
theorem shoreRows_satisfied_iff (hnodup : (source.pins.map Prod.fst).Nodup)
    (side : Fin source.val.1.val.variableCount → Bool) :
    (∀ row ∈ shoreRows source.val.1.val.variableCount (codeEdges source) source.val.2,
        BoolParityRow.Satisfied row (List.ofFn side)) ↔
      (codeGraph source.val.1).ProperSide side ∧
        ∀ v ∈ pinnedSet source, side v = (twistColour (pinState (by norm_num) source v)).1 := by
  have hraw := pinnedGraphCode_pins_raw source
  have hstate : ∀ s : Fin 64, (twistColour s).1 = s.val.testBit 5 := by decide
  constructor
  · intro h
    refine ⟨fun e => ?_, fun v hv => ?_⟩
    · have he := h ((xorUnitWord _ ((codeGraph source.val.1).src e).val
        ((codeGraph source.val.1).dst e).val, true)) (by
          simp only [shoreRows, List.mem_append, List.mem_map]
          left
          refine ⟨(((codeGraph source.val.1).src e).val, ((codeGraph source.val.1).dst e).val), ?_,
            rfl⟩
          simp only [codeEdges, edgesOfCode, List.map_ofFn, List.mem_ofFn]
          exact ⟨e, rfl⟩)
      unfold BoolParityRow.Satisfied at he
      rw [bool_eq_iff_boolToF2, boolDot_xorUnitWord] at he
      exact (zmod_add_eq_one_iff _ _).mp he
    · simp only [pinnedSet, List.mem_toFinset, List.mem_map] at hv
      obtain ⟨pin, hpin, rfl⟩ := hv
      have hp := h ((unitWord _ pin.1, pin.2.val.testBit 5)) (by
        simp only [shoreRows, List.mem_append, List.mem_map]
        right
        refine ⟨(pin.1.val, pin.2.val), ?_, rfl⟩
        rw [← hraw]
        exact List.mem_map_of_mem hpin)
      unfold BoolParityRow.Satisfied at hp
      rw [bool_eq_iff_boolToF2, boolDot_unitWord, ← bool_eq_iff_boolToF2] at hp
      rw [hp, pinState_of_mem _ source hnodup hpin, hstate]
  · rintro ⟨hprop, hpins⟩ row hrow
    simp only [shoreRows, List.mem_append, List.mem_map] at hrow
    rcases hrow with ⟨e, he, rfl⟩ | ⟨pin, hpin, rfl⟩
    · simp only [codeEdges, edgesOfCode, List.map_ofFn, List.mem_ofFn] at he
      obtain ⟨idx, rfl⟩ := he
      unfold BoolParityRow.Satisfied
      rw [bool_eq_iff_boolToF2]
      exact (boolDot_xorUnitWord side _ _).trans ((zmod_add_eq_one_iff _ _).mpr (hprop idx))
    · rw [← hraw] at hpin
      obtain ⟨tpin, htpin, rfl⟩ := List.mem_map.mp hpin
      unfold BoolParityRow.Satisfied
      rw [bool_eq_iff_boolToF2]
      refine (boolDot_unitWord side tpin.1).trans ?_
      have hv : tpin.1 ∈ pinnedSet source := by
        simp only [pinnedSet, List.mem_toFinset, List.mem_map]
        exact ⟨tpin, htpin, rfl⟩
      rw [hpins _ hv, pinState_of_mem _ source hnodup htpin, hstate]

/-- **The shore count is computed by elimination.** -/
theorem shoreSolutionCount_eq (hnodup : (source.pins.map Prod.fst).Nodup) :
    shoreSolutionCount source.val.1.val.variableCount (codeEdges source) source.val.2 =
      shoreCount (codeGraph source.val.1) (pinnedSet source)
        (fun v => (twistColour (pinState (by norm_num) source v)).1) := by
  classical
  set n := source.val.1.val.variableCount
  have hcount : shoreCount (codeGraph source.val.1) (pinnedSet source)
      (fun v => (twistColour (pinState (by norm_num) source v)).1) =
      ∑ side : Fin n → Bool, if ∀ row ∈ shoreRows n (codeEdges source) source.val.2,
        BoolParityRow.Satisfied row (List.ofFn side) then 1 else 0 := by
    unfold shoreCount
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun side _ => ?_
    have hiff := shoreRows_satisfied_iff source hnodup side
    by_cases hA : ∀ row ∈ shoreRows n (codeEdges source) source.val.2,
        BoolParityRow.Satisfied row (List.ofFn side)
    · rw [ite_eq_left hA, ite_eq_left (hiff.mp hA)]
    · rw [ite_eq_right hA, ite_eq_right fun h => hA (hiff.mpr h)]
  rw [hcount]
  unfold shoreSolutionCount
  cases hres : boolBasisAddRows (List.replicate n none)
      (shoreRows n (codeEdges source) source.val.2)
    with
  | none =>
    symm
    refine Finset.sum_eq_zero fun side _ => ite_eq_right fun hsat => ?_
    have hnone : boolSolveRows n (shoreRows n (codeEdges source) source.val.2) = none := by
      simp [boolSolveRows, hres]
    exact boolSolveRows_none_no_solution n _ (shoreRows_width _ _ _) hnone
      ⟨List.ofFn side, by simp, hsat⟩
  | some basis =>
    rw [boolBasisAddRows_sum_over_free n _ (shoreRows_width _ _ _) basis hres (fun _ => (1 : ℕ))]
    simp

end SymPlGH.Paper.RealHadamard
