module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityRightTrace

/-!
# An equal adjacent pair in an odd Boolean boundary word

An odd cyclic word over two states cannot alternate at every edge.
This is the combinatorial choice needed before applying the physical
right-shore `EQᶜ₂` trace to a complementary two-point face.
-/

@[expose] public section

namespace SymPlGH.Bridge

private theorem finTwo_eq_of_ne_ne
    {a b c : Fin 2} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem binaryAlternation_even
    (k : ℕ) (word : ℕ → Fin 2)
    (hstep : ∀ i < 2 * k, word i ≠ word (i + 1)) :
    word 0 = word (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hbefore : ∀ i < 2 * k, word i ≠ word (i + 1) := by
        intro i hi
        exact hstep i (by omega)
      have hfirst := hstep (2 * k) (by omega)
      have hsecond := hstep (2 * k + 1) (by omega)
      have hpair : word (2 * k) = word (2 * (k + 1)) := by
        convert finTwo_eq_of_ne_ne hfirst hsecond using 1
      exact (ih hbefore).trans hpair

/-- Either two linear neighbors agree, or the last and first ports
agree across the cyclic seam. All port positions remain explicit. -/
theorem caiFuOddBinaryCycle_equalAdjacent
    (k : ℕ) (word : Fin (2 * k + 1) → Fin 2) :
    (∃ i : Fin (2 * k),
      word ⟨i.val, by omega⟩ =
        word ⟨i.val + 1, by omega⟩) ∨
      word ⟨2 * k, by omega⟩ = word 0 := by
  by_contra h
  push Not at h
  have hlinear (i : ℕ) (hi : i < 2 * k) :
      word ⟨i, by omega⟩ ≠
        word ⟨i + 1, by omega⟩ := by
    have hindex : i < 2 * k := hi
    exact h.1 ⟨i, hindex⟩
  let widened (i : ℕ) : Fin 2 :=
    if hi : i < 2 * k + 1 then word ⟨i, hi⟩ else 0
  have hstep (i : ℕ) (hi : i < 2 * k) :
      widened i ≠ widened (i + 1) := by
    simpa only [widened, dite_eq_left (by omega : i < 2 * k + 1),
      dite_eq_left (by omega : i + 1 < 2 * k + 1)] using
        hlinear i hi
  have heq := binaryAlternation_even k widened hstep
  have hlast : word ⟨2 * k, by omega⟩ = word 0 := by
    simpa [widened] using heq.symm
  exact h.2 hlast

end SymPlGH.Bridge
