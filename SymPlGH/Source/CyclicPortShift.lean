module

public import SymPlGH.Source.Fixed.FixedPairingCurveLocal
public import Mathlib.Tactic.SplitIfs

/-!
# Move the first port of a cyclic word

The cyclic shift changes the first displayed position to zero.
It preserves oriented open intervals and hence the interleaving
test of two chords.
-/

@[expose] public section

namespace SymPlGH.Source

variable {n : ℕ}

/-- Number the same cyclic port order from the given starting port. -/
def cyclicPortShift (start : Fin n) : Equiv.Perm (Fin n) where
  toFun i := if h : start.val ≤ i.val then
    ⟨i.val - start.val, by have bound := i.isLt; omega⟩ else
    ⟨n - start.val + i.val, by have bound := start.isLt; omega⟩
  invFun i := if h : i.val < n - start.val then
    ⟨start.val + i.val,by have bound := start.isLt; omega⟩ else
    ⟨i.val - (n - start.val),by have bound := i.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    have hs := start.isLt
    split
    · rename_i noWrap
      simp only [dite_eq_left (show i.val - start.val < n - start.val by omega)]
      omega
    · rename_i wraps
      simp only [dite_eq_right (show ¬ n - start.val + i.val < n - start.val by omega)]
      omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    have hs := start.isLt
    split
    · rename_i noWrap
      simp only [dite_eq_left (show start.val ≤ start.val + i.val by omega)]
      omega
    · rename_i wraps
      simp only [dite_eq_right (show ¬ start.val ≤ i.val - (n - start.val) by omega)]
      omega

/-- The cyclic port shift subtracts the start, wrapping around. -/
theorem cyclicPortShift_val (start i : Fin n) :
    (cyclicPortShift start i).val =
      if start.val ≤ i.val then i.val - start.val else n - start.val + i.val := by
  unfold cyclicPortShift
  simp only [Equiv.coe_fn_mk]
  split <;> rfl

/-- A position strictly on the forward arc from first to last. -/
def CyclicPortBetween (first last x : Fin n) : Prop :=
  (first.val < last.val ∧ first.val < x.val ∧ x.val < last.val) ∨
    (last.val < first.val ∧ (first.val < x.val ∨ x.val < last.val))

/-- Cyclic betweenness is invariant under the port shift. -/
theorem cyclicPortBetween_shift_iff (start a b x : Fin n) :
    CyclicPortBetween (cyclicPortShift start a) (cyclicPortShift start b) (cyclicPortShift start x) ↔
      CyclicPortBetween a b x := by
  unfold CyclicPortBetween
  simp only [cyclicPortShift_val]
  have ha := a.isLt
  have hb := b.isLt
  have hx := x.isLt
  have hs := start.isLt
  split_ifs <;> omega

end SymPlGH.Source
