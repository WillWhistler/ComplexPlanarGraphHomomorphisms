module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithContract
public import Mathlib.Data.Nat.ModEq

/-!
# Numeric Chinese remainder coordinates for fixed cyclic systems

The semantic scalar bridge for combining coprime fixed moduli uses
canonical natural residues, as do `SystemWord` and `CosetWord`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A canonical numeric representative of a pair of residues at
coprime moduli. -/
def crtResidue (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : ℕ) : ℕ :=
  Nat.chineseRemainder hcoprime left right

/-- The printed scalar has the requested left residue. -/
theorem crtResidue_mod_left
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : ℕ) :
    crtResidue m n hcoprime left right % m = left % m :=
  (Nat.chineseRemainder hcoprime left right).property.1

/-- The printed scalar has the requested right residue. -/
theorem crtResidue_mod_right
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : ℕ) :
    crtResidue m n hcoprime left right % n = right % n :=
  (Nat.chineseRemainder hcoprime left right).property.2

/-- The scalar is canonical for positive component moduli. -/
theorem crtResidue_lt
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : ℕ) (hm : 0 < m) (hn : 0 < n) :
    crtResidue m n hcoprime left right < m * n := by
  exact Nat.chineseRemainder_lt_mul hcoprime left right
    (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)

/-- Equality modulo a product of coprime moduli is exactly the
pair of modular equalities. -/
theorem mod_product_iff_mod_components
    (m n left right : ℕ) (hcoprime : m.Coprime n) :
    left % (m * n) = right % (m * n) ↔
      left % m = right % m ∧ left % n = right % n := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcoprime).symm

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
