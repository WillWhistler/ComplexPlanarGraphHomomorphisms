module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTResidue
public import SymPlGH.Complexity.Structured.Finite

/-!
# Fixed coprime-modulus scalar merge table

The CRT choice is compiled once for two fixed positive coprime
moduli. Its physical input and output are finite canonical residues.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev F_finiteNetworkCyclicCRTScalarLookup (modulus : ℕ) := finBitEncoding modulus
abbrev FiniteNetworkCyclicCRTScalarLookup.Pair (m n : ℕ) := prodBitEncoding (F_finiteNetworkCyclicCRTScalarLookup m) (F_finiteNetworkCyclicCRTScalarLookup n)
open FiniteNetworkCyclicCRTScalarLookup

/-- Canonical combined residue for two finite component residues. -/
def crtScalar (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (left : Fin m) (right : Fin n) : Fin (m * n) :=
  ⟨crtResidue m n hcoprime left.val right.val,
    crtResidue_lt m n hcoprime left.val right.val hm hn⟩

/-- The Chinese remainder scalar reduces modulo `m` to the left residue. -/
@[simp] theorem crtScalar_mod_left
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (left : Fin m) (right : Fin n) :
    (crtScalar m n hcoprime hm hn left right).val % m =
      left.val := by
  rw [crtScalar, crtResidue_mod_left,
    Nat.mod_eq_of_lt left.isLt]

/-- The Chinese remainder scalar reduces modulo `n` to the right residue. -/
@[simp] theorem crtScalar_mod_right
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (left : Fin m) (right : Fin n) :
    (crtScalar m n hcoprime hm hn left right).val % n =
      right.val := by
  rw [crtScalar, crtResidue_mod_right,
    Nat.mod_eq_of_lt right.isLt]

/-- A standard-TM2 finite lookup for the fixed CRT merge. -/
noncomputable def crtScalarProgram
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n) :
    Program (Fin m × Fin n) (Fin (m * n))
      (Pair m n) (F_finiteNetworkCyclicCRTScalarLookup (m * n)) :=
  ofFiniteDomain (Pair m n) (F_finiteNetworkCyclicCRTScalarLookup (m * n))
    (fun pair => crtScalar m n hcoprime hm hn pair.1 pair.2)

/-- The scalar program computes the Chinese remainder scalar. -/
@[simp] theorem crtScalarProgram_run
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (left : Fin m) (right : Fin n) :
    (crtScalarProgram m n hcoprime hm hn).run
      (left, right) = crtScalar m n hcoprime hm hn left right :=
  rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
