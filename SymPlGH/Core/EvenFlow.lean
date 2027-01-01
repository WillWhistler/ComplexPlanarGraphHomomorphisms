module

public import SymPlGH.Statement.Defs
public import SymPlGH.Core.F2MaskExtension

/-!
# Even parity flows on a bipartite code

The parity bits of any nonzero term of an even-tensor Holant
contraction satisfy one binary conservation equation at each vertex.
This module packages those equations as a linear subspace of edge bits.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Statement

/-- Sum of binary edge values in a row's ordered port list. Repeated
ports count with multiplicity, as in the tensor coefficient. -/
def rowParitySum {e : ℕ} (row : Row e)
    (bits : Fin e → ZMod 2) : ZMod 2 :=
  ∑ i : Fin row.ports.length, bits (row.ports.get i)

/-- Edge bits with even total parity at every vertex on both shores. -/
def evenEdgeFlows (code : RawCode) :
    Submodule (ZMod 2) (Fin code.edgeCount → ZMod 2) where
  carrier := {bits |
    (∀ row ∈ code.left, rowParitySum row bits = 0) ∧
      (∀ row ∈ code.right, rowParitySum row bits = 0)}
  zero_mem' := by
    constructor <;> intro row hrow <;>
      simp [rowParitySum]
  add_mem' := by
    intro first second hfirst hsecond
    constructor
    · intro row hrow
      simp only [rowParitySum, Pi.add_apply,
        Finset.sum_add_distrib]
      have hf := hfirst.1 row hrow
      have hg := hsecond.1 row hrow
      simp only [rowParitySum] at hf hg
      rw [hf, hg]
      simp
    · intro row hrow
      simp only [rowParitySum, Pi.add_apply,
        Finset.sum_add_distrib]
      have hf := hfirst.2 row hrow
      have hg := hsecond.2 row hrow
      simp only [rowParitySum] at hf hg
      rw [hf, hg]
      simp
  smul_mem' := by
    intro scalar bits hbits
    constructor
    · intro row hrow
      simp only [rowParitySum, Pi.smul_apply]
      rw [← Finset.smul_sum]
      have h := hbits.1 row hrow
      simp only [rowParitySum] at h
      rw [h]
      simp
    · intro row hrow
      simp only [rowParitySum, Pi.smul_apply]
      rw [← Finset.smul_sum]
      have h := hbits.2 row hrow
      simp only [rowParitySum] at h
      rw [h]
      simp

end SymPlGH.Core
