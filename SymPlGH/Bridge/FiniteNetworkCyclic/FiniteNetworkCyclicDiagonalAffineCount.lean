module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithKernelCount

/-!
# Affine diagonal fibres have the kernel count

A consistent Smith diagonal may have nonzero right-hand sides after
row operations. Translation by one solution identifies its complete
solution fibre with the homogeneous diagonal kernel. This permits the
same source-paid scalar-kernel product to count any consistent
diagonal system without proving that its targets remain zero.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- Translate a consistent diagonal solution fibre to its kernel. -/
def diagonalAffineFiberEquivKernel
    (modulus count : ℕ) [NeZero modulus]
    (diagonal : Fin count → ℕ)
    (target solution : Fin count → ZMod modulus)
    (hsolution : ∀ i,
      (diagonal i : ZMod modulus) * solution i = target i) :
    {coordinates : Fin count → ZMod modulus //
      ∀ i, (diagonal i : ZMod modulus) *
        coordinates i = target i} ≃
    {coordinates : Fin count → ZMod modulus //
      ∀ i, (diagonal i : ZMod modulus) *
        coordinates i = 0} where
  toFun coordinates :=
    ⟨fun i => coordinates.val i - solution i, by
      intro i
      rw [mul_sub, coordinates.property i, hsolution i,
        sub_self]⟩
  invFun coordinates :=
    ⟨fun i => coordinates.val i + solution i, by
      intro i
      rw [mul_add, coordinates.property i, hsolution i,
        zero_add]⟩
  left_inv := by
    intro coordinates
    apply Subtype.ext
    funext i
    simp
  right_inv := by
    intro coordinates
    apply Subtype.ext
    funext i
    simp

/-- The fixed-modulus scalar-kernel product counts the complete
affine fibre of a consistent diagonal system. -/
theorem diagonalKernelCountProgram_affine_exact
    (modulus count : ℕ) [NeZero modulus]
    (diagonal : Fin count → ℕ)
    (hcanonical : ∀ i, diagonal i < modulus)
    (target solution : Fin count → ZMod modulus)
    (hsolution : ∀ i,
      (diagonal i : ZMod modulus) * solution i = target i) :
    (diagonalKernelCountProgram modulus).run
      (List.ofFn diagonal) =
    Fintype.card
      {coordinates : Fin count → ZMod modulus //
        ∀ i, (diagonal i : ZMod modulus) *
          coordinates i = target i} := by
  rw [diagonalKernelCountProgram_ofFn_exact
    modulus count diagonal hcanonical]
  exact (Fintype.card_congr
    (diagonalAffineFiberEquivKernel modulus count diagonal
      target solution hsolution)).symm

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
