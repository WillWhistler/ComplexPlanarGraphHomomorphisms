module

public import SymPlGH.Problem.ZeroOneBasicBlock
public import PlanarHom.MainDichotomiesClosed

/-!
# The tractable half of the zero-one dichotomy

A symmetric matrix of zeros and ones whose support blocks are each an isolated
colour, a block all of whose entries are one, or the bipartite double of a
rectangular all-ones matrix, has a planar homomorphism problem in FP. This is
the special case of the nonnegative planar dichotomy (`theorem11`) in which
every allowed block has an empty Ising factor and unit amplitudes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.ZeroOneBasicStructure
open PlanarHom.AlgebraicProductInterpolation

/-- Tractable half of the zero-one planar dichotomy (Liu and Meng,
Proposition 5.1). Let `Y = L.matrices 0` be a symmetric matrix of zeros and
ones, with unit vertex weights. If on every connected component of its support
graph the restriction of `Y` is the one-colour zero matrix, a matrix all of
whose entries are `1`, or a complete bipartite matrix with both shores
nonempty, then the planar homomorphism problem of `Y` is in FP. -/
theorem zeroOne_basicBlocks_inFP {q : ℕ} (L : RealLanguage q 1 0)
    (hunit : ∀ i, L.weights i = 1)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (h01 : ∀ i j, L.matrices 0 i j = 0 ∨ L.matrices 0 i j = 1)
    (hbasic : ∀ c :
      (PlanarHom.RootedRestriction.colorSupport (L.matrices 0) hs).ConnectedComponent,
      BasicZeroOneComponent (fun i j : c.supp => L.matrices 0 i.val j.val)) :
    L.problem.InFP := by
  have hnn : ∀ i j, 0 ≤ L.matrices 0 i j := by
    intro i j
    rcases h01 i j with h | h <;> rw [h]
    exact zero_le_one
  exact (PlanarHom.MainDichotomyScope.theorem11 L hunit hs hnn).1
    (nonnegativeClass_of_basicZeroOne_support (L.matrices 0) hs hbasic)

end SymPlGH.GHStatement
