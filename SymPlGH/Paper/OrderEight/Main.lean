module

public import SymPlGH.Paper.OrderEight.TwoTerminal

/-!
# The matrix of order eight

For the symmetric Hadamard matrix `C(x, y) = i^(f(x) + f(y) + β(x, y))` on `𝔽₂³`, every gadget
with one or two terminals has nonzero entries with torsion ratios (from the values on plane
multigraphs, `Values`). `C` has finite type (`TwoTerminal`, by two-terminal torsion at every
degree), and by Theorem C its problem is in FP on plane graphs. The same holds for `C ⊗ ε` and
for the bipartite doubles of `C` and of `C ⊗ ε`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper SymPlGH.GHStatement


/-! ### Gadgets with one or two terminals -/

/-- **Torsion of two-terminal gadgets of `C`**: any two nonzero entries of the value of a plane
gadget of `C` with two terminals on its outer face have a ratio of finite order. -/
theorem orderEight_gadget_torsion_two {f : (Fin 2 → Fin 8) → GaussianRat}
    (hf : f ∈ gadgetValues orderEight 2) (x y : Fin 2 → Fin 8) (hx : f x ≠ 0) (hy : f y ≠ 0) :
    IsOfFinOrder (f x / f y) :=
  torsion_two orderEight (orderEight_rays_of_parities fourCutsEven threeCutsDivisible 2) hf x y hx hy

/-- **Torsion of one-terminal gadgets of `C`.** -/
theorem orderEight_gadget_torsion_one {f : (Fin 1 → Fin 8) → GaussianRat}
    (hf : f ∈ gadgetValues orderEight 1) (x y : Fin 1 → Fin 8) (hx : f x ≠ 0) (hy : f y ≠ 0) :
    IsOfFinOrder (f x / f y) :=
  torsion_one orderEight (orderEight_rays_of_parities fourCutsEven threeCutsDivisible 2) hf x y hx hy

/-- Torsion of two-terminal gadgets of `C ⊗ ε`. -/
theorem orderEightTwin_gadget_torsion_two {f : (Fin 2 → Fin 16) → GaussianRat}
    (hf : f ∈ gadgetValues orderEightTwin 2) (x y : Fin 2 → Fin 16) (hx : f x ≠ 0)
    (hy : f y ≠ 0) : IsOfFinOrder (f x / f y) :=
  torsion_two orderEightTwin (orderEightTwin_rays_of_parities fourCutsEven threeCutsDivisible 2)
    hf x y hx hy

/-- Torsion of one-terminal gadgets of `C ⊗ ε`. -/
theorem orderEightTwin_gadget_torsion_one {f : (Fin 1 → Fin 16) → GaussianRat}
    (hf : f ∈ gadgetValues orderEightTwin 1) (x y : Fin 1 → Fin 16) (hx : f x ≠ 0)
    (hy : f y ≠ 0) : IsOfFinOrder (f x / f y) :=
  torsion_one orderEightTwin (orderEightTwin_rays_of_parities fourCutsEven threeCutsDivisible 2)
    hf x y hx hy

/-! ### FP by Theorem C -/

/-- **`Pl-GH(C)` is in FP**, by Theorem C. -/
theorem orderEight_fp : HasPolynomialTimeAlgorithm orderEightPresentation :=
  (twinned_hadamard_dichotomy.1 8 orderEightPresentation orderEight_isTwinnedHadamard).1 orderEight_hasFiniteType

/-- `Pl-GH(C ⊗ ε)` is in FP, by Theorem C. -/
theorem orderEightTwin_fp : HasPolynomialTimeAlgorithm orderEightTwinPresentation :=
  (twinned_hadamard_dichotomy.1 16 orderEightTwinPresentation orderEightTwin_isTwinnedHadamard).1
    orderEightTwin_hasFiniteType

/-- The problem of the bipartite double of `C` is in FP, by Theorem C. -/
theorem orderEightDouble_fp : HasPolynomialTimeAlgorithm orderEightDouble :=
  (twinned_hadamard_dichotomy.2 8 8 gaussianField orderEight orderEight_isTwinnedHadamardBlock).1
    orderEight_hasFiniteTypeBlock

/-- The problem of the bipartite double of `C ⊗ ε` is in FP, by Theorem C. -/
theorem orderEightTwinDouble_fp : HasPolynomialTimeAlgorithm orderEightTwinDouble :=
  (twinned_hadamard_dichotomy.2 16 16 gaussianField orderEightTwin orderEightTwin_isTwinnedHadamardBlock).1
    orderEightTwin_hasFiniteTypeBlock

end SymPlGH.Paper.OrderEight
