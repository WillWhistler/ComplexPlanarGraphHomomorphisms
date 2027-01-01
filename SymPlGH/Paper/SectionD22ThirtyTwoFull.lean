module

public import SymPlGH.Paper.PrintedForms.OrderEightGadgetsPrinted

/-!
# Theorem D.22 in full

`thirtyTwo_printed_full`: for each of the thirty-two matrices `L = C₈^{ε,j,k,l}`, (a) the value of
every plane multigraph lies in `{0} ∪ {u (1 + i)^k : u⁴ = 1}`; (b) for every gadget of `L` with one
or two terminals any two nonzero entries of the value differ by a factor in `{±1, ±i}`, and the value
is torsion; (c) `L` has finite type.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open SymPlGH.Paper.OrderEightFamily

/-- **Theorem D.22 (the thirty-two matrices), in full.** Let `L = C₈^{ε,j,k,l}`. (a) For every
plane multigraph `G`, loops allowed, the value `Z_L(G)` lies in `{0} ∪ {u (1 + i)^k : u⁴ = 1}`.
(b) For every gadget of `L` with one or two terminals, any two nonzero entries of the value differ
by a factor in `{±1, ±i}`; in particular the value is torsion. (c) `L` has finite type. -/
theorem thirtyTwo_printed_full (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      IsGaussValueComplex (partitionFunction G (family e j k l))) ∧
    ((∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 1,
        (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ complexGaussUnits, f x = u * f y) ∧
          SymPlGH.HasTorsionRatios f) ∧
      (∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 2,
        (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ complexGaussUnits, f x = u * f y) ∧
          SymPlGH.HasTorsionRatios f)) ∧
    SymPlGH.Paper.FiniteType (family e j k l) :=
  ⟨(thirtyTwo_printed_core e j k l).1, theorem_50_22_b_complex e j k l, (thirtyTwo_printed_core e j k l).2.2⟩

/-- **Theorem 50.22 (the thirty-two matrices).** The printed statement: `thirtyTwo_printed_full`. -/
alias thirtyTwo_printed := thirtyTwo_printed_full

end SymPlGH.Paper.PrintedForms
