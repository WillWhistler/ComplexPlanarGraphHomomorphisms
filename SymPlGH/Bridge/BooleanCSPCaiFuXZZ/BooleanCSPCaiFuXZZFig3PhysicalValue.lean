module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3ReplacedGraph
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCapSpectralBridge

/-!
# The literal XZZ query value as a six-count polynomial

The printed capped blocks supply all three endpoint weights used by
the doubled-polygon histogram. This file substitutes the physical
blocks into that histogram and identifies its rational evaluation
with the exact transfer sequence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open scoped BigOperators

variable {V E : Type}
    [DecidableEq (Dart E)] {G : MultiGraph V E}

/-- Each of the three state weights of the literal block equals the
matching rational transfer cap entry. -/
theorem xzzFig3SBlock_stateWeight_toRat (n : ℕ)
    (row : Fin 3) :
    (xzzTwoTerminalStateWeight (xzzFig3SBlock n) row : ℚ) =
      SymPlGH.XZZ.xzzCappedTransfer (n + 1) row := by
  have h := xzzFig3SBlock_coverCount_eq_cappedTransfer n row
  fin_cases row <;>
    simpa [xzzTwoTerminalStateWeight,
      xzzFig3CapPaperEndpoint] using h

/-- The actual substituted graph has the six-count histogram value,
with every coefficient counting a concrete doubled-polygon fibre. -/
theorem xzzFig3ReplacedGraph_coverCount_eq_histogramSum
    [Fintype E] [DecidableEq E]
    (R : RotationRows G) (s t : ℕ) :
    Nat.card {selected //
      XzzGraphCover (xzzFig3ReplacedGraph R s t) selected} =
      ∑ key ∈ Finset.univ.image (caiFuXZZHistogramKey R),
        (Finset.univ.filter
          (fun τ : Dart (E × Fin 2) → Bool =>
            caiFuXZZHistogramKey R τ = key)).card •
          caiFuXZZHistogramMonomial key
            (xzzTwoTerminalStateWeight (xzzFig3SBlock s))
            (xzzTwoTerminalStateWeight (xzzFig3SBlock t)) := by
  exact xzzCycleCrossReplacedGraph_coverCount_eq_histogramSum R
    (xzzFig3SBlock s) (xzzFig3SBlock t)
    (xzzFig3SBlock_coverCount01_eq_10 s)
    (xzzFig3SBlock_coverCount01_eq_10 t)

/-- The same physical graph value is a rational sum of the three
explicit transfer cap values for each of the cycle and cross-edge
families. -/
theorem xzzFig3ReplacedGraph_coverCount_eq_rationalHistogram
    [Fintype E] [DecidableEq E]
    (R : RotationRows G) (s t : ℕ) :
    (Nat.card {selected //
      XzzGraphCover (xzzFig3ReplacedGraph R s t) selected} : ℚ) =
      ∑ key ∈ Finset.univ.image (caiFuXZZHistogramKey R),
        (Finset.univ.filter
          (fun τ : Dart (E × Fin 2) → Bool =>
            caiFuXZZHistogramKey R τ = key)).card •
          caiFuXZZHistogramMonomial key
            (SymPlGH.XZZ.xzzCappedTransfer (s + 1))
            (SymPlGH.XZZ.xzzCappedTransfer (t + 1)) := by
  rw [xzzFig3ReplacedGraph_coverCount_eq_histogramSum]
  simp only [Nat.cast_sum, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro key _
  simp only [caiFuXZZHistogramMonomial,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
    xzzFig3SBlock_stateWeight_toRat]
  simp

end SymPlGH.Bridge
