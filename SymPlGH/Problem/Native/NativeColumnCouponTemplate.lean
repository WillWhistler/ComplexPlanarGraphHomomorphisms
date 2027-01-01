module

public import SymPlGH.Problem.Native.NativeColumnSectorFiniteQuery
public import SymPlGH.Problem.Source.SourceTypedGadgetBatch
public import PlanarHom.EdgeSubstitutionReduction
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# Printing neutral column coupons with one physical edge label

The fixed template directs every cross edge from the row shore to
the column shore. Its edge directions do not change its drawing.
Private row colours and both column terminals are enforced by
incident cross edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open unitInterval
open scoped Classical BigOperators Matrix

private theorem reverseWhere_support {V E : Type} {G : MultiGraph V E}
    (d : PlaneDrawing G) (flip : E → Bool) :
    (d.reverseWhere flip).support = d.support := by
  have ranges (e : E) : Set.range ((d.reverseWhere flip).curve e) = Set.range (d.curve e) := by
    cases h : flip e
    · have equal : (d.reverseWhere flip).curve e = d.curve e := by
        unfold PlaneDrawing.reverseWhere
        dsimp only
        rw [h]
        rfl
      rw [equal]
    · have equal : ((d.reverseWhere flip).curve e : I → Plane) =
          (d.curve e : I → Plane) ∘ unitInterval.symm := by
        unfold PlaneDrawing.reverseWhere
        dsimp only
        rw [h]
        rfl
      rw [equal, unitInterval.symm_bijective.surjective.range_comp _]
  simp only [PlaneDrawing.support, ranges]
  rfl

private theorem reverseWhere_planarEdgeGadget {X E : Type} {G : TwoTerminal X E}
    (plane : PlanarEdgeGadget G) (flip : E → Bool) :
    PlanarEdgeGadget (G.reverseWhere flip) := by
  obtain ⟨d, actual⟩ := plane
  refine ⟨d.reverseWhere flip, ?_⟩
  unfold PlaneDrawing.OuterCofacial at actual ⊢
  rw [reverseWhere_support]
  exact actual

variable {X E L R K : Type} [Fintype X] [Fintype E]
  [Fintype L] [Fintype R] [CommSemiring K]
  {G : TwoTerminal X E} {a b : Bool}

section Powered

variable {q r : ℕ} (P : Presentation r q) (R : ResiduePalette P)
  (power period : ℕ) (periodPositive : 0 < period)
  (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)

end Powered

section PoweredQuery

variable {q r : ℕ} (P : Presentation r q) (R : ResiduePalette P)
  (power period : ℕ) (periodPositive : 0 < period)
  (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)

end PoweredQuery

end SymPlGH.TwoSorted.NativeColumnCoupon
