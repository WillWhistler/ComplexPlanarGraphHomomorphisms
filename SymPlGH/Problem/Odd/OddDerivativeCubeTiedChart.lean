module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedTensor
public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedSupport

/-!
# Actual retained-colour ties in the mixed-factor chart

The tie bundles use the source block before projection. After
summing the physical centres, they identify only the projected
colour. The old face tables still see the original physical colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Face Corner Axis)
open SymPlGH.TwoSorted.ProductPendant
open scoped BigOperators Classical

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The two new physical centres carry the mirrored Gram path at a
right-shore tie. -/
theorem centre_pair_read
    (root : ∀ i j, P.block i j ^ D.period.fullPeriod = 1) (y : Corner → Fin q) (t : Tie) :
    (∏ p : Fin 2, centreTable P D.period.fullPeriod D.tieCount y t p) =
      scaledEqualityConnector ((q : P.field.K)^2)
        (D.retained true (y (ends t 0))) (D.retained true (y (ends t 1))) := by
  let period := D.period.fullPeriod
  let count := D.tieCount
  let S := shoreBlock P.block true
  let i := y (ends t 0)
  let j := y (ends t 1)
  have forward : centreTable P period count y t 0 = bundledPathTable S count (period-count) i j := by
    simp [centreTable,Fin.prod_univ_two,tieCopies,bundledPathTable,shoreBlock,Function.swap,i,j,S]
  have reverse : centreTable P period count y t 1 = bundledPathTable S count (period-count) j i := by
    simp [centreTable,Fin.prod_univ_two,tieCopies,bundledPathTable,shoreBlock,Function.swap,i,j,S,mul_comm]
  rw [Fin.prod_univ_two,forward,reverse]
  exact D.doubledTie_read root true i j

private theorem prod_tieIndicators (y : Corner → Fin q) :
    (∏ t : Tie, scaledEqualityConnector ((q : P.field.K)^2)
        (D.retained true (y (ends t 0))) (D.retained true (y (ends t 1)))) =
      if TiedCorners (D.retained true ∘ y) then ((q : P.field.K)^2)^5 else 0 := by
  by_cases live : TiedCorners (D.retained true ∘ y)
  · have reads (t : Tie) : D.retained true (y (ends t 0)) = D.retained true (y (ends t 1)) := live t
    simp [scaledEqualityConnector,reads,live]
  · unfold TiedCorners at live
    push Not at live
    obtain ⟨t,miss⟩ := live
    have notTied : ¬ TiedCorners (D.retained true ∘ y) := fun h => miss (h t)
    rw [ite_eq_right notTied]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right miss)

/-- Five actual neutral ties cut the corner sums down to one
retained colour and multiply them by the common exact scalar. -/
theorem tensor_eq_sum_retainedTies
    (root : ∀ i j, P.block i j ^ D.period.fullPeriod = 1)
    (mark : Axis → ℕ) (markBounds : ∀ a, mark a ≤ D.period.fullPeriod)
    (pos neg : List (Fin P.rightFields.length))
    (posLaw : (pos.map R.right_grade).sum ≡ ∑ a : Axis, mark a [MOD R.rightOrder])
    (negLaw : (neg.map R.right_grade).sum ≡ ∑ a : Axis, (D.period.fullPeriod-mark a) [MOD R.rightOrder])
    (colour : Fin 2 → Fin q) :
    (residueGadget D.period.fullPeriod mark D.tieCount R markBounds D.tieCount_lt.le
      (D.orderDivides false) (D.orderDivides true) pos neg posLaw negLaw).tensor
      (fun i => .inr (colour i)) =
      ((q : P.field.K)^2)^5 * ∑ y : Corner → Fin q, if TiedCorners (D.retained true ∘ y) then
        (∏ v : Face, DerivativeCube.faceTable P D.period.fullPeriod mark v y) *
        ∏ c : Corner, pinnedMarkWeight P.rightFields.get
          (DerivativeCube.cornerMarks pos neg c) (DerivativeCube.pinCorners colour c) (y c)
      else 0 := by
  refine (tensor_eq_sum_centres D.period.fullPeriod mark D.tieCount R markBounds D.tieCount_lt.le
    (D.orderDivides false) (D.orderDivides true) pos neg posLaw negLaw colour).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [centre_pair_read D root y]
  rw [prod_tieIndicators D y]
  by_cases tied : TiedCorners (D.retained true ∘ y)
  · simp only [ite_eq_left tied]
    ring
  · simp only [ite_eq_right tied,mul_zero,zero_mul]

end SymPlGH.TwoSorted.DerivativeCube.Tied
