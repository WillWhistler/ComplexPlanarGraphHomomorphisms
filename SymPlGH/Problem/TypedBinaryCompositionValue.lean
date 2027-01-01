module

public import SymPlGH.Problem.Paid.PaidReturnSeries
public import PlanarHom.ColoredGadgetReindex

/-!
# Binary compositions with private vertex weights

Private weights are indexed by the vertex as well as its colour.
Series composition uses the junction weight once. Parallel
composition retains the two independent private assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical BigOperators Matrix

variable {V W E G C K : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype G]
  [Fintype C] [Field K]

/-- The interaction of a two-terminal gadget with private vertex weights and edge table `B`,
    between terminal colours `x` and `y`. -/
def weightedBinaryInteraction (A : TwoTerminal V E) (weight : V → C → K)
    (B : Matrix C C K) (x y : C) : K :=
  ∑ a : V → C, (∏ v, weight v (a v)) *
    ∏ e, B (extend x y a (A.src e)) (extend x y a (A.dst e))

/-- Reindexing the internal vertices and edges keeps the weighted binary interaction. -/
theorem weightedBinaryInteraction_reindex (A : TwoTerminal V E) (vertex : V ≃ W)
    (edge : E ≃ G) (weight : V → C → K) (B : Matrix C C K) (x y : C) :
    weightedBinaryInteraction (A.reindexInternal vertex edge)
      (weight ∘ vertex.symm) B x y = weightedBinaryInteraction A weight B x y := by
  unfold weightedBinaryInteraction
  apply Fintype.sum_equiv (vertex.symm.arrowCongr (Equiv.refl C))
  intro a
  have portRead (z : Bool ⊕ V) :
      extend x y a ((Equiv.sumCongr (Equiv.refl Bool) vertex) z) =
        extend x y (a ∘ vertex) z := by
    rcases z with b | w
    · cases b <;> rfl
    · rfl
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv vertex.symm
    intro i
    change weight (vertex.symm i) (a i) = weight (vertex.symm i) (a (vertex (vertex.symm i)))
    rw [Equiv.apply_symm_apply]
  · apply Fintype.prod_equiv edge.symm
    intro e
    change B (extend x y a ((Equiv.sumCongr (Equiv.refl Bool) vertex) (A.src (edge.symm e))))
      (extend x y a ((Equiv.sumCongr (Equiv.refl Bool) vertex) (A.dst (edge.symm e)))) = _
    rw [portRead, portRead]
    rfl

/-- The weighted binary interaction of a parallel composition is the product of the interactions. -/
theorem weightedBinaryInteraction_parallel (A : TwoTerminal V E) (B : TwoTerminal W G)
    (u : V → C → K) (v : W → C → K) (M : Matrix C C K) (x y : C) :
    weightedBinaryInteraction (A.parallel B) (Sum.elim u v) M x y =
      weightedBinaryInteraction A u M x y * weightedBinaryInteraction B v M x y := by
  unfold weightedBinaryInteraction
  rw [sum_colorings_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    TwoTerminal.parallel, extend_parallelLeft, extend_parallelRight]
  ac_rfl

/-- The weighted binary interaction of a series composition sums over the middle colour with its
    weight. -/
theorem weightedBinaryInteraction_series (A : TwoTerminal V E) (B : TwoTerminal W G)
    (u : V → C → K) (v : W → C → K) (w : C → K) (M : Matrix C C K) (x y : C) :
    weightedBinaryInteraction (A.series B) (Sum.elim (fun _ => w) (Sum.elim u v)) M x y =
      ∑ z, w z * (weightedBinaryInteraction A u M x z * weightedBinaryInteraction B v M z y) := by
  unfold weightedBinaryInteraction
  rw [sum_colorings_sum]
  refine Finset.sum_equiv (Equiv.funUnique (PUnit : Type) C) (fun _ => by simp) (fun g _ => ?_)
  rw [sum_colorings_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [TwoTerminal.series, Fintype.prod_sum_type, Fintype.prod_unique,
    Sum.elim_inl, Sum.elim_inr, extend_seriesLeft, extend_seriesRight, Equiv.funUnique_apply]
  ac_rfl

end SymPlGH.TwoSorted
