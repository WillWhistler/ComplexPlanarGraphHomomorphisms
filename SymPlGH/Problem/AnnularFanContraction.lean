module

public import SymPlGH.Problem.AnnularFanHost
public import SymPlGH.Problem.AnnularFanValue
public import SymPlGH.Problem.BoundaryGraphValue
public import SymPlGH.Problem.EqualityOccurrence

/-!
# Exact signature of the sewn weighted fan

Every shared leg is summed once. The host's private assignments
and the frame's private assignments are independent once the leg
colours are fixed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom.Boolean (Cube)
open PlanarHom PlanarHom.MultiGraph
open scoped Classical Matrix

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] {n d : ℕ}

/-- Keep each host interaction and assign one product label to
each annular edge. -/
def withHostLabels (W : E → CubeMatrix d K) (p : FanProbes K d n) :
    E ⊕ Edge n d → CubeMatrix d K :=
  Sum.elim W (edgeTable p)

private def legAssignments (n d : ℕ) : (Fin d → Fin n → Bool) ≃ (Fin n → Cube d) where
  toFun s j i := s i j
  invFun s i j := s j i
  left_inv _ := rfl
  right_inv _ := rfl

/- The three factors name the shared legs, the host interior
and the annulus sites, respectively. -/
private def assignmentEquiv (n d : ℕ) :
    (Fin n ⊕ (V ⊕ Site n d) → Cube d) ≃
      (Fin d → Fin n → Bool) × (V → Cube d) × (Site n d → Cube d) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (legAssignments n d).symm (Equiv.sumArrowEquivProdArrow _ _ _))

omit [Fintype V] in
private theorem weight_split (G : MultiGraph (Fin n ⊕ V) E)
    (W : E → CubeMatrix d K) (p : FanProbes K d n)
    (s : Fin d → Fin n → Bool) (v : V → Cube d) (z : Site n d → Cube d) :
    (∏ e, withHostLabels W p e
      (Sum.elim (legAssignments n d s) (Sum.elim v z) ((withHost G d).src e))
      (Sum.elim (legAssignments n d s) (Sum.elim v z) ((withHost G d).dst e))) =
      (∏ e, W e (Sum.elim (legAssignments n d s) v (G.src e))
        (Sum.elim (legAssignments n d s) v (G.dst e))) *
      (∏ e, edgeTable p e
        (Sum.elim (legAssignments n d s) z ((graph n d).src e))
        (Sum.elim (legAssignments n d s) z ((graph n d).dst e))) := by
  rw [Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    have place (w : Fin n ⊕ V) :
        Sum.elim (legAssignments n d s) (Sum.elim v z) (includeInside w) =
          Sum.elim (legAssignments n d s) v w := by cases w <;> rfl
    change W e (Sum.elim _ _ (includeInside (G.src e))) (Sum.elim _ _ (includeInside (G.dst e))) = _
    rw [place,place]
  · apply Finset.prod_congr rfl
    intro e _
    have place (w : Fin n ⊕ Site n d) :
        Sum.elim (legAssignments n d s) (Sum.elim v z) (includeOutside w) =
          Sum.elim (legAssignments n d s) z w := by cases w <;> rfl
    change edgeTable p e (Sum.elim _ _ (includeOutside ((graph n d).src e)))
      (Sum.elim _ _ (includeOutside ((graph n d).dst e))) = _
    rw [place,place]

end SymPlGH.IsingProbes.AnnularFan
