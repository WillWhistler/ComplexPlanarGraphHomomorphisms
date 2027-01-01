module

public import SymPlGH.Problem.OneClassIsingGrid

/-! A common left class moment extracts one scalar per left vertex. -/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

/-- The product of a local scalar over the actual degrees of the left
shore, including isolated vertices. -/
def leftDegreeProduct {K : Type} [CommMonoid K] (scalar : ℕ → K) (graph : PlaneInput) : K :=
  ∏ v : Fin graph.val.leftVertices, scalar (graph.val.leftDegree v)

/-- If `s` vanishes at every degree where `t` vanishes, the left degree product of `s` vanishes
    whenever that of `t` does. -/
theorem leftDegreeProduct_zero_of {K : Type} [Field K] (s t : ℕ → K)
    (compatible : ∀ degree, t degree = 0 → s degree = 0) (graph : PlaneInput)
    (zero : leftDegreeProduct t graph = 0) : leftDegreeProduct s graph = 0 := by
  obtain ⟨v, mem, hv⟩ := Finset.prod_eq_zero_iff.mp zero
  exact Finset.prod_eq_zero mem (compatible _ hv)

/-- Quotient evaluation with normalized left weights and the original
right class moments. -/
def leftDegreeQuotientValue
    {K : Type} [CommSemiring K] {r c d : ℕ}
    (rightClass : Fin r → Fin d) (rightWeight : Fin r → K)
    (core : Fin c → Fin d → K) (left : ℕ → Fin c → K) (graph : PlaneInput) : K :=
  weightedEdgeTableValue graph.val (Classical.choose graph.property) (fun _ => core)
    (fun v => left (graph.val.leftDegree v))
    (fun v j => classMoment rightClass rightWeight j (graph.val.rightDegree v))

/-- Pull out the common scalar from the left class moment at each
vertex. The right shore stays in its original physical presentation. -/
theorem bareValue_eq_leftDegreeFactor
    {l r c d : ℕ} (P : Presentation l r)
    (leftClass : Fin l → Fin c) (rightClass : Fin r → Fin d)
    (core : Fin c → Fin d → P.field.K) (leftWeight : Fin l → P.field.K)
    (rightWeight : Fin r → P.field.K)
    (block : ∀ i j, P.block i j = phasedBlock leftClass rightClass core leftWeight rightWeight i j)
    (scalar : ℕ → P.field.K) (left : ℕ → Fin c → P.field.K)
    (moment : ∀ degree i, classMoment leftClass leftWeight i degree = scalar degree * left degree i)
    (graph : PlaneInput) :
    bareValue P graph = leftDegreeProduct scalar graph *
      leftDegreeQuotientValue rightClass rightWeight core left graph := by
  rw [bareValue_eq_classMoments P leftClass rightClass core leftWeight rightWeight block]
  unfold leftDegreeQuotientValue leftDegreeProduct weightedEdgeTableValue
  simp only [moment, Finset.prod_mul_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ac_rfl

/-- Exact recovery between two presentations with the same normalized
degree-weighted value. Division is performed only at a live
denominator. -/
theorem leftDegreeFactor_recovery
    {K : Type} [Field K] (source target common : PlaneInput → K) (s t : ℕ → K)
    (hsource : ∀ graph, source graph = leftDegreeProduct s graph * common graph)
    (htarget : ∀ graph, target graph = leftDegreeProduct t graph * common graph)
    (compatible : ∀ degree, t degree = 0 → s degree = 0) (graph : PlaneInput) :
    source graph = if leftDegreeProduct t graph = 0 then 0
      else leftDegreeProduct s graph / leftDegreeProduct t graph * target graph := by
  classical
  rw [hsource, htarget]
  by_cases live : leftDegreeProduct t graph = 0
  · rw [ite_eq_left live, leftDegreeProduct_zero_of s t compatible graph live, zero_mul]
  · rw [ite_eq_right live]
    field_simp

end SymPlGH.TwoSorted
