module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryInducedPalette
public import SymPlGH.Problem.PinnedTwinMoments
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge
public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedGaugeValue

/-!
# Contracting a closed two-primary host

After integrating the actual attachments at each host vertex, the
edge gauge can be collected by incidence degree. Every discarded
colour runs over a class of the same size. The reference phase then
returns to the edges of the retained palette.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open scoped BigOperators Classical

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- Transport a constant field over the discarded colours. -/
theorem sum_retained_fibre {K : Type} [Field K]
    (number : Fin q ≃ Fin m × Fin n) (table : Fin n → K) (x : Fin n) :
    (∑ i : Fin q, if (number i).2 = x then table (number i).2 else 0) = (m : K) * table x := by
  rw [← number.symm.sum_comp (fun i => if (number i).2 = x then table (number i).2 else 0)]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Fin.sum_const,nsmul_eq_mul]

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
