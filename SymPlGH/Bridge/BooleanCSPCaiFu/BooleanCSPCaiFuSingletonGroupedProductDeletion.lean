module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOutsidePairDeletion

/-!
# Deleting one factor from a product of singleton unaries

The finer side of Cai–Fu's remaining incompatible-type case is a
product of singleton primitive factors on the coarse block. This
lemma gives its exact unary-contraction identity: the removed
singleton contributes one scalar, and all surviving unary factors
remain in the same physical port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The value of a tensor product of one unary factor per physical
port. -/
noncomputable def caiFuSingletonFactorProduct
    {K Port : Type} [CommMonoid K] [Fintype Port]
    (unary : Port → Fin 2 → K)
    (bits : Port → Fin 2) : K :=
  ∏ port : Port, unary port (bits port)

/-- Filling one port in a product of unaries separates exactly its
factor from the product over all surviving ports. -/
theorem caiFuSingletonFactorProduct_fillRemoved
    {K Port : Type} [Field K] [Fintype Port]
    (unary : Port → Fin 2 → K)
    (removed : Port) (state : Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuSingletonFactorProduct unary
        (caiFuFillRemovedPort removed state remaining) =
      unary removed state *
        ∏ port : {port : Port // port ≠ removed},
          unary port.val (remaining port) := by
  classical
  unfold caiFuSingletonFactorProduct
  let factor : Port → K :=
    fun port => unary port
      (caiFuFillRemovedPort removed state remaining port)
  have herase :
      (∏ port ∈ (Finset.univ.erase removed),
        factor port) * factor removed =
      ∏ port : Port, factor port := by
    exact Finset.prod_erase_mul Finset.univ factor
      (by simp)
  have hsubtype :
      (∏ port ∈ (Finset.univ.erase removed),
        factor port) =
      ∏ port : {port : Port // port ≠ removed},
        unary port.val (remaining port) := by
    calc
      (∏ port ∈ (Finset.univ.erase removed),
        factor port) =
          ∏ port : {port : Port // port ≠ removed},
            factor port.val := by
          exact Finset.prod_subtype
            (Finset.univ.erase removed)
            (by intro port; simp) factor
      _ = _ := by
        apply Finset.prod_congr rfl
        intro port _
        simp [factor, caiFuFillRemovedPort_other,
          port.property]
  change (∏ port : Port, factor port) = _
  rw [← herase, hsubtype]
  simp [factor]
  ring

end SymPlGH.Bridge
