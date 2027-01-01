module

public import SymPlGH.Core.MixedProbeCopyNaturality
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# COPY on the second axis of the reversed exchange

The adjoint with the two indices flipped exchanges the input
and output probe labels of each original Hermitian block.
The column projections therefore give the second COPY law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {D A : Type*} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

/-- The probe COPY of the original unitary persists on the
second axis of its inverse exchange. -/
theorem secondProbeExchange_adjoint_copyNatural
    (S : Matrix (A×D) (D×A) ℂ) (iso : Sᴴ*S=1) (coiso : S*Sᴴ=1)
    (copy : MatrixPassNatural (successiveCablePassage S S) S (coordinateCopy (C := D))ᴴ)
    (unit : ∀ u, ∑ v, passageBlock S u v = 1) :
    let T := secondProbeExchange Sᴴ
    MatrixPassNatural (successiveCablePassage T T) T (coordinateCopy (C := D))ᴴ := by
  let T := secondProbeExchange Sᴴ
  have projection := passageBlock_projection_of_copyNatural S coiso copy
  have herm (u v : D) := (projection u v).1
  have block (u v : D) : passageBlock T u v = passageBlock S v u := by
    ext a b
    exact congrFun (congrFun (herm v u) a) b
  apply (matrixPassNatural_copyProduct_iff T).mpr
  intro u v w
  simp only [block]
  exact product_eq_of_projection_sum (fun x => passageBlock S x u) (fun x => herm x u)
    (fun x => (projection x u).2) (passageBlock_columnUnit S iso herm unit u) v w

end SymPlGH.CopyPartition
