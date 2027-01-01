module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroPinnedProduct

/-!
# Primitive presentation of a zero-pinned signature

Pinning an old primitive block at zero splits its surviving ports
into singleton primitive blocks. The old selected factor supplies a
nonzero scalar; each selected fine block supplies one unary pin;
every unaffected factor remains unchanged. The exact quotient
product identity proves the resulting table equation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Exact primitive presentation after a zero-weight unary
contraction of a port in a non-singleton old primitive block. The
selected block splits into singleton pinned factors, and the old
selected factor's value is absorbed into the outer scalar. -/
noncomputable def CaiFuPrimitivePresentation.deletePortZero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed) :
    CaiFuPrimitivePresentation
      (caiFuDeletePortUnary table removed 0) := by
  classical
  let restricted := caiFuRestrictedPartition
    presentation.partition removed
  let selected : Quotient restricted :=
    Quotient.mk restricted ⟨survivor, hsurvivor⟩
  have hselected : caiFuRestrictedQuotientMap
      presentation.partition removed selected =
        Quotient.mk presentation.partition removed :=
    Quotient.sound hrelated
  let hpin := presentation.selectedDeletedFactor_zero_unaryProduct
    removed survivor hsurvivor hrelated selected hselected
  let pinned := Classical.choose hpin
  have hpinValue : presentation.deletedFactor
      removed 0 selected pinned ≠ 0 :=
    (Classical.choose_spec hpin).1
  have hpinProduct : ∀ bits,
      presentation.deletedFactor removed 0 selected bits =
        presentation.deletedFactor removed 0 selected pinned *
          ∏ port,
            if bits port = pinned port then (1 : K) else 0 :=
    (Classical.choose_spec hpin).2
  refine {
    partition := caiFuZeroPinnedPartition
      presentation.partition removed
    scalar := presentation.scalar *
      presentation.deletedFactor removed 0 selected pinned
    factor := caiFuZeroPinnedSplitFactor
      presentation.partition removed selected hselected
      (presentation.deletedFactor removed 0) pinned
    table_eq := ?_
    nontrivial_anchor := ?_ }
  · intro remaining
    have hcoarse : caiFuDeletePortUnary table removed 0
        remaining = presentation.scalar *
          ∏ block : Quotient restricted,
            presentation.deletedFactor removed 0 block
              (fun port => remaining port.val) := by
      rw [presentation.deletePort_tensorIdentity
        removed 0 remaining]
      rw [presentation.deletedFactor_product
        removed survivor hsurvivor hrelated
        0 remaining]
      ring
    rw [hcoarse]
    have hsplit := caiFuZeroPinnedSplitFactor_product
      presentation.partition removed selected hselected
      (presentation.deletedFactor removed 0)
      pinned hpinProduct remaining
    rw [← hsplit]
    ring
  · intro fineBlock hnontrivial
    exact presentation.zeroPinnedSplitFactor_anchor
      removed selected hselected pinned
      fineBlock hnontrivial

end SymPlGH.Bridge
