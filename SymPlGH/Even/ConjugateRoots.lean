module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductForwardFiniteQuery
public import SymPlGH.Core.BalancedCarrierMultiplication
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Conjugation and square roots in the coefficient field of an even datum

See Theorem 14.1. The genuine reflection of the
cyclic palette conjugates field values, and the normalising factors of the entrance (the lengths
`m^(1/2)` of the code atoms, Section 14, and the balanced copy scale `w^(1/2)` of the fine
right carrier, Section 14) are read in the field. `ConjugateRoots D` says that the coefficient field
of the framed presentation of `D` carries a conjugation compatible with complex conjugation under
its embedding, and contains `n^(1/2)` for every `n ≤ q`. The sizes that occur are the sizes of the
two root atoms of the shore banks and the fine width of the right carrier, each at most `q`
(`SplitExpectationModel.size_le_physicalCard`, `NativeCarryChart.fineWidth_le_physicalCard`); the
roots are selected from these by `FramedProductData.exists_originalBankRootCoefficients`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **Conjugation and square roots of the datum's field** (Theorem 14.1). -/
def ConjugateRoots (D : FramedProductData P R) : Prop :=
  (∃ conj : D.presentation.field.K →+* D.presentation.field.K,
    ∀ z, D.presentation.field.complexEmbedding (conj z) = star (D.presentation.field.complexEmbedding z)) ∧
  ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n

end SymPlGH.TwoSorted.FramedProductData
