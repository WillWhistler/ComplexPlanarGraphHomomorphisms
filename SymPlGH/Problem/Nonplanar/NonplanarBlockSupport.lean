module

public import SymPlGH.Problem.Nonplanar.NonplanarMultiSum
public import SymPlGH.Problem.Nonplanar.NonplanarSupport
public import SymPlGH.Problem.Nonplanar.NonplanarGram
public import SymPlGH.Core.StrongRectangular

/-!
# Support intersections across a block of suffix variables

Two reindexed copies of one nonplanar function share a suffix block.
Taking the common root exponent, multiplying, and summing that block
produces an actual gadget whose values are scaled intersection counts
of the two suffix supports.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

variable {d front suffix : ℕ}

/-- Select the first front block and the shared suffix from an
assignment ordered as `(left front, right front, suffix)`. -/
def nonplanarBlockLeftIndex :
    Fin (front + suffix) → Fin ((front + front) + suffix) :=
  Fin.addCases
    (fun i : Fin front =>
      Fin.castAdd suffix (Fin.castAdd front i))
    (fun i : Fin suffix => Fin.natAdd (front + front) i)

/-- Select the second front block and the shared suffix. -/
def nonplanarBlockRightIndex :
    Fin (front + suffix) → Fin ((front + front) + suffix) :=
  Fin.addCases
    (fun i : Fin front =>
      Fin.castAdd suffix (Fin.natAdd front i))
    (fun i : Fin suffix => Fin.natAdd (front + front) i)

/-- Reindexing an appended triple along the left block index keeps the first block and the suffix. -/
theorem nonplanarBlockLeftIndex_append
    (x y : Fin front → Fin d)
    (u : Fin suffix → Fin d) :
    (Fin.append (Fin.append x y) u) ∘
      nonplanarBlockLeftIndex = Fin.append x u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [nonplanarBlockLeftIndex]
  · simp [nonplanarBlockLeftIndex]

/-- Reindexing an appended triple along the right block index keeps the second block and the
    suffix. -/
theorem nonplanarBlockRightIndex_append
    (x y : Fin front → Fin d)
    (u : Fin suffix → Fin d) :
    (Fin.append (Fin.append x y) u) ∘
      nonplanarBlockRightIndex = Fin.append y u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [nonplanarBlockRightIndex] using
      (Fin.append_right x y j)
  · simp [nonplanarBlockRightIndex]

/-- Complete suffix assignments on which a fixed front row of `f`
does not vanish. -/
noncomputable def nonplanarBlockRowSupport
    {K : Type*} [Field K]
    (f : (Fin (front + suffix) → Fin d) → K)
    (x : Fin front → Fin d) :
    Finset (Fin suffix → Fin d) :=
  Finset.univ.filter (fun u => f (Fin.append x u) ≠ 0)

/-- Cardinality of the common suffix support of two front rows. -/
noncomputable def nonplanarBlockRowOverlap
    {K : Type*} [Field K]
    (f : (Fin (front + suffix) → Fin d) → K)
    (x y : Fin front → Fin d) : ℕ :=
  (nonplanarBlockRowSupport f x ∩
    nonplanarBlockRowSupport f y).card

/-- The actual powered two-row kernel after summing its shared suffix. -/
noncomputable def nonplanarBlockSupportKernel
    (P : Statement.Presentation d)
    (f : (Fin (front + suffix) → Fin d) → P.K) :
    (Fin (front + front) → Fin d) → P.K :=
  nonplanarSumSuffix
    (fun assignment =>
      f (assignment ∘ nonplanarBlockLeftIndex) ^
          rootExponentOfPresentation P *
        f (assignment ∘ nonplanarBlockRightIndex) ^
          rootExponentOfPresentation P)

/-- The block support-intersection kernel is an actual nonplanar
gadget, using only reindexing, Hadamard powers, multiplication and
summation of internal variables. -/
theorem NonplanarRealizable.block_support_kernel
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin (front + suffix) → Fin d) → P.K}
    (hf : NonplanarRealizable L (front + suffix) f) :
    NonplanarRealizable L (front + front)
      (nonplanarBlockSupportKernel P f) := by
  let left : (Fin ((front + front) + suffix) → Fin d) → P.K :=
    fun assignment => f (assignment ∘ nonplanarBlockLeftIndex)
  let right : (Fin ((front + front) + suffix) → Fin d) → P.K :=
    fun assignment => f (assignment ∘ nonplanarBlockRightIndex)
  have hleft : NonplanarRealizable L
      ((front + front) + suffix) left :=
    hf.reindex nonplanarBlockLeftIndex
  have hright : NonplanarRealizable L
      ((front + front) + suffix) right :=
    hf.reindex nonplanarBlockRightIndex
  have hproduct : NonplanarRealizable L
      ((front + front) + suffix)
      (fun assignment =>
        left assignment ^ rootExponentOfPresentation P *
          right assignment ^ rootExponentOfPresentation P) :=
    (hleft.pointwisePow L _).mul (hright.pointwisePow L _)
  exact hproduct.sum_suffix L

/-- The block support kernel at a pair of prefixes is the sum over suffixes of the product of the
    root powers of the two reindexed values. -/
theorem nonplanarBlockSupportKernel_append
    (P : Statement.Presentation d)
    (f : (Fin (front + suffix) → Fin d) → P.K)
    (x y : Fin front → Fin d) :
    nonplanarBlockSupportKernel P f (Fin.append x y) =
      ∑ u : Fin suffix → Fin d,
        f (Fin.append x u) ^ rootExponentOfPresentation P *
          f (Fin.append y u) ^ rootExponentOfPresentation P := by
  unfold nonplanarBlockSupportKernel nonplanarSumSuffix
  apply Finset.sum_congr rfl
  intro u _
  change f ((Fin.append (Fin.append x y) u) ∘
        nonplanarBlockLeftIndex) ^ rootExponentOfPresentation P *
      f ((Fin.append (Fin.append x y) u) ∘
        nonplanarBlockRightIndex) ^ rootExponentOfPresentation P = _
  rw [nonplanarBlockLeftIndex_append,
    nonplanarBlockRightIndex_append]

/-- Every block support intersection count is realized by the same
nonzero scale, the square of the powered pivot value. -/
theorem NonplanarRealizable.blockSupportKernel_eq_overlap
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (front + suffix) → Fin d) → P.K}
    (hf : NonplanarRealizable L (front + suffix) f)
    (pivot : Fin (front + suffix) → Fin d)
    (hpivot : f pivot ≠ 0)
    (x y : Fin front → Fin d) :
    nonplanarBlockSupportKernel P f (Fin.append x y) =
      (nonplanarBlockRowOverlap f x y : P.K) *
        (f pivot ^ rootExponentOfPresentation P) ^ 2 := by
  classical
  let scalar : P.K := f pivot ^ rootExponentOfPresentation P
  have hpower :=
    (hf.power_eq_scalar_support P L hfinite pivot hpivot).2.2
  have hterm (u : Fin suffix → Fin d) :
      f (Fin.append x u) ^ rootExponentOfPresentation P *
        f (Fin.append y u) ^ rootExponentOfPresentation P =
      if u ∈ nonplanarBlockRowSupport f x ∩
          nonplanarBlockRowSupport f y
      then scalar ^ 2 else 0 := by
    by_cases hx : f (Fin.append x u) = 0 <;>
      by_cases hy : f (Fin.append y u) = 0 <;>
      rw [hpower (Fin.append x u),
        hpower (Fin.append y u)] <;>
      simp [hx, hy, scalar, nonplanarBlockRowSupport,
        pow_two]
  rw [nonplanarBlockSupportKernel_append]
  calc
    (∑ u : Fin suffix → Fin d,
        f (Fin.append x u) ^ rootExponentOfPresentation P *
          f (Fin.append y u) ^ rootExponentOfPresentation P) =
      ∑ u : Fin suffix → Fin d,
        if u ∈ nonplanarBlockRowSupport f x ∩
            nonplanarBlockRowSupport f y
        then scalar ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      exact hterm u
    _ = (nonplanarBlockRowOverlap f x y : P.K) *
        (f pivot ^ rootExponentOfPresentation P) ^ 2 := by
      have hfilter :
          (Finset.univ.filter (fun u : Fin suffix → Fin d =>
            u ∈ nonplanarBlockRowSupport f x ∩
              nonplanarBlockRowSupport f y)) =
            nonplanarBlockRowSupport f x ∩
              nonplanarBlockRowSupport f y := by
        ext u
        simp
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        hfilter, Finset.sum_const]
      simp only [nsmul_eq_mul, nonplanarBlockRowOverlap,
        scalar]

/-- All positive block support-intersection counts agree under the
square-arity finite-frame condition. -/
theorem NonplanarRealizable.positiveBlockSupportOverlaps_equal
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (front + suffix) → Fin d) → P.K}
    (hf : NonplanarRealizable L (front + suffix) f)
    (pivot : Fin (front + suffix) → Fin d)
    (hpivot : f pivot ≠ 0)
    (x y z w : Fin front → Fin d)
    (hxy : 0 < nonplanarBlockRowOverlap f x y)
    (hzw : 0 < nonplanarBlockRowOverlap f z w) :
    nonplanarBlockRowOverlap f x y =
      nonplanarBlockRowOverlap f z w := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ P.K).injective
  let scalar : P.K :=
    (f pivot ^ rootExponentOfPresentation P) ^ 2
  have hscalar : scalar ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ hpivot)
  let kernel := nonplanarBlockSupportKernel P f
  have hkernel : NonplanarRealizable L
      (front + front) kernel := hf.block_support_kernel P L
  have hxyValue : kernel (Fin.append x y) =
      (nonplanarBlockRowOverlap f x y : P.K) * scalar :=
    hf.blockSupportKernel_eq_overlap
      P L hfinite pivot hpivot x y
  have hzwValue : kernel (Fin.append z w) =
      (nonplanarBlockRowOverlap f z w : P.K) * scalar :=
    hf.blockSupportKernel_eq_overlap
      P L hfinite pivot hpivot z w
  have hxyNonzero : kernel (Fin.append x y) ≠ 0 := by
    rw [hxyValue]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hxy.ne') hscalar
  have hzwNonzero : kernel (Fin.append z w) ≠ 0 := by
    rw [hzwValue]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hzw.ne') hscalar
  obtain ⟨k, hk, hroot⟩ :=
    NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
      L hfinite hkernel hxyNonzero hzwNonzero
  apply naturalScaledRatio_rootOfUnity_eq
    (K := P.K) scalar hscalar hzw.ne'
  exact ⟨k, hk, by
    simpa only [hxyValue, hzwValue, mul_comm] using hroot⟩

/-- For every split of the external coordinates into a front block
and a suffix block, two support rows are identical or disjoint. This
is the strong rectangularity fact needed for the Mal'tsev step. -/
theorem NonplanarRealizable.blockRowSupports_equal_or_disjoint
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (front + suffix) → Fin d) → P.K}
    (hf : NonplanarRealizable L (front + suffix) f)
    (x y : Fin front → Fin d) :
    nonplanarBlockRowSupport f x =
        nonplanarBlockRowSupport f y ∨
      Disjoint (nonplanarBlockRowSupport f x)
        (nonplanarBlockRowSupport f y) := by
  classical
  by_cases hdisjoint :
      Disjoint (nonplanarBlockRowSupport f x)
        (nonplanarBlockRowSupport f y)
  · exact Or.inr hdisjoint
  left
  obtain ⟨u, hx, hy⟩ := Finset.not_disjoint_iff.mp hdisjoint
  have hentry : f (Fin.append x u) ≠ 0 := by
    simpa only [nonplanarBlockRowSupport,
      Finset.mem_filter, Finset.mem_univ, true_and] using hx
  let pivot := Fin.append x u
  have hxy : 0 < nonplanarBlockRowOverlap f x y :=
    Finset.card_pos.mpr
      ⟨u, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
  have hxx : 0 < nonplanarBlockRowOverlap f x x :=
    Finset.card_pos.mpr
      ⟨u, Finset.mem_inter.mpr ⟨hx, hx⟩⟩
  have hyy : 0 < nonplanarBlockRowOverlap f y y :=
    Finset.card_pos.mpr
      ⟨u, Finset.mem_inter.mpr ⟨hy, hy⟩⟩
  have hxyxx := hf.positiveBlockSupportOverlaps_equal
    P L hfinite pivot hentry x y x x hxy hxx
  have hxyyy := hf.positiveBlockSupportOverlaps_equal
    P L hfinite pivot hentry x y y y hxy hyy
  have hleft :
      nonplanarBlockRowSupport f x ∩
        nonplanarBlockRowSupport f y =
          nonplanarBlockRowSupport f x := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    simpa only [nonplanarBlockRowOverlap,
      Finset.inter_self] using hxyxx.ge
  have hright :
      nonplanarBlockRowSupport f x ∩
        nonplanarBlockRowSupport f y =
          nonplanarBlockRowSupport f y := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    simpa only [nonplanarBlockRowOverlap,
      Finset.inter_self] using hxyyy.ge
  exact hleft.symm.trans hright

/-- The support relation of every actual nonplanar function is
strongly rectangular under the square-arity finite-frame condition.
The coordinate equivalence in the definition covers all orders and
all two-block partitions, including empty blocks. -/
theorem NonplanarRealizable.support_stronglyRectangular
    {arity : ℕ}
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin arity → Fin d) → P.K}
    (hf : NonplanarRealizable L arity f) :
    IsStronglyRectangular (fun assignment => f assignment ≠ 0) := by
  intro blockLeft blockRight order x y
  let reordered : (Fin (blockLeft + blockRight) → Fin d) → P.K :=
    fun assignment => f (assignment ∘ order.symm)
  have hreordered : NonplanarRealizable L
      (blockLeft + blockRight) reordered :=
    hf.reindex order.symm
  have hrows := hreordered.blockRowSupports_equal_or_disjoint
    P L hfinite x y
  have hsupport (row : Fin blockLeft → Fin d) :
      relationRowSupport (fun assignment => f assignment ≠ 0)
        order row = nonplanarBlockRowSupport reordered row := by
    ext u
    simp [relationRowSupport, nonplanarBlockRowSupport,
      reordered]
  rw [hsupport x, hsupport y]
  exact hrows

end SymPlGH.Problem
