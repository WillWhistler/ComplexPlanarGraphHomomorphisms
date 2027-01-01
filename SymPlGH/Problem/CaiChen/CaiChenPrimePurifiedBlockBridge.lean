module

public import SymPlGH.Problem.Nonplanar.NonplanarPrimePurifiedRows
public import SymPlGH.Problem.Nonplanar.NonplanarPurificationProducts
public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorExponent
public import SymPlGH.Problem.CaiChen.CaiChenIntrinsicRowDetectorBlocks
public import SymPlGH.Core.Finite.FiniteValueClasses
public import SymPlGH.Core.Finite.FiniteRowMinors
public import SymPlGH.Problem.CaiChen.CaiChenBlockRankOneSupport

/-!
# Source-field equations from prime-purified blocks

The prime purification preserves root-of-unity ratios and
reflects equality of purified magnitudes. This module applies those
theorems to a singleton generated table. It transfers a Hermitian
equation on one purified magnitude block to the rooted equation in
the source field used by the row detector.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {d n : ℕ}

/-- A one-table family for the prime purification. -/
def singletonRowFamily {K : Sort*}
    (f : (Fin (n + 1) → Fin d) → K) :
    (i : Unit) →
      (Fin ((fun _ : Unit => n) i + 1) → Fin d) → K :=
  fun _ => f

/-- Prime purification preserves and reflects every ordinary two by
two row minor, including minors with zero entries. -/
theorem primePurified_minor_eq_iff
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (first second : Fin d) :
    f (Fin.snoc left first) * f (Fin.snoc right second) =
        f (Fin.snoc left second) * f (Fin.snoc right first) ↔
      pure (f (Fin.snoc left first)) *
          pure (f (Fin.snoc right second)) =
        pure (f (Fin.snoc left second)) *
          pure (f (Fin.snoc right first)) := by
  let a : FamilyFactor d (fun _ : Unit => n) :=
    ⟨(), Fin.snoc left first⟩
  let b : FamilyFactor d (fun _ : Unit => n) :=
    ⟨(), Fin.snoc right second⟩
  let c : FamilyFactor d (fun _ : Unit => n) :=
    ⟨(), Fin.snoc left second⟩
  let e : FamilyFactor d (fun _ : Unit => n) :=
    ⟨(), Fin.snoc right first⟩
  have h := primeGroupPurification_allProducts_eq_iff
    P embedding (fun _ : Unit => n)
    (singletonRowFamily f) pure hpure [a, b] [c, e]
  simpa [familySourceProduct, familyFactorValue,
    singletonRowFamily, a, b, c, e] using h

/-- Prime purification preserves which rows are zero. -/
theorem primePurified_row_nonzero_iff
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (row : Fin n → Fin d) :
    (fun colour => pure (f (Fin.snoc row colour))) ≠ 0 ↔
      (fun colour => f (Fin.snoc row colour)) ≠ 0 := by
  have hcompatible := primeGroupPurification_rootCompatible
    P embedding (fun _ : Unit => n)
      (singletonRowFamily f) pure hpure
  constructor
  · intro hnonzero hzero
    apply hnonzero
    funext colour
    have hz := congrFun hzero colour
    simp [hz, hcompatible.1]
  · intro hnonzero hpureZero
    apply hnonzero
    funext colour
    have hz := congrFun hpureZero colour
    by_contra hvalue
    exact (hcompatible.2.1 ()
      (Fin.snoc row colour) hvalue) hz

/-- Nonzero row proportionality is invariant under prime
purification. This is the row version of the ordinary-minor test in
Liu–Meng Lemma 4.1. -/
theorem primePurified_nonzeroRowProportional_iff
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (hleft : (fun colour => f (Fin.snoc left colour)) ≠ 0)
    (hright : (fun colour => f (Fin.snoc right colour)) ≠ 0) :
    NonzeroRowProportional
        (fun colour => f (Fin.snoc left colour))
        (fun colour => f (Fin.snoc right colour)) ↔
      NonzeroRowProportional
        (fun colour => pure (f (Fin.snoc left colour)))
        (fun colour => pure (f (Fin.snoc right colour))) := by
  have hleftPure := (primePurified_row_nonzero_iff
    P embedding f pure hpure left).mpr hleft
  have hrightPure := (primePurified_row_nonzero_iff
    P embedding f pure hpure right).mpr hright
  rw [nonzeroRowProportional_iff_all_minors_zero
      _ _ hleft hright,
    nonzeroRowProportional_iff_all_minors_zero
      _ _ hleftPure hrightPure]
  exact forall_congr' fun first =>
    forall_congr' fun second =>
      primePurified_minor_eq_iff
        P embedding f pure hpure left right first second

/-- Equal purified magnitudes of two nonzero entries force their
source-field ratio to be killed by the detector phase order. -/
theorem primePurified_equalNorm_ratio_pow_phaseOrder
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (first second : Fin (n + 1) → Fin d)
    (hfirst : f first ≠ 0)
    (hsecond : f second ≠ 0)
    (hnorm : ‖pure (f first)‖ = ‖pure (f second)‖) :
    (f first / f second) ^
      CaiChen.rowDetectorPhaseOrder P = 1 := by
  have hroot :=
    (primeGroupPurification_norm_eq_iff_rootRatio
      P embedding (fun _ : Unit => n)
      (singletonRowFamily f) pure hpure
      () () first second hfirst hsecond).mp hnorm
  exact CaiChen.root_pow_rowDetectorPhaseOrder P _ hroot

/-- Prime purification is covariant under a root-of-unity ratio of
two occurring nonzero entries. -/
theorem primePurified_rootRatio_covariance
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (first second : Fin (n + 1) → Fin d)
    (hfirst : f first ≠ 0)
    (hsecond : f second ≠ 0)
    (hroot : ∃ order : ℕ, 0 < order ∧
      (f first / f second) ^ order = 1) :
    pure (f first) =
      pure (f second) *
        embedding (f first / f second) := by
  exact (primeGroupPurification_rootCompatible
    P embedding (fun _ : Unit => n)
    (singletonRowFamily f) pure hpure).2.2
      () () first second hfirst hsecond hroot

/-- Equality of purified entry magnitudes implies equality of the
original embedded magnitudes. The converse need not hold: a source
ratio can lie on the complex unit circle without being torsion. -/
theorem primePurified_equalNorm_implies_originalNorm_eq
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (first second : Fin (n + 1) → Fin d)
    (hnorm : ‖pure (f first)‖ = ‖pure (f second)‖) :
    ‖embedding (f first)‖ = ‖embedding (f second)‖ := by
  have hcompatible := primeGroupPurification_rootCompatible
    P embedding (fun _ : Unit => n)
      (singletonRowFamily f) pure hpure
  by_cases hfirst : f first = 0
  · have hsecond : f second = 0 := by
      by_contra hsecond
      have hpureSecond := hcompatible.2.1 () second hsecond
      rw [hfirst, hcompatible.1, norm_zero] at hnorm
      exact (norm_pos_iff.mpr hpureSecond).ne'
        hnorm.symm
    simp [hfirst, hsecond]
  · have hsecond : f second ≠ 0 := by
      intro hz
      have hpureFirst := hcompatible.2.1 () first hfirst
      rw [hz, hcompatible.1, norm_zero] at hnorm
      exact (norm_pos_iff.mpr hpureFirst).ne' hnorm
    obtain ⟨order, horder, hroot⟩ :=
      (primeGroupPurification_norm_eq_iff_rootRatio
        P embedding (fun _ : Unit => n)
          (singletonRowFamily f) pure hpure
          () () first second hfirst hsecond).mp hnorm
    have hcomplexRoot :
        (embedding (f first / f second)) ^ order = 1 := by
      simpa only [singletonRowFamily, map_pow, map_one] using
        congrArg embedding hroot
    have hnormRoot :
        ‖embedding (f first / f second)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one
        hcomplexRoot horder.ne'
    have hproduct : embedding (f first) =
        embedding (f second) *
          embedding (f first / f second) := by
      rw [← map_mul]
      congr 1
      exact (mul_div_cancel₀ (f first) hsecond).symm
    rw [hproduct, norm_mul, hnormRoot, mul_one]

/-- Hermitian cancellation in a prime-purified block transfers to
the rooted equation in the original coefficient field when every
entry has a torsion ratio to its block anchor on both rows. -/
theorem primePurified_hermitianBlock_to_rooted
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (block : Finset (Fin d))
    (anchor : Fin d)
    (hleftAnchor : f (Fin.snoc left anchor) ≠ 0)
    (hrightAnchor : f (Fin.snoc right anchor) ≠ 0)
    (hleft : ∀ colour ∈ block,
      f (Fin.snoc left colour) ≠ 0)
    (hright : ∀ colour ∈ block,
      f (Fin.snoc right colour) ≠ 0)
    (hleftRoot : ∀ colour ∈ block,
      ∃ order : ℕ, 0 < order ∧
        (f (Fin.snoc left colour) /
          f (Fin.snoc left anchor)) ^ order = 1)
    (hrightRoot : ∀ colour ∈ block,
      ∃ order : ℕ, 0 < order ∧
        (f (Fin.snoc right colour) /
          f (Fin.snoc right anchor)) ^ order = 1)
    (horth : (∑ colour ∈ block,
      pure (f (Fin.snoc left colour)) *
        star (pure (f (Fin.snoc right colour)))) = 0) :
    (∑ colour ∈ block,
      embedding (f (Fin.snoc left colour) /
        f (Fin.snoc left anchor)) *
        star (embedding
          (f (Fin.snoc right colour) /
            f (Fin.snoc right anchor)))) = 0 := by
  have hpureSupport := primeGroupPurification_rootCompatible
    P embedding (fun _ : Unit => n)
      (singletonRowFamily f) pure hpure
  have hleftPure : pure (f (Fin.snoc left anchor)) ≠ 0 :=
    hpureSupport.2.1 () (Fin.snoc left anchor) hleftAnchor
  have hrightPure : pure (f (Fin.snoc right anchor)) ≠ 0 :=
    hpureSupport.2.1 () (Fin.snoc right anchor) hrightAnchor
  let factor : ℂ :=
    pure (f (Fin.snoc left anchor)) *
      star (pure (f (Fin.snoc right anchor)))
  have hfactor : factor ≠ 0 := by
    exact mul_ne_zero hleftPure
      (star_ne_zero.mpr hrightPure)
  have hterm (colour : Fin d) (hcolour : colour ∈ block) :
      pure (f (Fin.snoc left colour)) *
          star (pure (f (Fin.snoc right colour))) =
        factor *
          (embedding (f (Fin.snoc left colour) /
                f (Fin.snoc left anchor)) *
            star (embedding
              (f (Fin.snoc right colour) /
                f (Fin.snoc right anchor)))) := by
    rw [primePurified_rootRatio_covariance
        P embedding f pure hpure
        (Fin.snoc left colour) (Fin.snoc left anchor)
        (hleft colour hcolour) hleftAnchor
        (hleftRoot colour hcolour),
      primePurified_rootRatio_covariance
        P embedding f pure hpure
        (Fin.snoc right colour) (Fin.snoc right anchor)
        (hright colour hcolour) hrightAnchor
        (hrightRoot colour hcolour), star_mul]
    dsimp [factor]
    ring
  have hfactored :
      (∑ colour ∈ block,
        pure (f (Fin.snoc left colour)) *
          star (pure (f (Fin.snoc right colour)))) =
        factor *
          (∑ colour ∈ block,
            embedding (f (Fin.snoc left colour) /
              f (Fin.snoc left anchor)) *
              star (embedding
                (f (Fin.snoc right colour) /
                  f (Fin.snoc right anchor)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro colour hcolour
    exact hterm colour hcolour
  rw [hfactored] at horth
  exact (mul_eq_zero.mp horth).resolve_left hfactor

/-- A prime-purified block-orthogonal row pair supplies all intrinsic
magnitude-block data needed by the field-level row detector. The
right-row magnitude-class hypothesis is kept explicit: it is the
block-rank-one part of the full Block Orthogonality condition. -/
noncomputable def primePurifiedIntrinsicBlocksOfBlockOrthogonal
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (hsameZero : ∀ colour,
      f (Fin.snoc left colour) = 0 ↔
        f (Fin.snoc right colour) = 0)
    (hrightClass : ∀ first second,
      ‖pure (f (Fin.snoc left first))‖ =
          ‖pure (f (Fin.snoc left second))‖ →
      ‖pure (f (Fin.snoc right first))‖ =
          ‖pure (f (Fin.snoc right second))‖)
    (horth : ComplexBlockOrthogonal
      (fun colour => pure (f (Fin.snoc left colour)))
      (fun colour => pure (f (Fin.snoc right colour)))) :
    IntrinsicRowDetectorBlocks P f left right := by
  let values : Fin d → ℝ :=
    fun colour => ‖pure (f (Fin.snoc left colour))‖
  let classOf := finiteValueClass values
  have hclass (first second : Fin d) :
      classOf first = classOf second ↔
        values first = values second :=
    finiteValueClass_eq_iff values first second
  have hcompatible := primeGroupPurification_rootCompatible
    P (presentationComplexEmbedding P) (fun _ : Unit => n)
      (singletonRowFamily f) pure hpure
  have hpureZero : pure 0 = 0 := hcompatible.1
  refine {
    classOf := classOf
    class_condition := ?_
  }
  intro classId
  by_cases hex : ∃ anchor : Fin d,
      classOf anchor = classId ∧
        f (Fin.snoc left anchor) ≠ 0
  · right
    obtain ⟨anchor, hanchorClass, hanchorNonzero⟩ := hex
    have hanchorPure : pure (f (Fin.snoc left anchor)) ≠ 0 :=
      hcompatible.2.1 () (Fin.snoc left anchor) hanchorNonzero
    have hanchorRight : f (Fin.snoc right anchor) ≠ 0 := by
      intro hz
      exact hanchorNonzero ((hsameZero anchor).mpr hz)
    have hnorm (colour : Fin d) (hcolour : classOf colour = classId) :
        ‖pure (f (Fin.snoc left colour))‖ =
          ‖pure (f (Fin.snoc left anchor))‖ := by
      exact (hclass colour anchor).mp
        (hcolour.trans hanchorClass.symm)
    have hleftNonzero (colour : Fin d)
        (hcolour : classOf colour = classId) :
        f (Fin.snoc left colour) ≠ 0 := by
      intro hz
      have hzeroNorm :
          ‖pure (f (Fin.snoc left colour))‖ = 0 := by
        simp [hz, hpureZero]
      exact (norm_pos_iff.mpr hanchorPure).ne'
        ((hnorm colour hcolour).symm.trans hzeroNorm)
    have hrightNonzero (colour : Fin d)
        (hcolour : classOf colour = classId) :
        f (Fin.snoc right colour) ≠ 0 := by
      intro hz
      exact hleftNonzero colour hcolour
        ((hsameZero colour).mpr hz)
    have hrightNorm (colour : Fin d)
        (hcolour : classOf colour = classId) :
        ‖pure (f (Fin.snoc right colour))‖ =
          ‖pure (f (Fin.snoc right anchor))‖ :=
      hrightClass colour anchor (hnorm colour hcolour)
    have hleftRoot (colour : Fin d)
        (hcolour : classOf colour = classId) :
        (f (Fin.snoc left colour) /
          f (Fin.snoc left anchor)) ^
            CaiChen.rowDetectorPhaseOrder P = 1 :=
      primePurified_equalNorm_ratio_pow_phaseOrder
        P (presentationComplexEmbedding P) f pure hpure
        (Fin.snoc left colour) (Fin.snoc left anchor)
        (hleftNonzero colour hcolour) hanchorNonzero
        (hnorm colour hcolour)
    have hrightRoot (colour : Fin d)
        (hcolour : classOf colour = classId) :
        (f (Fin.snoc right colour) /
          f (Fin.snoc right anchor)) ^
            CaiChen.rowDetectorPhaseOrder P = 1 :=
      primePurified_equalNorm_ratio_pow_phaseOrder
        P (presentationComplexEmbedding P) f pure hpure
        (Fin.snoc right colour) (Fin.snoc right anchor)
        (hrightNonzero colour hcolour) hanchorRight
        (hrightNorm colour hcolour)
    let block : Finset (Fin d) :=
      Finset.univ.filter (fun colour => classOf colour = classId)
    have hraw : (∑ colour ∈ block,
        pure (f (Fin.snoc left colour)) *
          star (pure (f (Fin.snoc right colour)))) = 0 := by
      have hlevel := horth
        ‖pure (f (Fin.snoc left anchor))‖
        (norm_pos_iff.mpr hanchorPure)
      simpa only [block, Finset.sum_filter,
        show ∀ colour : Fin d,
          (classOf colour = classId) ↔
            ‖pure (f (Fin.snoc left colour))‖ =
              ‖pure (f (Fin.snoc left anchor))‖ from
                fun colour => by
                  rw [← hanchorClass]
                  exact hclass colour anchor] using hlevel
    have hrooted := primePurified_hermitianBlock_to_rooted
      P (presentationComplexEmbedding P) f pure hpure
      left right block anchor hanchorNonzero hanchorRight
      (by
        intro colour hcolour
        exact hleftNonzero colour (Finset.mem_filter.mp hcolour).2)
      (by
        intro colour hcolour
        exact hrightNonzero colour (Finset.mem_filter.mp hcolour).2)
      (by
        intro colour hcolour
        exact ⟨CaiChen.rowDetectorPhaseOrder P,
          CaiChen.rowDetectorPhaseOrder_pos P,
          hleftRoot colour (Finset.mem_filter.mp hcolour).2⟩)
      (by
        intro colour hcolour
        exact ⟨CaiChen.rowDetectorPhaseOrder P,
          CaiChen.rowDetectorPhaseOrder_pos P,
          hrightRoot colour (Finset.mem_filter.mp hcolour).2⟩)
      hraw
    refine ⟨anchor, hanchorClass, hleftNonzero,
      hleftRoot, ?_⟩
    simpa only [block, Finset.sum_filter] using hrooted
  · left
    intro colour hcolour
    by_contra hnonzero
    exact hex ⟨colour, hcolour, hnonzero⟩

/-- On overlapping rows, the block-rank-one magnitude condition
supplies common support and matching magnitude classes. Together with
the independent-row orthogonality clause, this gives the intrinsic
block data used by the detector. -/
theorem primePurified_intrinsicBlocks_of_blockRankOne
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (hblock : MagnitudeRowsBlockRankOne
      (fun assignment => pure (f assignment)))
    (hoverlap : ∃ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 ∧
        f (Fin.snoc right colour) ≠ 0)
    (horth : ComplexBlockOrthogonal
      (fun colour => pure (f (Fin.snoc left colour)))
      (fun colour => pure (f (Fin.snoc right colour)))) :
    ∃ blocks : IntrinsicRowDetectorBlocks P f left right,
      blocks.classOf = finiteValueClass
        (fun colour => ‖pure (f (Fin.snoc left colour))‖) := by
  have hcompatible := primeGroupPurification_rootCompatible
    P (presentationComplexEmbedding P) (fun _ : Unit => n)
      (singletonRowFamily f) pure hpure
  have hzero (assignment : Fin (n + 1) → Fin d) :
      pure (f assignment) = 0 ↔ f assignment = 0 := by
    constructor
    · intro hpureZero
      by_contra hvalue
      exact (hcompatible.2.1 () assignment hvalue) hpureZero
    · intro hvalue
      simp [hvalue, hcompatible.1]
  obtain ⟨scale, hscale, hnorm⟩ :=
    (hblock left right).resolve_right (by
      intro hdisjoint
      obtain ⟨colour, hleft, hright⟩ := hoverlap
      have hleftPure :
          pure (f (Fin.snoc left colour)) ≠ 0 :=
        hcompatible.2.1 () (Fin.snoc left colour) hleft
      have hrightPure :
          pure (f (Fin.snoc right colour)) ≠ 0 :=
        hcompatible.2.1 () (Fin.snoc right colour) hright
      exact (Finset.disjoint_left.mp hdisjoint)
        ((mem_nonplanarRowSupport
          (fun assignment => pure (f assignment)) left colour).mpr
            hleftPure)
        ((mem_nonplanarRowSupport
          (fun assignment => pure (f assignment)) right colour).mpr
            hrightPure))
  have hsameZero (colour : Fin d) :
      f (Fin.snoc left colour) = 0 ↔
        f (Fin.snoc right colour) = 0 := by
    constructor
    · intro hleft
      have hleftNorm :
          ‖pure (f (Fin.snoc left colour))‖ = 0 := by
        rw [(hzero _).mpr hleft]
        simp
      rw [hnorm colour] at hleftNorm
      have hrightNorm :
          ‖pure (f (Fin.snoc right colour))‖ = 0 :=
        (mul_eq_zero.mp hleftNorm).resolve_left (ne_of_gt hscale)
      exact (hzero _).mp (norm_eq_zero.mp hrightNorm)
    · intro hright
      have hrightNorm :
          ‖pure (f (Fin.snoc right colour))‖ = 0 := by
        rw [(hzero _).mpr hright]
        simp
      have hleftNorm :
          ‖pure (f (Fin.snoc left colour))‖ = 0 := by
        rw [hnorm colour, hrightNorm, mul_zero]
      exact (hzero _).mp (norm_eq_zero.mp hleftNorm)
  have hrightClass (first second : Fin d)
      (heq : ‖pure (f (Fin.snoc left first))‖ =
        ‖pure (f (Fin.snoc left second))‖) :
      ‖pure (f (Fin.snoc right first))‖ =
        ‖pure (f (Fin.snoc right second))‖ := by
    rw [hnorm first, hnorm second] at heq
    exact (mul_left_cancel₀ (ne_of_gt hscale)) heq
  refine ⟨primePurifiedIntrinsicBlocksOfBlockOrthogonal
    P f pure hpure left right hsameZero hrightClass horth, ?_⟩
  rfl

/-- Prime purification reflects common support, so overlapping rows
of a block-rank-one purified table have identical source-field zero
patterns. -/
theorem primePurified_sameZero_of_blockRankOne_overlap
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (hblock : MagnitudeRowsBlockRankOne
      (fun assignment => pure (f assignment)))
    (hoverlap : ∃ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 ∧
        f (Fin.snoc right colour) ≠ 0) :
    ∀ colour,
      f (Fin.snoc left colour) = 0 ↔
        f (Fin.snoc right colour) = 0 := by
  have hcompatible := primeGroupPurification_rootCompatible
    P (presentationComplexEmbedding P) (fun _ : Unit => n)
      (singletonRowFamily f) pure hpure
  have hzero (assignment : Fin (n + 1) → Fin d) :
      pure (f assignment) = 0 ↔ f assignment = 0 := by
    constructor
    · intro hz
      by_contra hvalue
      exact (hcompatible.2.1 () assignment hvalue) hz
    · intro hz
      simp [hz, hcompatible.1]
  have hpureOverlap : ∃ colour : Fin d,
      pure (f (Fin.snoc left colour)) ≠ 0 ∧
        pure (f (Fin.snoc right colour)) ≠ 0 := by
    obtain ⟨colour, hleft, hright⟩ := hoverlap
    exact ⟨colour,
      hcompatible.2.1 () (Fin.snoc left colour) hleft,
      hcompatible.2.1 () (Fin.snoc right colour) hright⟩
  have hpureSame := hblock.sameZero_of_overlap
    left right hpureOverlap
  intro colour
  exact (hzero _).symm.trans
    ((hpureSame colour).trans (hzero _))

/-- On overlapping rows, a Hermitian block equation for a prime
purification implies every block equation for the original complex
embedding. Purified magnitude classes refine original magnitude
classes; several purified zero sums may contribute to one original
class. -/
theorem primePurified_blockOrthogonal_implies_original
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (hblock : MagnitudeRowsBlockRankOne
      (fun assignment => pure (f assignment)))
    (hoverlap : ∃ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 ∧
        f (Fin.snoc right colour) ≠ 0)
    (horth : ComplexBlockOrthogonal
      (fun colour => pure (f (Fin.snoc left colour)))
      (fun colour => pure (f (Fin.snoc right colour)))) :
    ComplexBlockOrthogonal
      (fun colour => presentationComplexEmbedding P
        (f (Fin.snoc left colour)))
      (fun colour => presentationComplexEmbedding P
        (f (Fin.snoc right colour))) := by
  obtain ⟨blocks, hclass⟩ :=
    primePurified_intrinsicBlocks_of_blockRankOne
      P f pure hpure left right hblock hoverlap horth
  have hsameZero := primePurified_sameZero_of_blockRankOne_overlap
    P f pure hpure left right hblock hoverlap
  apply blocks.original_complex_block_orthogonal
    P f left right hsameZero
  intro first second heq
  rw [hclass] at heq
  have hnorm := (finiteValueClass_eq_iff
    (fun colour => ‖pure (f (Fin.snoc left colour))‖)
      first second).mp heq
  exact primePurified_equalNorm_implies_originalNorm_eq
    P (presentationComplexEmbedding P) f pure hpure
      (Fin.snoc left first) (Fin.snoc left second) hnorm

/-- The two clauses of singleton Block Orthogonality imply the
detector's intrinsic block tests for every overlapping independent
source-field row pair. Prime purification reflects row dependence,
so the proportional purified-row branch is impossible here. -/
theorem primePurified_independentRows_intrinsicBlocks
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      (fun _ : Unit => n) (singletonRowFamily f) pure)
    (left right : Fin n → Fin d)
    (hblock : MagnitudeRowsBlockRankOne
      (fun assignment => pure (f assignment)))
    (hoverlap : ∃ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 ∧
        f (Fin.snoc right colour) ≠ 0)
    (hindependent : ¬ NonzeroRowProportional
      (fun colour => f (Fin.snoc left colour))
      (fun colour => f (Fin.snoc right colour)))
    (hrowAlternative :
      NonzeroRowProportional
          (fun colour => pure (f (Fin.snoc left colour)))
          (fun colour => pure (f (Fin.snoc right colour))) ∨
        ComplexBlockOrthogonal
          (fun colour => pure (f (Fin.snoc left colour)))
          (fun colour => pure (f (Fin.snoc right colour)))) :
    Nonempty (IntrinsicRowDetectorBlocks P f left right) := by
  have hleft :
      (fun colour => f (Fin.snoc left colour)) ≠ 0 := by
    obtain ⟨colour, hleft, _⟩ := hoverlap
    intro hz
    exact hleft (congrFun hz colour)
  have hright :
      (fun colour => f (Fin.snoc right colour)) ≠ 0 := by
    obtain ⟨colour, _, hright⟩ := hoverlap
    intro hz
    exact hright (congrFun hz colour)
  have hpureIndependent : ¬ NonzeroRowProportional
      (fun colour => pure (f (Fin.snoc left colour)))
      (fun colour => pure (f (Fin.snoc right colour))) := by
    intro hprop
    exact hindependent
      ((primePurified_nonzeroRowProportional_iff
        P (presentationComplexEmbedding P) f pure hpure
        left right hleft hright).mpr hprop)
  obtain ⟨blocks, _⟩ := primePurified_intrinsicBlocks_of_blockRankOne
    P f pure hpure left right hblock hoverlap
      (hrowAlternative.resolve_left hpureIndependent)
  exact ⟨blocks⟩

end SymPlGH.Problem
