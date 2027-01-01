module

public import SymPlGH.Problem.CaiChen.CaiChenIntrinsicBOTransport
public import SymPlGH.Problem.CaiChen.CaiChenBlockOrthogonalityScale

/-!
# Block Orthogonality from intrinsic table tests

The five table tests record exactly the zero, magnitude, minor, and
torsion-phase properties used to compare different legal
purifications of one source table. This module compares their full
Block Orthogonality clauses in both directions.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d n : ℕ}

theorem hermitianBlock_zero_iff_rooted_tableTests
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (htests : PrimePurificationTableTests P n f pure)
    (left right : Fin n → Fin d)
    (block : Finset (Fin d)) (anchor : Fin d)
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
          f (Fin.snoc right anchor)) ^ order = 1) :
    ((∑ colour ∈ block,
      pure (f (Fin.snoc left colour)) *
        star (pure (f (Fin.snoc right colour)))) = 0) ↔
    (∑ colour ∈ block,
      presentationComplexEmbedding P
          (f (Fin.snoc left colour) /
            f (Fin.snoc left anchor)) *
        star (presentationComplexEmbedding P
          (f (Fin.snoc right colour) /
            f (Fin.snoc right anchor)))) = 0 := by
  let factor : ℂ :=
    pure (f (Fin.snoc left anchor)) *
      star (pure (f (Fin.snoc right anchor)))
  have hfactor : factor ≠ 0 := by
    apply mul_ne_zero
    · intro hz
      exact hleftAnchor ((htests.zero_iff _).mp hz)
    · apply star_ne_zero.mpr
      intro hz
      exact hrightAnchor ((htests.zero_iff _).mp hz)
  have hterm (colour : Fin d) (hcolour : colour ∈ block) :
      pure (f (Fin.snoc left colour)) *
          star (pure (f (Fin.snoc right colour))) =
        factor *
          (presentationComplexEmbedding P
              (f (Fin.snoc left colour) /
                f (Fin.snoc left anchor)) *
            star (presentationComplexEmbedding P
              (f (Fin.snoc right colour) /
                f (Fin.snoc right anchor)))) := by
    rw [htests.root_covariance
        (Fin.snoc left colour) (Fin.snoc left anchor)
        (hleft colour hcolour) hleftAnchor
        (hleftRoot colour hcolour),
      htests.root_covariance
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
            presentationComplexEmbedding P
                (f (Fin.snoc left colour) /
                  f (Fin.snoc left anchor)) *
              star (presentationComplexEmbedding P
                (f (Fin.snoc right colour) /
                  f (Fin.snoc right anchor)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro colour hcolour
    exact hterm colour hcolour
  constructor
  · intro hraw
    rw [hfactored] at hraw
    exact (mul_eq_zero.mp hraw).resolve_left hfactor
  · intro hrooted
    rw [hfactored, hrooted, mul_zero]

/-- Intrinsic block data follows from BO for any map satisfying the
table tests. The proof uses only the table tests, so it applies to
printed as well as normalized legal purifications. -/
noncomputable def tableTestsIntrinsicBlocksOfBlockOrthogonal
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (htests : PrimePurificationTableTests P n f pure)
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
      fun hz => hanchorNonzero ((htests.zero_iff _).mp hz)
    have hanchorRight : f (Fin.snoc right anchor) ≠ 0 := by
      intro hz
      exact hanchorNonzero ((hsameZero anchor).mpr hz)
    have hnorm (colour : Fin d) (hcolour : classOf colour = classId) :
        ‖pure (f (Fin.snoc left colour))‖ =
          ‖pure (f (Fin.snoc left anchor))‖ :=
      (hclass colour anchor).mp
        (hcolour.trans hanchorClass.symm)
    have hleftNonzero (colour : Fin d)
        (hcolour : classOf colour = classId) :
        f (Fin.snoc left colour) ≠ 0 := by
      intro hz
      have hzeroNorm : ‖pure (f (Fin.snoc left colour))‖ = 0 := by
        rw [(htests.zero_iff _).mpr hz]
        simp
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
      CaiChen.root_pow_rowDetectorPhaseOrder P _
        ((htests.norm_eq_iff_rootRatio
          (Fin.snoc left colour) (Fin.snoc left anchor)
          (hleftNonzero colour hcolour) hanchorNonzero).mp
          (hnorm colour hcolour))
    have hrightRoot (colour : Fin d)
        (hcolour : classOf colour = classId) :
        (f (Fin.snoc right colour) /
          f (Fin.snoc right anchor)) ^
            CaiChen.rowDetectorPhaseOrder P = 1 :=
      CaiChen.root_pow_rowDetectorPhaseOrder P _
        ((htests.norm_eq_iff_rootRatio
          (Fin.snoc right colour) (Fin.snoc right anchor)
          (hrightNonzero colour hcolour) hanchorRight).mp
          (hrightNorm colour hcolour))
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
    have hrooted := (hermitianBlock_zero_iff_rooted_tableTests
      P f pure htests left right block anchor
      hanchorNonzero hanchorRight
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
      ).mp hraw
    refine ⟨anchor, hanchorClass, hleftNonzero,
      hleftRoot, ?_⟩
    simpa only [block, Finset.sum_filter] using hrooted
  · left
    intro colour hcolour
    by_contra hnonzero
    exact hex ⟨colour, hcolour, hnonzero⟩

private theorem tableTests_complexBlockOrthogonal_transfer
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (firstPure secondPure : P.K → ℂ)
    (hfirst : PrimePurificationTableTests P n f firstPure)
    (hsecond : PrimePurificationTableTests P n f secondPure)
    (left right : Fin n → Fin d)
    (hblock : MagnitudeRowsBlockRankOne
      (fun assignment => firstPure (f assignment)))
    (horth : ComplexBlockOrthogonal
      (fun colour => firstPure (f (Fin.snoc left colour)))
      (fun colour => firstPure (f (Fin.snoc right colour)))) :
    ComplexBlockOrthogonal
      (fun colour => secondPure (f (Fin.snoc left colour)))
      (fun colour => secondPure (f (Fin.snoc right colour))) := by
  by_cases hoverlap : ∃ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 ∧
        f (Fin.snoc right colour) ≠ 0
  · obtain ⟨anchorOverlap, hleftOverlap, hrightOverlap⟩ := hoverlap
    have hpureOverlap : ∃ colour : Fin d,
        firstPure (f (Fin.snoc left colour)) ≠ 0 ∧
          firstPure (f (Fin.snoc right colour)) ≠ 0 := by
      refine ⟨anchorOverlap, ?_, ?_⟩
      · intro hz
        exact hleftOverlap ((hfirst.zero_iff _).mp hz)
      · intro hz
        exact hrightOverlap ((hfirst.zero_iff _).mp hz)
    have hpureSame := hblock.sameZero_of_overlap
      left right hpureOverlap
    have hsameZero (colour : Fin d) :
        f (Fin.snoc left colour) = 0 ↔
          f (Fin.snoc right colour) = 0 :=
      (hfirst.zero_iff _).symm.trans
        ((hpureSame colour).trans (hfirst.zero_iff _))
    obtain ⟨scale, hscale, hnorm⟩ :=
      (hblock left right).resolve_right (by
        intro hdisjoint
        exact (Finset.disjoint_left.mp hdisjoint)
          ((mem_nonplanarRowSupport
            (fun assignment => firstPure (f assignment))
            left anchorOverlap).mpr
              (fun hz => hleftOverlap ((hfirst.zero_iff _).mp hz)))
          ((mem_nonplanarRowSupport
            (fun assignment => firstPure (f assignment))
            right anchorOverlap).mpr
              (fun hz => hrightOverlap ((hfirst.zero_iff _).mp hz))))
    have hrightClass (first second : Fin d)
        (heq : ‖firstPure (f (Fin.snoc left first))‖ =
          ‖firstPure (f (Fin.snoc left second))‖) :
        ‖firstPure (f (Fin.snoc right first))‖ =
          ‖firstPure (f (Fin.snoc right second))‖ := by
      rw [hnorm first, hnorm second] at heq
      exact (mul_left_cancel₀ (ne_of_gt hscale)) heq
    let blocks := tableTestsIntrinsicBlocksOfBlockOrthogonal
      P f firstPure hfirst left right hsameZero hrightClass horth
    intro level _
    let term : Fin d → ℂ := fun colour =>
      secondPure (f (Fin.snoc left colour)) *
        star (secondPure (f (Fin.snoc right colour)))
    have hzero (classId : Fin d) :
        (∑ colour : Fin d,
          if blocks.classOf colour = classId then
            term colour else 0) = 0 := by
      rcases blocks.class_condition classId with hzeroClass |
        ⟨anchor, hanchorClass, hnonzero, hleftPower, hrooted⟩
      · apply Finset.sum_eq_zero
        intro colour _
        by_cases hc : blocks.classOf colour = classId
        · have hz := hzeroClass colour hc
          simp [term, hc, (hsecond.zero_iff _).mpr hz]
        · simp [hc]
      · let block : Finset (Fin d) :=
          Finset.univ.filter
            (fun colour => blocks.classOf colour = classId)
        have hleftAnchor : f (Fin.snoc left anchor) ≠ 0 :=
          hnonzero anchor hanchorClass
        have hrightAnchor : f (Fin.snoc right anchor) ≠ 0 := by
          intro hz
          exact hleftAnchor ((hsameZero anchor).mpr hz)
        have hleftNonzero (colour : Fin d)
            (hcolour : colour ∈ block) :
            f (Fin.snoc left colour) ≠ 0 :=
          hnonzero colour (Finset.mem_filter.mp hcolour).2
        have hrightNonzero (colour : Fin d)
            (hcolour : colour ∈ block) :
            f (Fin.snoc right colour) ≠ 0 := by
          intro hz
          exact hleftNonzero colour hcolour
            ((hsameZero colour).mpr hz)
        have hleftRoot (colour : Fin d)
            (hcolour : colour ∈ block) :
            ∃ order : ℕ, 0 < order ∧
              (f (Fin.snoc left colour) /
                f (Fin.snoc left anchor)) ^ order = 1 :=
          ⟨CaiChen.rowDetectorPhaseOrder P,
            CaiChen.rowDetectorPhaseOrder_pos P,
            hleftPower colour (Finset.mem_filter.mp hcolour).2⟩
        have hrightRoot (colour : Fin d)
            (hcolour : colour ∈ block) :
            ∃ order : ℕ, 0 < order ∧
              (f (Fin.snoc right colour) /
                f (Fin.snoc right anchor)) ^ order = 1 := by
          have hnormFirst :
              ‖firstPure (f (Fin.snoc left colour))‖ =
                ‖firstPure (f (Fin.snoc left anchor))‖ := by
            have heq : blocks.classOf colour =
                blocks.classOf anchor :=
              (Finset.mem_filter.mp hcolour).2.trans
                hanchorClass.symm
            exact (finiteValueClass_eq_iff
              (fun c => ‖firstPure (f (Fin.snoc left c))‖)
              colour anchor).mp heq
          have hnormRight :
              ‖firstPure (f (Fin.snoc right colour))‖ =
                ‖firstPure (f (Fin.snoc right anchor))‖ :=
            hrightClass colour anchor hnormFirst
          exact (hfirst.norm_eq_iff_rootRatio
            (Fin.snoc right colour) (Fin.snoc right anchor)
            (hrightNonzero colour hcolour) hrightAnchor).mp
              hnormRight
        have hsum := (hermitianBlock_zero_iff_rooted_tableTests
          P f secondPure hsecond left right block anchor
          hleftAnchor hrightAnchor hleftNonzero hrightNonzero
          hleftRoot hrightRoot).mpr (by
            simpa only [block, Finset.sum_filter] using hrooted)
        simpa only [block, Finset.sum_filter, term] using hsum
    exact sum_eq_zero_on_union_of_zero_classes
      blocks.classOf
      (fun colour =>
        ‖secondPure (f (Fin.snoc left colour))‖ = level)
      term
      (fun first second heq => by
        have hnormFirst := (finiteValueClass_eq_iff
          (fun c => ‖firstPure (f (Fin.snoc left c))‖)
          first second).mp heq
        rw [hfirst.equalNorm_transfer P f firstPure secondPure
          hsecond (Fin.snoc left first) (Fin.snoc left second)
          hnormFirst])
      hzero
  · intro level _
    apply Finset.sum_eq_zero
    intro colour _
    by_cases hleft : f (Fin.snoc left colour) = 0
    · simp [(hsecond.zero_iff _).mpr hleft]
    · have hright : f (Fin.snoc right colour) = 0 := by
        by_contra hz
        exact hoverlap ⟨colour, hleft, hz⟩
      simp [(hsecond.zero_iff _).mpr hright]

/-- Two purifications satisfying the same intrinsic table tests agree
on the full Block Orthogonality condition. -/
theorem tableBlockOrthogonal_transfer_tableTests
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (firstPure secondPure : P.K → ℂ)
    (hfirst : PrimePurificationTableTests P n f firstPure)
    (hsecond : PrimePurificationTableTests P n f secondPure)
    (hBO : MagnitudeRowsBlockRankOne
        (fun assignment => firstPure (f assignment)) ∧
      ∀ left right : Fin n → Fin d,
        NonzeroRowProportional
            (fun colour => firstPure (f (Fin.snoc left colour)))
            (fun colour => firstPure (f (Fin.snoc right colour))) ∨
          ComplexBlockOrthogonal
            (fun colour => firstPure (f (Fin.snoc left colour)))
            (fun colour => firstPure (f (Fin.snoc right colour)))) :
    MagnitudeRowsBlockRankOne
        (fun assignment => secondPure (f assignment)) ∧
      ∀ left right : Fin n → Fin d,
        NonzeroRowProportional
            (fun colour => secondPure (f (Fin.snoc left colour)))
            (fun colour => secondPure (f (Fin.snoc right colour))) ∨
          ComplexBlockOrthogonal
            (fun colour => secondPure (f (Fin.snoc left colour)))
            (fun colour => secondPure (f (Fin.snoc right colour))) := by
  refine ⟨magnitudeRowsBlockRankOne_transfer_tableTests
    P f firstPure secondPure hfirst hsecond hBO.1, ?_⟩
  intro left right
  rcases hBO.2 left right with hprop | horth
  · left
    let sourceLeft : Fin d → P.K :=
      fun colour => f (Fin.snoc left colour)
    let sourceRight : Fin d → P.K :=
      fun colour => f (Fin.snoc right colour)
    let purifiedLeft : Fin d → ℂ :=
      fun colour => firstPure (f (Fin.snoc left colour))
    let purifiedRight : Fin d → ℂ :=
      fun colour => firstPure (f (Fin.snoc right colour))
    have hsourceNonzero : sourceLeft ≠ 0 ↔ sourceRight ≠ 0 :=
      (hfirst.row_nonzero_iff P f firstPure left).symm.trans
        ((NonzeroRowProportional.nonzero_iff
          purifiedLeft purifiedRight hprop).trans
          (hfirst.row_nonzero_iff P f firstPure right))
    by_cases hleft : sourceLeft ≠ 0
    · have hright := hsourceNonzero.mp hleft
      have hsourceProp :=
        (hfirst.nonzeroRowProportional_iff
          P f firstPure left right hleft hright).mpr hprop
      exact (hsecond.nonzeroRowProportional_iff
        P f secondPure left right hleft hright).mp
          hsourceProp
    · have hleftZero : sourceLeft = 0 := by
        simpa using hleft
      have hrightZero : sourceRight = 0 := by
        simpa using
          (fun hright : sourceRight ≠ 0 =>
            hleft (hsourceNonzero.mpr hright))
      refine ⟨1, one_ne_zero, ?_⟩
      intro colour
      have hzLeft := congrFun hleftZero colour
      have hzRight := congrFun hrightZero colour
      simp [(hsecond.zero_iff _).mpr hzLeft,
        (hsecond.zero_iff _).mpr hzRight]
  · right
    exact tableTests_complexBlockOrthogonal_transfer
      P f firstPure secondPure hfirst hsecond
      left right hBO.1 horth

/-- A table map satisfying the intrinsic tests is block-orthogonal
exactly when the table has a prime-coordinate singleton BO witness. -/
theorem primeSingletonBO_iff_tableTestsBO
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (htests : PrimePurificationTableTests P n f pure) :
    HasPrimePurifiedSingletonBO P f ↔
      (MagnitudeRowsBlockRankOne
          (fun assignment => pure (f assignment)) ∧
        ∀ left right : Fin n → Fin d,
          NonzeroRowProportional
              (fun colour => pure (f (Fin.snoc left colour)))
              (fun colour => pure (f (Fin.snoc right colour))) ∨
            ComplexBlockOrthogonal
              (fun colour => pure (f (Fin.snoc left colour)))
              (fun colour => pure (f (Fin.snoc right colour)))) := by
  constructor
  · intro hprime
    exact singletonPrimeBO_to_tableTests
      P f hprime pure htests
  · intro hBO
    obtain ⟨prime, hprime⟩ := exists_primeGroupPurification
      P (presentationComplexEmbedding P)
        (fun _ : Unit => n) (singletonRowFamily f)
    have hprimeTests : PrimePurificationTableTests
        P n f prime :=
      primeGroupPurification_component_tableTests
        P (fun _ : Unit => n) (singletonRowFamily f)
          prime hprime ()
    have hprimeBO := tableBlockOrthogonal_transfer_tableTests
      P f pure prime htests hprimeTests hBO
    exact ⟨prime, hprime, hprimeBO.1, hprimeBO.2⟩

/-- The prime singleton block orthogonality agrees with table block orthogonality. -/
theorem primeSingletonBO_iff_caiChenTableBO
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (htests : PrimePurificationTableTests P n f pure) :
    HasPrimePurifiedSingletonBO P f ↔
      CaiChenTableBO
        (fun assignment => pure (f assignment)) := by
  simpa only [CaiChenTableBO] using
    primeSingletonBO_iff_tableTestsBO P f pure htests

end SymPlGH.Problem
