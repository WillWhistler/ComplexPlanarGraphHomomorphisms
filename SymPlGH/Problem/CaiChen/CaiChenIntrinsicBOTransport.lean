module

public import SymPlGH.Problem.CaiChen.CaiChenIntrinsicPurificationComparison

/-!
# Block Orthogonality across intrinsic purification maps

The intrinsic tests of a joint-family prime map suffice to receive
the block-rank-one and Hermitian clauses from a singleton prime map.
This is the mixed-family comparison used by the prime-coordinate
version of Liu–Meng Corollary 3.2.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d n : ℕ}

/-- Block rank one of the magnitude rows transfers along the table tests. -/
theorem magnitudeRowsBlockRankOne_transfer_tableTests
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (firstPure secondPure : P.K → ℂ)
    (hfirst : PrimePurificationTableTests P n f firstPure)
    (hsecond : PrimePurificationTableTests P n f secondPure)
    (hblock : MagnitudeRowsBlockRankOne
      (fun assignment => firstPure (f assignment))) :
    MagnitudeRowsBlockRankOne
      (fun assignment => secondPure (f assignment)) := by
  intro left right
  by_cases hoverlap : ∃ anchor : Fin d,
      f (Fin.snoc left anchor) ≠ 0 ∧
        f (Fin.snoc right anchor) ≠ 0
  · obtain ⟨anchor, hleftAnchor, hrightAnchor⟩ := hoverlap
    obtain ⟨scale, hscale, hnorm⟩ :=
      (hblock left right).resolve_right (by
        intro hdisjoint
        exact (Finset.disjoint_left.mp hdisjoint)
          ((mem_nonplanarRowSupport
            (fun assignment => firstPure (f assignment))
            left anchor).mpr
              (by intro hz
                  exact hleftAnchor
                    ((hfirst.zero_iff _).mp hz)))
          ((mem_nonplanarRowSupport
            (fun assignment => firstPure (f assignment))
            right anchor).mpr
              (by intro hz
                  exact hrightAnchor
                    ((hfirst.zero_iff _).mp hz))))
    have hsameZero : ∀ colour,
        f (Fin.snoc left colour) = 0 ↔
          f (Fin.snoc right colour) = 0 := by
      have hpureOverlap : ∃ colour : Fin d,
          firstPure (f (Fin.snoc left colour)) ≠ 0 ∧
            firstPure (f (Fin.snoc right colour)) ≠ 0 := by
        refine ⟨anchor, ?_, ?_⟩
        · intro hz
          exact hleftAnchor ((hfirst.zero_iff _).mp hz)
        · intro hz
          exact hrightAnchor ((hfirst.zero_iff _).mp hz)
      have hpureSame := hblock.sameZero_of_overlap
        left right hpureOverlap
      intro colour
      exact (hfirst.zero_iff _).symm.trans
        ((hpureSame colour).trans (hfirst.zero_iff _))
    let secondScale : ℝ :=
      ‖secondPure (f (Fin.snoc left anchor))‖ /
        ‖secondPure (f (Fin.snoc right anchor))‖
    have hleftAnchorNorm :
        0 < ‖secondPure (f (Fin.snoc left anchor))‖ :=
      norm_pos_iff.mpr (by
        intro hz
        exact hleftAnchor ((hsecond.zero_iff _).mp hz))
    have hrightAnchorNorm :
        0 < ‖secondPure (f (Fin.snoc right anchor))‖ :=
      norm_pos_iff.mpr (by
        intro hz
        exact hrightAnchor ((hsecond.zero_iff _).mp hz))
    left
    refine ⟨secondScale,
      div_pos hleftAnchorNorm hrightAnchorNorm, ?_⟩
    intro colour
    by_cases hleft : f (Fin.snoc left colour) = 0
    · have hright := (hsameZero colour).mp hleft
      simp [secondScale,
        (hsecond.zero_iff _).mpr hleft,
        (hsecond.zero_iff _).mpr hright]
    · have hright : f (Fin.snoc right colour) ≠ 0 := by
        intro hz
        exact hleft ((hsameZero colour).mpr hz)
      have hcrossFirst :
          ‖firstPure (f (Fin.snoc left colour))‖ *
              ‖firstPure (f (Fin.snoc right anchor))‖ =
            ‖firstPure (f (Fin.snoc left anchor))‖ *
              ‖firstPure (f (Fin.snoc right colour))‖ := by
        rw [hnorm colour, hnorm anchor]
        ring
      have hcrossSecond :=
        (hfirst.crossNorm_eq_iff_rootRatio
          left right colour anchor hleft hrightAnchor
            hleftAnchor hright).mp hcrossFirst
      have hcrossTarget :=
        (hsecond.crossNorm_eq_iff_rootRatio
          left right colour anchor hleft hrightAnchor
            hleftAnchor hright).mpr hcrossSecond
      dsimp [secondScale]
      calc
        ‖secondPure (f (Fin.snoc left colour))‖ =
            (‖secondPure (f (Fin.snoc left colour))‖ *
              ‖secondPure (f (Fin.snoc right anchor))‖) /
                ‖secondPure (f (Fin.snoc right anchor))‖ := by
          field_simp [(ne_of_gt hrightAnchorNorm)]
        _ = (‖secondPure (f (Fin.snoc left anchor))‖ *
              ‖secondPure (f (Fin.snoc right colour))‖) /
                ‖secondPure (f (Fin.snoc right anchor))‖ := by
          rw [hcrossTarget]
        _ = _ := by ring
  · right
    apply Finset.disjoint_left.mpr
    intro colour hleft hright
    have hleftPure :=
      (mem_nonplanarRowSupport
        (fun assignment => secondPure (f assignment))
        left colour).mp hleft
    have hrightPure :=
      (mem_nonplanarRowSupport
        (fun assignment => secondPure (f assignment))
        right colour).mp hright
    have hleftSource : f (Fin.snoc left colour) ≠ 0 := by
      intro hz
      exact hleftPure ((hsecond.zero_iff _).mpr hz)
    have hrightSource : f (Fin.snoc right colour) ≠ 0 := by
      intro hz
      exact hrightPure ((hsecond.zero_iff _).mpr hz)
    exact hoverlap ⟨colour, hleftSource, hrightSource⟩

private theorem hermitianBlock_of_rooted_tableTests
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
          f (Fin.snoc right anchor)) ^ order = 1)
    (hrooted : (∑ colour ∈ block,
      presentationComplexEmbedding P
          (f (Fin.snoc left colour) /
            f (Fin.snoc left anchor)) *
        star (presentationComplexEmbedding P
          (f (Fin.snoc right colour) /
            f (Fin.snoc right anchor)))) = 0) :
    (∑ colour ∈ block,
      pure (f (Fin.snoc left colour)) *
        star (pure (f (Fin.snoc right colour)))) = 0 := by
  let factor : ℂ :=
    pure (f (Fin.snoc left anchor)) *
      star (pure (f (Fin.snoc right anchor)))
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
  calc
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
    _ = 0 := by rw [hrooted, mul_zero]

private theorem primeSingleton_blockOrthogonal_transfer_tableTests
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (firstPure secondPure : P.K → ℂ)
    (hfirstPure : IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      (fun _ : Unit => n) (singletonRowFamily f) firstPure)
    (hsecond : PrimePurificationTableTests P n f secondPure)
    (left right : Fin n → Fin d)
    (hblock : MagnitudeRowsBlockRankOne
      (fun assignment => firstPure (f assignment)))
    (hoverlap : ∃ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 ∧
        f (Fin.snoc right colour) ≠ 0)
    (horth : ComplexBlockOrthogonal
      (fun colour => firstPure (f (Fin.snoc left colour)))
      (fun colour => firstPure (f (Fin.snoc right colour)))) :
    ComplexBlockOrthogonal
      (fun colour => secondPure (f (Fin.snoc left colour)))
      (fun colour => secondPure (f (Fin.snoc right colour))) := by
  obtain ⟨blocks, hclass⟩ :=
    primePurified_intrinsicBlocks_of_blockRankOne
      P f firstPure hfirstPure left right hblock hoverlap horth
  have hsameZero := primePurified_sameZero_of_blockRankOne_overlap
    P f firstPure hfirstPure left right hblock hoverlap
  obtain ⟨anchorOverlap, hleftOverlap, hrightOverlap⟩ := hoverlap
  have hcompatibleFirst := primeGroupPurification_rootCompatible
    P (presentationComplexEmbedding P) (fun _ : Unit => n)
      (singletonRowFamily f) firstPure hfirstPure
  obtain ⟨scale, hscale, hnorm⟩ :=
    (hblock left right).resolve_right (by
      intro hdisjoint
      exact (Finset.disjoint_left.mp hdisjoint)
        ((mem_nonplanarRowSupport
          (fun assignment => firstPure (f assignment))
          left anchorOverlap).mpr
            (hcompatibleFirst.2.1 ()
              (Fin.snoc left anchorOverlap) hleftOverlap))
        ((mem_nonplanarRowSupport
          (fun assignment => firstPure (f assignment))
          right anchorOverlap).mpr
            (hcompatibleFirst.2.1 ()
              (Fin.snoc right anchorOverlap) hrightOverlap)))
  let hfirst : PrimePurificationTableTests P n f firstPure :=
    primeGroupPurification_component_tableTests
      P (fun _ : Unit => n) (singletonRowFamily f)
        firstPure hfirstPure ()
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
      have hnormRight (colour : Fin d)
          (hcolour : blocks.classOf colour = classId) :
          ‖firstPure (f (Fin.snoc right colour))‖ =
            ‖firstPure (f (Fin.snoc right anchor))‖ := by
        have heq : blocks.classOf colour =
            blocks.classOf anchor :=
          hcolour.trans hanchorClass.symm
        rw [hclass] at heq
        have hnormLeft := (finiteValueClass_eq_iff
          (fun c => ‖firstPure (f (Fin.snoc left c))‖)
          colour anchor).mp heq
        rw [hnorm colour, hnorm anchor] at hnormLeft
        exact (mul_left_cancel₀ (ne_of_gt hscale)) hnormLeft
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
              f (Fin.snoc right anchor)) ^ order = 1 :=
        (primeGroupPurification_norm_eq_iff_rootRatio
          P (presentationComplexEmbedding P)
            (fun _ : Unit => n) (singletonRowFamily f)
            firstPure hfirstPure () ()
            (Fin.snoc right colour) (Fin.snoc right anchor)
            (hrightNonzero colour hcolour) hrightAnchor).mp
          (hnormRight colour
            (Finset.mem_filter.mp hcolour).2)
      have hrootedBlock :
          (∑ colour ∈ block,
            presentationComplexEmbedding P
                (f (Fin.snoc left colour) /
                  f (Fin.snoc left anchor)) *
              star (presentationComplexEmbedding P
                (f (Fin.snoc right colour) /
                  f (Fin.snoc right anchor)))) = 0 := by
        simpa only [block, Finset.sum_filter] using hrooted
      have hsum := hermitianBlock_of_rooted_tableTests
        P f secondPure hsecond left right block anchor
        hleftAnchor hrightAnchor hleftNonzero hrightNonzero
        hleftRoot hrightRoot hrootedBlock
      simpa only [block, Finset.sum_filter, term] using hsum
  exact sum_eq_zero_on_union_of_zero_classes
    blocks.classOf
    (fun colour =>
      ‖secondPure (f (Fin.snoc left colour))‖ = level)
    term
    (fun first second heq => by
      rw [hclass] at heq
      have hnormFirst := (finiteValueClass_eq_iff
        (fun c => ‖firstPure (f (Fin.snoc left c))‖)
          first second).mp heq
      rw [hfirst.equalNorm_transfer P f firstPure secondPure
        hsecond (Fin.snoc left first) (Fin.snoc left second)
        hnormFirst])
    hzero

/-- Any table map with the intrinsic prime tests inherits BO from a
singleton prime-coordinate BO witness for the same source table. -/
theorem singletonPrimeBO_to_tableTests
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hBO : HasPrimePurifiedSingletonBO P f)
    (secondPure : P.K → ℂ)
    (hsecond : PrimePurificationTableTests P n f secondPure) :
    MagnitudeRowsBlockRankOne
        (fun assignment => secondPure (f assignment)) ∧
      ∀ left right : Fin n → Fin d,
        NonzeroRowProportional
            (fun colour => secondPure (f (Fin.snoc left colour)))
            (fun colour => secondPure (f (Fin.snoc right colour))) ∨
          ComplexBlockOrthogonal
            (fun colour => secondPure (f (Fin.snoc left colour)))
            (fun colour => secondPure (f (Fin.snoc right colour))) := by
  obtain ⟨firstPure, hfirstPure, hblock, hrows⟩ := hBO
  let hfirst : PrimePurificationTableTests P n f firstPure :=
    primeGroupPurification_component_tableTests
      P (fun _ : Unit => n) (singletonRowFamily f)
        firstPure hfirstPure ()
  refine ⟨magnitudeRowsBlockRankOne_transfer_tableTests
    P f firstPure secondPure hfirst hsecond hblock, ?_⟩
  intro left right
  rcases hrows left right with hprop | horth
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
      simp [sourceLeft, sourceRight,
        (hsecond.zero_iff _).mpr hzLeft,
        (hsecond.zero_iff _).mpr hzRight]
  · right
    by_cases hoverlap : ∃ colour : Fin d,
        f (Fin.snoc left colour) ≠ 0 ∧
          f (Fin.snoc right colour) ≠ 0
    · exact primeSingleton_blockOrthogonal_transfer_tableTests
        P f firstPure secondPure hfirstPure hsecond
          left right hblock hoverlap horth
    · intro level _
      apply Finset.sum_eq_zero
      intro colour _
      by_cases hleft : f (Fin.snoc left colour) = 0
      · simp [(hsecond.zero_iff _).mpr hleft]
      · have hright : f (Fin.snoc right colour) = 0 := by
          by_contra hz
          exact hoverlap ⟨colour, hleft, hz⟩
        simp [(hsecond.zero_iff _).mpr hright]

end SymPlGH.Problem
