module

public import SymPlGH.Problem.CaiChen.CaiChenEqualityFreeSupportRealization

/-!
# Support rectangles from block-rank-one purified rows

The block-rank-one clause of Cai–Chen Block Orthogonality says that
two nonzero magnitude rows are positively proportional or have
disjoint supports. Purification preserves zeros. These two facts give
the singleton-coordinate rectangularity used after the equality-free
support construction in Liu–Meng, arXiv:2608.14845, Corollary 7.3.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d n suffix : ℕ}

/-- The support-relevant block-rank-one clause for the final
coordinate rows of a complex table. The phase orthogonality clause
of Block Orthogonality is not used here. -/
def MagnitudeRowsBlockRankOne
    (f : (Fin (n + 1) → Fin d) → ℂ) : Prop :=
  ∀ x y : Fin n → Fin d,
    (∃ scale : ℝ, 0 < scale ∧
      ∀ colour : Fin d,
        ‖f (Fin.snoc x colour)‖ =
          scale * ‖f (Fin.snoc y colour)‖) ∨
    Disjoint (nonplanarRowSupport f x)
      (nonplanarRowSupport f y)

/-- Positive proportionality of magnitudes gives identical row
supports; the other block-rank-one branch gives disjoint supports. -/
theorem MagnitudeRowsBlockRankOne.rowSupports_equal_or_disjoint
    {f : (Fin (n + 1) → Fin d) → ℂ}
    (hblock : MagnitudeRowsBlockRankOne f)
    (x y : Fin n → Fin d) :
    nonplanarRowSupport f x = nonplanarRowSupport f y ∨
      Disjoint (nonplanarRowSupport f x)
        (nonplanarRowSupport f y) := by
  rcases hblock x y with ⟨scale, hscale, hproportional⟩ | hdisjoint
  · left
    ext colour
    simp only [mem_nonplanarRowSupport]
    have hnorm := hproportional colour
    constructor
    · intro hx
      have hxNorm : ‖f (Fin.snoc x colour)‖ ≠ 0 := by
        simpa using hx
      rw [hnorm] at hxNorm
      have hyNorm : ‖f (Fin.snoc y colour)‖ ≠ 0 :=
        (mul_ne_zero_iff.mp hxNorm).2
      simpa using hyNorm
    · intro hy
      have hyNorm : ‖f (Fin.snoc y colour)‖ ≠ 0 := by
        simpa using hy
      have hxNorm : ‖f (Fin.snoc x colour)‖ ≠ 0 := by
        rw [hnorm]
        exact mul_ne_zero (ne_of_gt hscale) hyNorm
      simpa using hxNorm
  · exact Or.inr hdisjoint

/-- Two rows with a common nonzero column have the same zero
coordinates under the magnitude block-rank-one condition. -/
theorem MagnitudeRowsBlockRankOne.sameZero_of_overlap
    {f : (Fin (n + 1) → Fin d) → ℂ}
    (hblock : MagnitudeRowsBlockRankOne f)
    (x y : Fin n → Fin d)
    (hoverlap : ∃ colour : Fin d,
      f (Fin.snoc x colour) ≠ 0 ∧
        f (Fin.snoc y colour) ≠ 0) :
    ∀ colour : Fin d,
      f (Fin.snoc x colour) = 0 ↔
        f (Fin.snoc y colour) = 0 := by
  rcases hblock.rowSupports_equal_or_disjoint x y with heq | hdisjoint
  · intro colour
    have hmem := congrArg (fun s : Finset (Fin d) => colour ∈ s) heq
    have hnonzero : f (Fin.snoc x colour) ≠ 0 ↔
        f (Fin.snoc y colour) ≠ 0 := by
      simpa only [mem_nonplanarRowSupport] using hmem.to_iff
    simpa using not_congr hnonzero
  · obtain ⟨colour, hx, hy⟩ := hoverlap
    exact False.elim ((Finset.disjoint_left.mp hdisjoint)
      ((mem_nonplanarRowSupport f x colour).mpr hx)
      ((mem_nonplanarRowSupport f y colour).mpr hy))

/-- A purification resource sufficient for the support part of
Block Orthogonality on every actual generated table. -/
def HasBlockRankOnePurifications
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) : Prop :=
  ∀ (arity : ℕ)
      (f : (Fin (arity + 1) → Fin d) → P.K),
    NonplanarRealizable L (arity + 1) f →
      ∃ purified : (Fin (arity + 1) → Fin d) → ℂ,
        (∀ assignment, f assignment ≠ 0 ↔
          purified assignment ≠ 0) ∧
        MagnitudeRowsBlockRankOne purified

/-- The row support of a relation when its final coordinate is
treated as the column. -/
noncomputable def lastColumnRelationRowSupport
    (relation : (Fin (n + 1) → Fin d) → Prop)
    (row : Fin n → Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun colour =>
    relation (Fin.snoc row colour))

/-- The support-relevant Block Orthogonality resource yields
equal-or-disjoint singleton-column rows for every equality-free
primitive-positive relation of generated supports. -/
theorem NonplanarPPRelation.lastColumnRows_equal_or_disjoint_of_blockRankOne
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hblock : HasBlockRankOnePurifications P L)
    {relation : (Fin (n + 1) → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L (n + 1) relation)
    (x y : Fin n → Fin d) :
    lastColumnRelationRowSupport relation x =
        lastColumnRelationRowSupport relation y ∨
      Disjoint (lastColumnRelationRowSupport relation x)
        (lastColumnRelationRowSupport relation y) := by
  obtain ⟨f, hf, hsupport⟩ :=
    hrelation.realizedSupport_charZero P L
  obtain ⟨purified, hzero, hpurified⟩ :=
    hblock n f hf
  have hrow (row : Fin n → Fin d) :
      lastColumnRelationRowSupport relation row =
        nonplanarRowSupport purified row := by
    ext colour
    simp only [lastColumnRelationRowSupport,
      Finset.mem_filter, Finset.mem_univ, true_and,
      mem_nonplanarRowSupport]
    exact (hsupport _).trans (hzero _)
  rw [hrow x, hrow y]
  exact hpurified.rowSupports_equal_or_disjoint x y

/-- Singleton-column rectangularity in the three-corners form. -/
theorem NonplanarPPRelation.lastColumn_rectangular_of_blockRankOne
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hblock : HasBlockRankOnePurifications P L)
    {relation : (Fin (n + 1) → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L (n + 1) relation) :
    IsRectangularBinary
      (fun (row : Fin n → Fin d) (colour : Fin d) =>
        relation (Fin.snoc row colour)) := by
  intro x y colour other hxc hyc hyo
  have hxMem : colour ∈
      lastColumnRelationRowSupport relation x := by
    simpa [lastColumnRelationRowSupport] using hxc
  have hyMem : colour ∈
      lastColumnRelationRowSupport relation y := by
    simpa [lastColumnRelationRowSupport] using hyc
  have hyOther : other ∈
      lastColumnRelationRowSupport relation y := by
    simpa [lastColumnRelationRowSupport] using hyo
  rcases hrelation.lastColumnRows_equal_or_disjoint_of_blockRankOne
      P L hblock x y with heq | hdisjoint
  · have hxOther : other ∈
        lastColumnRelationRowSupport relation x := by
      rw [heq]
      exact hyOther
    simpa [lastColumnRelationRowSupport] using hxOther
  · exact False.elim
      ((Finset.disjoint_left.mp hdisjoint) hxMem hyMem)

end SymPlGH.Problem
