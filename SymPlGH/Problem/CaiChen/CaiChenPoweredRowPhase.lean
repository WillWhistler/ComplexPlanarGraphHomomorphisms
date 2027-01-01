module

public import SymPlGH.Core.ComplexPoweredRowBlocks
public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorStep
public import SymPlGH.Problem.Nonplanar.NonplanarRowRays
public import SymPlGH.Problem.CaiChen.CaiChenPrimePurifiedBlockBridge

/-!
# Finite relative phases from powered block orthogonality

The powered-row alternative of Liu–Meng Lemma 8.2 gives a common
torsion bound for the relative coordinate ratios of two overlapping
rows. The proof works in the complex embedding, where Hermitian
products are available, then reflects the resulting equality to the
presentation field. It does not require a conjugation endomorphism
of that field.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {d n : ℕ}

/-- If two rows have nonzero anchor entries and the same zero pattern, and for each power up to `d`
    their powered entries are proportional or orthogonal, then each relative row phase raised to
    the row detector step is `1`. -/
theorem relative_row_phase_of_powered_block_alternative
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (anchor : Fin d)
    (hanchorLeft : f (Fin.snoc left anchor) ≠ 0)
    (hanchorRight : f (Fin.snoc right anchor) ≠ 0)
    (hsameZero : ∀ colour,
      f (Fin.snoc left colour) = 0 ↔
        f (Fin.snoc right colour) = 0)
    (hpowered : ∀ power : ℕ, 0 < power → power ≤ d →
      (∃ scalar : ℂ,
        ∀ colour : Fin d,
          presentationComplexEmbedding P
              (f (Fin.snoc right colour)) ^ power =
            scalar *
              presentationComplexEmbedding P
                (f (Fin.snoc left colour)) ^ power) ∨
      ComplexBlockOrthogonal
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc left colour)) ^ power)
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc right colour)) ^ power)) :
    ∀ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 →
      ((f (Fin.snoc right colour) /
          f (Fin.snoc left colour)) /
        (f (Fin.snoc right anchor) /
          f (Fin.snoc left anchor))) ^
        CaiChen.rowDetectorStep d = 1 := by
  let embedding := presentationComplexEmbedding P
  let first : Fin d → ℂ :=
    fun colour => embedding (f (Fin.snoc left colour))
  let second : Fin d → ℂ :=
    fun colour => embedding (f (Fin.snoc right colour))
  let support := nonplanarRowSupport f left
  let radius : ℝ := ‖first anchor‖
  let block : Finset (Fin d) :=
    Finset.univ.filter (fun colour => ‖first colour‖ = radius)
  have hanchor : anchor ∈ support :=
    (mem_nonplanarRowSupport f left anchor).mpr hanchorLeft
  have hfirst (colour : Fin d) (hcolour : colour ∈ support) :
      first colour ≠ 0 :=
    (map_ne_zero embedding).mpr
      ((mem_nonplanarRowSupport f left colour).mp hcolour)
  have hsecond (colour : Fin d) (hcolour : colour ∈ support) :
      second colour ≠ 0 := by
    apply (map_ne_zero embedding).mpr
    intro hz
    exact ((mem_nonplanarRowSupport f left colour).mp hcolour)
      ((hsameZero colour).mpr hz)
  have hradius : 0 < radius :=
    norm_pos_iff.mpr ((map_ne_zero embedding).mpr hanchorLeft)
  have hblock : block.Nonempty := by
    exact ⟨anchor, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl⟩⟩
  have hblockNonzero (colour : Fin d) (hcolour : colour ∈ block) :
      (first colour * star (second colour)) ≠ 0 := by
    have hnorm : ‖first colour‖ = radius :=
      (Finset.mem_filter.mp hcolour).2
    have hleft : first colour ≠ 0 := by
      intro hz
      have hzero : radius = 0 := by
        rw [hz, norm_zero] at hnorm
        exact hnorm.symm
      exact hradius.ne' hzero
    have hsourceLeft : f (Fin.snoc left colour) ≠ 0 := by
      intro hz
      exact hleft (by simp [first, hz])
    have hsourceRight : f (Fin.snoc right colour) ≠ 0 := by
      intro hz
      exact hsourceLeft ((hsameZero colour).mpr hz)
    exact mul_ne_zero hleft
      (star_ne_zero.mpr
        ((map_ne_zero embedding).mpr hsourceRight))
  have hsize : block.card ≤ d := by
    calc
      block.card ≤ (Finset.univ : Finset (Fin d)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  have hrows (power : ℕ) (hpower : 0 < power)
      (hbound : power ≤ d) :
      (∃ scalar : ℂ,
        ∀ colour ∈ support,
          second colour ^ power =
            scalar * first colour ^ power) ∨
      ComplexBlockOrthogonal
        (fun colour => first colour ^ power)
        (fun colour => second colour ^ power) := by
    rcases hpowered power hpower hbound with hprop | horth
    · left
      obtain ⟨scalar, hprop⟩ := hprop
      exact ⟨scalar, fun colour _ => hprop colour⟩
    · exact Or.inr horth
  have halternative := complex_poweredBlock_alternative
    first second radius hradius block support rfl d hrows
  have hphase := relative_row_phase_pow_of_block_alternative
    block support first second
    (fun colour => first colour * star (second colour))
    anchor hanchor hfirst hsecond d
    (CaiChen.rowDetectorStep d) hblock hblockNonzero
    hsize halternative
    (fun _ hpositive hbound =>
      CaiChen.dvd_rowDetectorStep hpositive hbound)
  intro colour hcolour
  apply embedding.injective
  simpa only [map_pow, map_div₀, map_one,
    first, second, embedding] using
      hphase colour
        ((mem_nonplanarRowSupport f left colour).mpr hcolour)

/-- Singleton prime-purified Block Orthogonality and the powered-row
alternative supply a phase certificate for one independent pair. The
common-support premise is explicit because it is the separate
block-rank-one consequence needed by the source-field phase formula. -/
theorem independentRowPhaseCertificate_of_poweredBlockOrthogonality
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
    (hsameZero : ∀ colour,
      f (Fin.snoc left colour) = 0 ↔
        f (Fin.snoc right colour) = 0)
    (hindependent : ¬ NonzeroRowProportional
      (fun colour => f (Fin.snoc left colour))
      (fun colour => f (Fin.snoc right colour)))
    (hrowAlternative :
      NonzeroRowProportional
          (fun colour => pure (f (Fin.snoc left colour)))
          (fun colour => pure (f (Fin.snoc right colour))) ∨
        ComplexBlockOrthogonal
          (fun colour => pure (f (Fin.snoc left colour)))
          (fun colour => pure (f (Fin.snoc right colour))))
    (hpowered : ∀ power : ℕ, 0 < power → power ≤ d →
      (∃ scalar : ℂ,
        ∀ colour : Fin d,
          presentationComplexEmbedding P
              (f (Fin.snoc right colour)) ^ power =
            scalar *
              presentationComplexEmbedding P
                (f (Fin.snoc left colour)) ^ power) ∨
      ComplexBlockOrthogonal
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc left colour)) ^ power)
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc right colour)) ^ power)) :
    Nonempty (RowDetectorPhaseCertificate
      P f left right (CaiChen.rowDetectorStep d)) := by
  obtain ⟨anchor, hanchorLeft, hanchorRight⟩ := hoverlap
  obtain ⟨blocks⟩ := primePurified_independentRows_intrinsicBlocks
    P f pure hpure left right hblock
      ⟨anchor, hanchorLeft, hanchorRight⟩
      hindependent hrowAlternative
  have hrelative := relative_row_phase_of_powered_block_alternative
    P f left right anchor hanchorLeft hanchorRight
      hsameZero hpowered
  obtain ⟨scalar, phase, hscalar, hsecond, hphase, _⟩ :=
    exists_global_relative_row_phase
      (fun colour => f (Fin.snoc left colour))
      (fun colour => f (Fin.snoc right colour))
      anchor hanchorLeft hanchorRight hsameZero
      (CaiChen.rowDetectorStep d) hrelative
  exact ⟨blocks.phaseCertificate P f left right
    (CaiChen.rowDetectorStep d)
    (CaiChen.rowDetectorStep_pos d)
    scalar phase hscalar hsecond hphase⟩

end SymPlGH.Problem
