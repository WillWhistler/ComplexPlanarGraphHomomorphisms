module

public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalHigherPacket
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSelectedRepresentative

/-!
# Higher row packet at one exact scalar split

The physical table and scalar client refer to one original-marginal
split. Its packet equations need exact coordinates only there.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

theorem originalMarginal_selected_scale_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 = source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar source.val.1)
    (pre : Fin (originalMarginalPrefixArity P L
      source.val.1) → Fin d)
    (hsupport : OriginalMarginalRowSupported P L
      source.val.1 pre) :
    ∃ scale : P.K, scale ≠ 0 ∧
      ∀ colour : Fin d,
        (originalSplitMarginal P L source.val.1 hcount)
          (Fin.snoc pre colour) =
          scale * physicalRayVector P source.val.2
            (suppliedRayClassLabel P
              (prodBitEncoding (checkedRawCSPBitEncoding L)
                natBitEncoding)
              (originalMarginalCoordinateRowProgram P L scalar)
              fallback source pre) colour := by
  obtain ⟨scale, hscale, hcoordinate⟩ :=
    suppliedRayClassLabel_selected_physical_scale_at P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L)
      (originalMarginalCoordinateRowProgram P L scalar)
      fallback source
      (fun tuple _ => originalMarginalRowWriter_exact_of_valid
        P L scalar source.val.1 hcount tuple
          (hscalar tuple))
      pre hsupport
  refine ⟨scale, hscale, ?_⟩
  intro colour
  have hrow := originalSplitMarginal_row P L
    source.val.1 hcount pre
  have hpoint := hcoordinate colour
  rw [hrow] at hpoint
  exact hpoint

/-- A complete physical ray table yields a higher-row packet using
scalar exactness at its own original-marginal split. -/
noncomputable def originalMarginalHigherPacketAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 = source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar source.val.1) :
    LocalHigherRowPacket P
      (originalSplitMarginal P L source.val.1 hcount) := by
  classical
  let label :
      (Fin (originalMarginalPrefixArity P L
        source.val.1) → Fin d) → Option (Fin d) :=
    fun pre =>
      if OriginalMarginalRowSupported P L source.val.1 pre
      then some (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        fallback source pre)
      else none
  let scale :
      (Fin (originalMarginalPrefixArity P L
        source.val.1) → Fin d) → P.K :=
    fun pre =>
      if h : OriginalMarginalRowSupported P L source.val.1 pre
      then Classical.choose (originalMarginal_selected_scale_at
        P L scalar fallback source hcount hscalar pre h)
      else 0
  refine {
    label := label
    vector := physicalRayVector P source.val.2
    scale := scale
    row_zero := ?_
    row_some := ?_
  }
  · intro pre hnone colour
    have hunsupported :
        ¬ OriginalMarginalRowSupported P L
          source.val.1 pre := by
      intro hsupport
      simp [label, hsupport] at hnone
    have hzero : originalMarginalRowValue P L
        source.val.1 pre = 0 := by
      by_contra hnonzero
      exact hunsupported hnonzero
    rw [originalSplitMarginal_row P L
      source.val.1 hcount pre] at hzero
    exact congrFun hzero colour
  · intro pre classId hsome
    have hsupport : OriginalMarginalRowSupported
        P L source.val.1 pre := by
      by_contra hunsupported
      simp [label, hunsupported] at hsome
    have hclass :
        suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          fallback source pre = classId := by
      simpa [label, hsupport] using hsome
    have hscale := Classical.choose_spec
      (originalMarginal_selected_scale_at P L scalar
        fallback source hcount hscalar pre hsupport)
    change
      (if h : OriginalMarginalRowSupported P L
          source.val.1 pre then
        Classical.choose (originalMarginal_selected_scale_at
          P L scalar fallback source hcount hscalar pre h)
        else 0) ≠ 0 ∧ _
    simp only [dite_eq_left hsupport]
    refine ⟨hscale.1, ?_⟩
    intro colour
    simpa only [scale, dite_eq_left hsupport,
      hclass] using hscale.2 colour

/-- Numeric class membership of the local packet is the supported
ray-class fiber named by the supplied physical table. -/
theorem originalMarginalHigherPacket_at_label_iff
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 = source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar source.val.1)
    (pre : Fin (originalMarginalPrefixArity P L
      source.val.1) → Fin d)
    (classId : Fin d) :
    (originalMarginalHigherPacketAt P L scalar fallback
      source hcount hscalar).label pre = some classId ↔
      OriginalMarginalRowSupported P L source.val.1 pre ∧
        suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          fallback source pre = classId := by
  classical
  by_cases hsupport : OriginalMarginalRowSupported
    P L source.val.1 pre
  · simp [originalMarginalHigherPacketAt, hsupport]
  · simp [originalMarginalHigherPacketAt, hsupport]

end SymPlGH.Problem.CaiChen
