module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitScalarQuery
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalUnaryRayFrame

/-!
# Ray labels from a scalar exact at one split

The first matching representative is sound for a completed table
when the row writer is exact at that table's own context. Exactness
at unrelated contexts is not used by this semantic comparison.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Equality of numeric labels and equality of projective row rays
use row-writer exactness only at the table's current context. -/
theorem suppliedRayClassLabel_eq_iff_ray_eq_at
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (row : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d → P.K)
    (rowWriter : Program (Context × List (Fin d))
      (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding))
    (default : Fin d)
    (source : {source : RayClassTableContext P Context //
      IsCompleteRayClassTable P arity support row source})
    (hrow : ∀ tuple,
      support source.val.1 tuple →
        rowWriter.run (source.val.1, List.ofFn tuple) =
          List.ofFn (row source.val.1 tuple))
    (first second : Fin (arity source.val.1) → Fin d)
    (hfirst : support source.val.1 first)
    (hsecond : support source.val.1 second) :
    suppliedRayClassLabel P contextEncoding rowWriter
        default source first =
      suppliedRayClassLabel P contextEncoding rowWriter
        default source second ↔
      projectiveRay P.K (row source.val.1 first) =
        projectiveRay P.K (row source.val.1 second) := by
  obtain ⟨representatives, hphysical, hbounded,
    hcoverage⟩ := source.property
  obtain ⟨firstRepresentative, hfirstMem, hfirstNonzero,
    hfirstRepNonzero, hfirstRay⟩ :=
    hcoverage first hfirst
  obtain ⟨secondRepresentative, hsecondMem,
    hsecondNonzero, hsecondRepNonzero,
    hsecondRay⟩ := hcoverage second hsecond
  let firstIndex := (firstNonzeroRowRayIndexProgram P).run
    (List.ofFn (row source.val.1 first),
      representatives.map List.ofFn)
  let secondIndex := (firstNonzeroRowRayIndexProgram P).run
    (List.ofFn (row source.val.1 second),
      representatives.map List.ofFn)
  have hfirstIndex : firstIndex < representatives.length :=
    firstNonzeroRowRayIndexProgram_lt_of_match P
      (row source.val.1 first) representatives
      ⟨firstRepresentative, hfirstMem, hfirstNonzero,
        hfirstRepNonzero, hfirstRay⟩
  have hsecondIndex : secondIndex <
      representatives.length :=
    firstNonzeroRowRayIndexProgram_lt_of_match P
      (row source.val.1 second) representatives
      ⟨secondRepresentative, hsecondMem, hsecondNonzero,
        hsecondRepNonzero, hsecondRay⟩
  have hfirstRun :
      (suppliedRayClassIndexProgram P contextEncoding
        rowWriter).run
          (source.val, List.ofFn first) = firstIndex := by
    rw [suppliedRayClassIndexProgram_run,
      hrow first hfirst, hphysical]
  have hsecondRun :
      (suppliedRayClassIndexProgram P contextEncoding
        rowWriter).run
          (source.val, List.ofFn second) = secondIndex := by
    rw [suppliedRayClassIndexProgram_run,
      hrow second hsecond, hphysical]
  have hfirstVal :
      (suppliedRayClassLabel P contextEncoding rowWriter
        default source first).val = firstIndex := by
    simp [suppliedRayClassLabel, hfirstRun,
      hfirstIndex.trans_le hbounded]
  have hsecondVal :
      (suppliedRayClassLabel P contextEncoding rowWriter
        default source second).val = secondIndex := by
    simp [suppliedRayClassLabel, hsecondRun,
      hsecondIndex.trans_le hbounded]
  constructor
  · intro hlabels
    have hindices := congrArg Fin.val hlabels
    rw [hfirstVal, hsecondVal] at hindices
    exact firstNonzeroRowRayIndexProgram_ray_eq_of_index_eq
      P (row source.val.1 first)
      (row source.val.1 second) representatives
      hfirstIndex hsecondIndex hindices
  · intro hrays
    apply Fin.ext
    rw [hfirstVal, hsecondVal]
    exact firstNonzeroRowRayIndexProgram_eq_of_ray_eq
      P (row source.val.1 first)
      (row source.val.1 second) representatives
      hfirstNonzero hsecondNonzero hrays

/-- At the active original-marginal split, the checked local scalar
client suffices for the numeric ray-label comparison. -/
theorem originalMarginalSuppliedRayLabel_eq_iff_ray_eq_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 =
          source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar source.val.1)
    (first second : Fin
      (originalMarginalPrefixArity P L source.val.1) →
        Fin d)
    (hfirst : OriginalMarginalRowSupported P L
      source.val.1 first)
    (hsecond : OriginalMarginalRowSupported P L
      source.val.1 second) :
    suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source first =
      suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source second ↔
      projectiveRay P.K
        (originalMarginalRowValue P L source.val.1 first) =
        projectiveRay P.K
          (originalMarginalRowValue P L
            source.val.1 second) := by
  apply suppliedRayClassLabel_eq_iff_ray_eq_at P
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (originalMarginalPrefixArity P L)
    (OriginalMarginalRowSupported P L)
    (originalMarginalRowValue P L)
    (originalMarginalCoordinateRowProgram P L scalar)
    default source ?_ first second hfirst hsecond
  intro tuple _
  exact originalMarginalRowWriter_exact_of_valid
    P L scalar source.val.1 hcount tuple
      (hscalar tuple)

/-- Finite-type Type Partition transfers to the numeric labels of
the completed table using scalar exactness only at this split. -/
theorem originalMarginalSuppliedRayLabel_typePartition_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 =
          source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar source.val.1) :
    IsPrefixTypePartition
      (OriginalMarginalRowSupported P L source.val.1)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source) := by
  let base := source.val.1
  let arity := originalMarginalPrefixArity P L base
  let f := base.1.val.nonplanarMarginal L base.1.property
    (arity + 1) base.2 hcount
  have hreal : NonplanarRealizable L (arity + 1) f :=
    base.1.val.nonplanarMarginal_realizable L
      base.1.property (arity + 1) base.2 hcount
  have hrowEq (row : Fin arity → Fin d) :
      originalMarginalRowValue P L base row =
        nonplanarRowVector f row := by
    unfold originalMarginalRowValue
    split_ifs with h
    · rfl
    · exact False.elim (h hcount)
  have hlabel : ∀ first second : Fin arity → Fin d,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
      (suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          default source first =
        suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          default source second ↔
        nonplanarRowRayClass P f first =
          nonplanarRowRayClass P f second) := by
    intro first second hfirst hsecond
    have hfirstSupport :
        OriginalMarginalRowSupported P L base first := by
      change originalMarginalRowValue P L base first ≠ 0
      rw [hrowEq]
      exact hfirst
    have hsecondSupport :
        OriginalMarginalRowSupported P L base second := by
      change originalMarginalRowValue P L base second ≠ 0
      rw [hrowEq]
      exact hsecond
    have h := originalMarginalSuppliedRayLabel_eq_iff_ray_eq_at
      P L scalar default source hcount hscalar
      first second hfirstSupport hsecondSupport
    rw [hrowEq first, hrowEq second] at h
    constructor
    · intro hsame
      apply Subtype.ext
      exact h.mp hsame
    · intro hsame
      exact h.mpr (congrArg Subtype.val hsame)
  have hpartition :=
    certificate.isPrefixTypePartition_of_rayLabels
      P L f hreal
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source) hlabel
  have hsupportEq :
      OriginalMarginalRowSupported P L base =
        (fun row => nonplanarRowVector f row ≠ 0) := by
    funext row
    exact propext (by
      change (originalMarginalRowValue P L base row ≠ 0) ↔ _
      rw [hrowEq])
  change IsPrefixTypePartition
    (OriginalMarginalRowSupported P L base) _
  rw [hsupportEq]
  exact hpartition

end SymPlGH.Problem.CaiChen
