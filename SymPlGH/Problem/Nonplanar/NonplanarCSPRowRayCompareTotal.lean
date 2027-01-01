module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayPivotFind
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Total source-paid comparison of two exact marginal rows

The client builds each row's first nonzero pivot, rejects zero rows,
and compares the nonzero rows by exact pivot cancellation. Its input
is the two physical fixed-presentation coordinate rows; the machine
does not assume their projective class or a class-label oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A physical, total nonzero-ray equality test on two exact field
rows. Both zero rows are rejected, matching the Cai–Chen class
relation. -/
noncomputable def fieldRowsSameNonzeroRayProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K × List P.K) Bool
      (prodBitEncoding
        (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding))
      boolBitEncoding := by
  let L := listBitEncoding P.bitEncoding
  let I := prodBitEncoding L L
  let target : Program (List P.K × List P.K)
      (List P.K) I L := projectFirst L L
  let source : Program (List P.K × List P.K)
      (List P.K) I L := projectSecond L L
  let targetPivot : Program (List P.K × List P.K)
      ℕ I natBitEncoding :=
    (fieldRowFirstNonzeroProgram P).comp target
  let sourcePivot : Program (List P.K × List P.K)
      ℕ I natBitEncoding :=
    (fieldRowFirstNonzeroProgram P).comp source
  let domain : Program (List P.K × List P.K)
      ℕ I natBitEncoding :=
    constant I natBitEncoding d
  let targetNonzero : Program (List P.K × List P.K)
      Bool I boolBitEncoding :=
    lessThan.comp (targetPivot.fanout domain)
  let sourceNonzero : Program (List P.K × List P.K)
      Bool I boolBitEncoding :=
    lessThan.comp (sourcePivot.fanout domain)
  let comparable : Program (List P.K × List P.K)
      Bool I boolBitEncoding :=
    (fieldRowsProportionalAtProgram P).comp
      (sourcePivot.fanout (Program.identity I))
  let B := prodBitEncoding boolBitEncoding
    boolBitEncoding
  let both : Program
      ((Bool × Bool) × Bool) Bool
      (prodBitEncoding B boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain
      (prodBitEncoding B boolBitEncoding)
      boolBitEncoding
      (fun result =>
        result.1.1 && result.1.2 && result.2)
  exact both.comp
    ((targetNonzero.fanout sourceNonzero).fanout
      comparable)

/-- Two field rows are reported to span the same nonzero ray when both have a nonzero entry and
    they are proportional at the first pivot. -/
@[simp] theorem fieldRowsSameNonzeroRayProgram_run
    {d : ℕ} (P : Presentation d)
    (target source : List P.K) :
    (fieldRowsSameNonzeroRayProgram P).run
      (target, source) =
      (decide ((fieldRowFirstNonzeroProgram P).run
          target < d) &&
        decide ((fieldRowFirstNonzeroProgram P).run
          source < d) &&
        (fieldRowsProportionalAtProgram P).run
          ((fieldRowFirstNonzeroProgram P).run
            source, (target, source))) := by
  simp [fieldRowsSameNonzeroRayProgram]

/-- On typed `d`-coordinate rows, the complete physical program
decides equality of nonzero projective rays with no supplied pivot. -/
theorem fieldRowsSameNonzeroRayProgram_correct
    {d : ℕ} (P : Presentation d)
    (target source : Fin d → P.K) :
    (fieldRowsSameNonzeroRayProgram P).run
      (List.ofFn target,
        List.ofFn source) = true ↔
      target ≠ 0 ∧ source ≠ 0 ∧
        projectiveRay P.K target =
          projectiveRay P.K source := by
  rw [fieldRowsSameNonzeroRayProgram_run]
  simp only [Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨htargetIndex,
      hsourceIndex⟩, hcompare⟩
    have htarget :=
      (fieldRowFirstNonzeroProgram_lt_iff_ne_zero
        P target).mp htargetIndex
    have hsource :=
      (fieldRowFirstNonzeroProgram_lt_iff_ne_zero
        P source).mp hsourceIndex
    let pivot : Fin d :=
      ⟨(fieldRowFirstNonzeroProgram P).run
        (List.ofFn source), hsourceIndex⟩
    have hpivot : source pivot ≠ 0 :=
      fieldRowFirstNonzeroProgram_pivot_nonzero
        P source hsourceIndex
    exact ⟨htarget, hsource,
      (fieldRowsProportionalAtProgram_ray_iff
        P pivot target source hpivot htarget).mp
          hcompare⟩
  · rintro ⟨htarget, hsource, hray⟩
    have htargetIndex :=
      (fieldRowFirstNonzeroProgram_lt_iff_ne_zero
        P target).mpr htarget
    have hsourceIndex :=
      (fieldRowFirstNonzeroProgram_lt_iff_ne_zero
        P source).mpr hsource
    let pivot : Fin d :=
      ⟨(fieldRowFirstNonzeroProgram P).run
        (List.ofFn source), hsourceIndex⟩
    have hpivot : source pivot ≠ 0 :=
      fieldRowFirstNonzeroProgram_pivot_nonzero
        P source hsourceIndex
    exact ⟨⟨htargetIndex, hsourceIndex⟩,
      (fieldRowsProportionalAtProgram_ray_iff
        P pivot target source hpivot htarget).mpr
          hray⟩

end SymPlGH.Problem.CaiChen
