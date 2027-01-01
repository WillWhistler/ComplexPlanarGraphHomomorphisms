module

public import SymPlGH.Statement.FieldPivotCancelProgram
public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayPPRelation
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationFiniteQuery
public import SymPlGH.Problem.Nonplanar.NonplanarCSPAssignmentRealizable

/-!
# Source-paid comparison of exact original-language rows

Two rows in one fixed number-field presentation are proportional if
cancelling at a supplied nonzero source pivot leaves the zero row.
This program takes the actual encoded field entries; it does not
assume a class-label oracle or perform any marginal sum.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Compare an exact field row with a zero row of the same physical
length. The zero row is printed from the supplied row markers. -/
noncomputable def fieldRowZeroCheckProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K) Bool
      (listBitEncoding P.bitEncoding)
      boolBitEncoding := by
  classical
  let E := P.bitEncoding
  let L := listBitEncoding E
  let zero : Program P.K P.K E E :=
    constant E E 0
  let zeros : Program (List P.K) (List P.K)
      L L := mapFramedList zero
  exact (equalFramedLists E).comp
    ((Program.identity L).fanout zeros)

/-- The zero check succeeds exactly when the row is zero. -/
@[simp] theorem fieldRowZeroCheckProgram_eq_true_iff
    {d : ℕ} (P : Presentation d)
    (row : List P.K) :
    (fieldRowZeroCheckProgram P).run row = true ↔
      row = row.map fun _ => 0 := by
  classical
  simp [fieldRowZeroCheckProgram]
  change row = row.map (fun _ => 0) ↔
    row = List.replicate row.length 0
  simp

/-- Cancel a supplied source pivot by exact field division, then
compare the residual with a source-paid zero row. -/
noncomputable def fieldRowsProportionalAtProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × (List P.K × List P.K)) Bool
      (prodBitEncoding natBitEncoding
        (prodBitEncoding
          (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding)))
      boolBitEncoding :=
  (fieldRowZeroCheckProgram P).comp
    P.fieldPivotCancelProgram

/-- The proportionality test at a pivot succeeds exactly when the pivot cancellation of the two
    rows vanishes. -/
@[simp] theorem fieldRowsProportionalAtProgram_eq_true_iff
    {d : ℕ} (P : Presentation d)
    (pivot : ℕ) (target source : List P.K) :
    (fieldRowsProportionalAtProgram P).run
      (pivot, (target, source)) = true ↔
        P.fieldPivotCancelProgram.run
          (pivot, (target, source)) =
          (P.fieldPivotCancelProgram.run
            (pivot, (target, source))).map
              fun _ => 0 := by
  simp [fieldRowsProportionalAtProgram]

/-- On `d` exact original-language row coordinates, the physical
comparison is pointwise proportionality with the supplied pivot
ratio. The row values themselves may depend on the CSP instance. -/
theorem fieldRowsProportionalAtProgram_pointwise
    {d : ℕ} (P : Presentation d)
    (pivot : Fin d)
    (target source : Fin d → P.K) :
    (fieldRowsProportionalAtProgram P).run
      (pivot.val, (List.ofFn target,
        List.ofFn source)) = true ↔
      ∀ i : Fin d,
        target i =
          (target pivot / source pivot) *
            source i := by
  rw [fieldRowsProportionalAtProgram_eq_true_iff,
    P.fieldPivotCancelProgram_run]
  constructor
  · intro h i
    have hi : i.val < (List.ofFn target).length := by
      simp
    have hcell := congrArg
      (fun row : List P.K => row[i.val]?.getD 0) h
    simp at hcell
    exact sub_eq_zero.mp hcell
  · intro h
    apply List.ext_getElem
    · simp
    · intro i hi hzero
      simp only [List.getElem_mapIdx,
        List.getElem_map]
      have hi' : i < d := by simpa using hi
      simpa [hi'] using
        (sub_eq_zero.mpr (h ⟨i, hi'⟩))

/-- With a nonzero pivot in the source and a nonzero target, the
source-paid comparison decides equality of their actual projective
rays. The supplied pivot is a resource for this local comparison; its
selection is handled separately. -/
theorem fieldRowsProportionalAtProgram_ray_iff
    {d : ℕ} (P : Presentation d)
    (pivot : Fin d)
    (target source : Fin d → P.K)
    (hsourcePivot : source pivot ≠ 0)
    (htarget : target ≠ 0) :
    (fieldRowsProportionalAtProgram P).run
      (pivot.val, (List.ofFn target,
        List.ofFn source)) = true ↔
      projectiveRay P.K target =
        projectiveRay P.K source := by
  rw [fieldRowsProportionalAtProgram_pointwise]
  constructor
  · intro hpoint
    let scalar : P.K :=
      target pivot / source pivot
    have hscalar : scalar ≠ 0 := by
      intro hzero
      apply htarget
      funext i
      change target pivot / source pivot = 0
        at hzero
      simpa [hzero] using hpoint i
    have heq : target = scalar • source := by
      funext i
      simpa only [Pi.smul_apply, smul_eq_mul]
        using hpoint i
    rw [heq]
    exact projectiveRay_smul_nonzero
      P.K scalar hscalar source
  · intro hray
    obtain ⟨unit, hunit⟩ :=
      (projectiveRay_eq_iff P.K
        target source).mp hray
    have hpoint (i : Fin d) :
        source i = (unit : P.K) * target i := by
      have hi := congrFun hunit i
      simpa only [Units.smul_def, Pi.smul_apply,
        smul_eq_mul] using hi.symm
    have hunitNonzero : (unit : P.K) ≠ 0 :=
      Units.ne_zero unit
    have htargetPivot : target pivot ≠ 0 := by
      intro hzero
      apply hsourcePivot
      rw [hpoint pivot, hzero]
      simp
    have hratio :
        target pivot / source pivot =
          (unit : P.K)⁻¹ := by
      rw [hpoint pivot]
      field_simp [hunitNonzero, htargetPivot]
    intro i
    rw [hratio, hpoint i]
    simp [hunitNonzero]

end SymPlGH.Problem.CaiChen
