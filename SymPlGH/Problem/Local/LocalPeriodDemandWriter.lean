module

public import SymPlGH.Problem.Local.LocalPeriodDemands
public import SymPlGH.Problem.ShoreBalanceProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceWriter
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# Demand words of a marked two-sorted graph

The fixed field labels supply their grades through a finite lookup.
The public incidence rows supply each degree. The writer retains the
actual bounded list of marks and computes the signed demand at each
numbered vertex before any edge copies are inserted.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP (zip_ofFn_pair)

abbrev LocalPeriodDemandWriter.Word := listBitEncoding natBitEncoding
open LocalPeriodDemandWriter
abbrev Rows_localPeriodDemandWriter := listBitEncoding Word
abbrev Demands := listBitEncoding intBitEncoding

def gradeAt {k : ℕ} (grade : Fin k → ℕ) (index : ℕ) : ℕ :=
  if h : index < k then grade ⟨index, h⟩ else 0

def markGradeSumProgram {k : ℕ} (grade : Fin k → ℕ) :
    Program (List ℕ) ℕ Word natBitEncoding :=
  naturalListSum.comp
    (mapFramedList (fixedFiniteValueTableProgram natBitEncoding natBitEncoding
      (List.range k) (gradeAt grade) 0))

private theorem markGradeSumProgram_run {k : ℕ} (grade : Fin k → ℕ) (marks : List (Fin k)) :
    (markGradeSumProgram grade).run (marks.map Fin.val) = (marks.map grade).sum := by
  simp only [markGradeSumProgram, Program.comp_run, mapFramedList_run, naturalListSum_run, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change (fixedFiniteValueTableProgram natBitEncoding natBitEncoding
    (List.range k) (gradeAt grade) 0).run i.val = _
  rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ i.val (List.mem_range.mpr i.isLt)]
  simp [gradeAt, i.isLt]

/-- The arithmetic at a vertex uses only division by a fixed gcd and
one multiplication by its fixed Bézout coefficient. -/
def periodBundleDemandProgram (order period : ℕ) (positive : 0 < order) :
    Program ℤ ℤ intBitEncoding intBitEncoding := by
  let d := order.gcd period
  have h : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left period positive).ne'
  let divided := (projectFirst intBitEncoding intBitEncoding).comp (fixedIntegerDivModProgram d h)
  let multiplier := constant intBitEncoding intBitEncoding ((period / d).gcdA (order / d))
  exact integerMultiplication.comp (multiplier.fanout divided)

/-- Running `periodBundleDemandProgram` on `difference` returns `periodBundleDemand order period
    difference`. -/
@[simp] theorem periodBundleDemandProgram_run (order period : ℕ) (positive : 0 < order)
    (difference : ℤ) :
    (periodBundleDemandProgram order period positive).run difference =
      periodBundleDemand order period difference := by
  simp [periodBundleDemandProgram, periodBundleDemand]

def vertexPeriodBundleDemandProgram {k : ℕ} (grade : Fin k → ℕ)
    (order period : ℕ) (positive : 0 < order) :
    Program (List ℕ × List ℕ) ℤ (prodBitEncoding Word Word) intBitEncoding := by
  let marks := (markGradeSumProgram grade).comp (projectFirst Word Word)
  let degree := (lengthFramedList natBitEncoding).comp (projectSecond Word Word)
  let difference := integerSubtraction.comp
    ((naturalToInteger.comp marks).fanout (naturalToInteger.comp degree))
  exact (periodBundleDemandProgram order period positive).comp difference

private theorem vertexPeriodBundleDemandProgram_run {k : ℕ} (grade : Fin k → ℕ)
    (order period : ℕ) (positive : 0 < order) (marks : List (Fin k)) (incidences : List ℕ) :
    (vertexPeriodBundleDemandProgram grade order period positive).run (marks.map Fin.val, incidences) =
      periodBundleDemand order period (((marks.map grade).sum : ℤ) - (incidences.length : ℤ)) := by
  simp [vertexPeriodBundleDemandProgram, markGradeSumProgram_run]

def shorePeriodBundleDemandRowsProgram {k : ℕ} (grade : Fin k → ℕ)
    (order period : ℕ) (positive : 0 < order) :
    Program (MarkRows × MarkRows) (List ℤ) (prodBitEncoding Rows_localPeriodDemandWriter Rows_localPeriodDemandWriter) Demands :=
  (mapFramedList (vertexPeriodBundleDemandProgram grade order period positive)).comp
    (zipFramedListsWithDefault Word Word [])

private theorem shorePeriodBundleDemandRowsProgram_run {k vertices : ℕ} (grade : Fin k → ℕ)
    (order period : ℕ) (positive : 0 < order)
    (marks : Fin vertices → List (Fin k)) (degree : Fin vertices → ℕ) :
    (shorePeriodBundleDemandRowsProgram grade order period positive).run
      (List.ofFn (fun v => (marks v).map Fin.val), List.ofFn (fun v => List.replicate (degree v) 0)) =
      List.ofFn (fun v => periodBundleDemand order period
        ((((marks v).map grade).sum : ℕ) - (degree v : ℤ))) := by
  have len : (List.ofFn (fun v => (marks v).map Fin.val)).length =
      (List.ofFn (fun v => List.replicate (degree v) 0)).length := by simp
  rw [shorePeriodBundleDemandRowsProgram, Program.comp_run,
    zipFramedListsWithDefault_eq_zip_of_length_eq Word Word [] _ _ len, zip_ofFn_pair]
  simp only [mapFramedList_run, List.map_ofFn, Function.comp_def,
    vertexPeriodBundleDemandProgram_run, List.length_replicate]

variable {l r : ℕ} {P : Presentation l r}

/-- The period demand word of a left vertex. -/
def FieldedInput.leftPeriodDemand (input : FieldedInput P) (R : ResiduePalette P)
    (period : ℕ) (v : Fin input.graph.val.leftVertices) : ℤ :=
  periodBundleDemand R.leftOrder period
    ((((input.leftMarks v).map R.left_grade).sum : ℕ) - (input.graph.val.leftDegree v : ℤ))

/-- The period demand word of a right vertex. -/
def FieldedInput.rightPeriodDemand (input : FieldedInput P) (R : ResiduePalette P)
    (period : ℕ) (v : Fin input.graph.val.rightVertices) : ℤ :=
  periodBundleDemand R.rightOrder period
    ((((input.rightMarks v).map R.right_grade).sum : ℕ) - (input.graph.val.rightDegree v : ℤ))

/-- The two arrays in the public order of the shores. -/
def FieldedInput.periodBundleDemands (input : FieldedInput P) (R : ResiduePalette P)
    (period : ℕ) : ShoreDemandInput :=
  (input.graph.val, List.ofFn (input.leftPeriodDemand R period),
    List.ofFn (input.rightPeriodDemand R period))

/-- Extract degrees and grade demands from the official marked word,
with the original graph preserved for the incidence solver. -/
def periodBundleDemandsProgram (R : ResiduePalette P) (period : ℕ) :
    Program (FieldedInput P) ShoreDemandInput (fieldedInputBits P) shoreDemandInputBits := by
  let unmarked := fieldedGraphProgram P
  let g := PlaneInput.publicToNumericProgram.comp unmarked
  let E := prodBitEncoding Rows_localPeriodDemandWriter Rows_localPeriodDemandWriter
  let markReader := (projectSecond publicInputBits E).comp (fieldedCanonicalRecordProgram P)
  let incidenceReader := (projectSecond publicInputBits E).comp
    (incidenceGaugeRecordProgram.comp unmarked)
  let readLeft := (projectFirst Rows_localPeriodDemandWriter Rows_localPeriodDemandWriter).comp markReader
  let readRight := (projectSecond Rows_localPeriodDemandWriter Rows_localPeriodDemandWriter).comp markReader
  let leftDegree := (projectFirst Rows_localPeriodDemandWriter Rows_localPeriodDemandWriter).comp incidenceReader
  let rightDegree := (projectSecond Rows_localPeriodDemandWriter Rows_localPeriodDemandWriter).comp incidenceReader
  let left := (shorePeriodBundleDemandRowsProgram R.left_grade R.leftOrder period R.leftPositive).comp
    (readLeft.fanout leftDegree)
  let right := (shorePeriodBundleDemandRowsProgram R.right_grade R.rightOrder period R.rightPositive).comp
    (readRight.fanout rightDegree)
  exact g.fanout (left.fanout right)

/-- The program computes the input's period bundle demands. -/
@[simp] theorem periodBundleDemandsProgram_run (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P) :
    (periodBundleDemandsProgram R period).run input = input.periodBundleDemands R period := by
  let left := shorePeriodBundleDemandRowsProgram R.left_grade R.leftOrder period R.leftPositive
  let right := shorePeriodBundleDemandRowsProgram R.right_grade R.rightOrder period R.rightPositive
  let g := (fieldedGraphProgram P).run input
  let marked := (fieldedCanonicalRecordProgram P).run input
  change (PlaneInput.publicToNumericProgram.run g,
    left.run (marked.2.1, (incidenceGaugeRecordProgram.run g).2.1),
    right.run (marked.2.2, (incidenceGaugeRecordProgram.run g).2.2)) = _
  simp only [g, marked, fieldedGraphProgram_run, fieldedCanonicalRecordProgram_run,
    incidenceGaugeRecordProgram_run, incidenceGaugeRecord,
    FieldedInput.publicRecord, GraphCode.leftIncidenceRows_eq_ofFn,
    GraphCode.rightIncidenceRows_eq_ofFn, left, right, shorePeriodBundleDemandRowsProgram_run,
    FieldedInput.periodBundleDemands]
  rfl

end SymPlGH.TwoSorted
