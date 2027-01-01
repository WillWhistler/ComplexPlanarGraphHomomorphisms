module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherSlopeRows
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWHomogeneousLagrangeProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# The diagonal interpolation query and readout

A printed batch of three finisher columns determines one label and an
ordered list of starter indices. The same list controls the construction
of planar queries and the pairing of their answers with diagonal weights.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable {d : ℕ} {Source Target : Type}

/-- A costed column batch and one actual query for a chosen finisher
and starter. The exact value law is required on every eligible original
column row. -/
structure GuoWilliamsDiagonalQueryFamily (P : Presentation d)
    (sourceEncoding : BitEncoding Source) (targetEncoding : BitEncoding Target)
    (targetValue : Target → P.K) where
  degree : Source → ℕ
  coefficient : (source : Source) → Fin (degree source + 1) → P.K
  columnProgram : Program Source (GuoWilliamsFinisherSlopeBatch P)
    sourceEncoding (guoWilliamsFinisherSlopeBatchEncoding P)
  count : ∀ source, (columnProgram.run source).1 = degree source + 1
  enough : ∀ source,
    let batch := columnProgram.run source
    let finite := (guoWilliamsFinisherFiniteSlopeRowsProgram P).run
    batch.1 ≤ (finite batch.2.1).length ∨
      batch.1 ≤ (finite batch.2.2.1).length ∨ batch.1 ≤ (finite batch.2.2.2).length
  queryEntry : Program ((Source × ℕ) × ℕ) Target
    (prodBitEncoding (prodBitEncoding sourceEncoding natBitEncoding) natBitEncoding)
    targetEncoding
  value : ∀ source label (row : GuoWilliamsFinisherSlopeRow P), label < 3 →
    row ∈ (let batch := columnProgram.run source
      if label = 0 then batch.2.1 else if label = 1 then batch.2.2.1 else batch.2.2.2) →
    targetValue (queryEntry.run ((source, label), row.1)) =
      guoWilliamsDiagonalHomogeneousValue (coefficient source) row.2.2 row.2.1

variable (P : Presentation d)
variable {sourceEncoding : BitEncoding Source} {targetEncoding : BitEncoding Target}
variable {targetValue : Target → P.K}

/-- The fixed target coordinates are ordered as denominator, numerator,
as in the physical column rows. -/
def GuoWilliamsDiagonalQueryFamily.targetPartition
    (family : GuoWilliamsDiagonalQueryFamily P sourceEncoding targetEncoding targetValue)
    (target : GuoWilliamsDiagonalCoordinates P) (source : Source) : P.K :=
  guoWilliamsDiagonalHomogeneousValue (family.coefficient source) target.2 target.1

def diagonalSelectedProgram
    (family : GuoWilliamsDiagonalQueryFamily P sourceEncoding targetEncoding targetValue) :
    Program Source (ℕ × GuoWilliamsFinisherSlopeRows P) sourceEncoding
      (guoWilliamsFinisherSlopeSelectionEncoding P) :=
  (guoWilliamsFinisherSelectSlopeBatchProgram P).comp family.columnProgram

def diagonalQueryRowProgram
    (family : GuoWilliamsDiagonalQueryFamily P sourceEncoding targetEncoding targetValue) :
    Program Source (List Target) sourceEncoding (listBitEncoding targetEncoding) := by
  let W := guoWilliamsFinisherSlopeRowEncoding P
  let L := listBitEncoding W
  let selected := diagonalSelectedProgram P family
  let tag := (projectFirst natBitEncoding L).comp selected
  let rows := (projectSecond natBitEncoding L).comp selected
  let print := family.queryEntry.comp
    ((projectFirst natBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P)).mapSecond
      (prodBitEncoding sourceEncoding natBitEncoding))
  exact (retainedWordRow print).comp (((Program.identity sourceEncoding).fanout tag).fanout rows)

theorem diagonalQueryRowProgram_run
    (family : GuoWilliamsDiagonalQueryFamily P sourceEncoding targetEncoding targetValue)
    (source : Source) :
    (diagonalQueryRowProgram P family).run source =
      let selected := (diagonalSelectedProgram P family).run source
      selected.2.map (fun row => family.queryEntry.run ((source, selected.1), row.1)) := by
  rfl

def diagonalSampleReadoutProgram :
    Program (GuoWilliamsDiagonalCoordinates P × (GuoWilliamsFinisherSlopeRows P × List P.K)) P.K
      (prodBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P)
        (prodBitEncoding (listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P))
          (listBitEncoding (valueBitEncoding P))))
      (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let A := listBitEncoding V
  let zip := zipFramedListsWithDefault C V 0
  let coordinates := mapFramedList (projectSecond natBitEncoding C)
  let samples := zip.comp (coordinates.mapFirst A)
  exact (guoWilliamsDiagonalReadoutProgram P).comp (samples.mapSecond C)

theorem diagonalSampleReadoutProgram_run
    (target : GuoWilliamsDiagonalCoordinates P) (rows : GuoWilliamsFinisherSlopeRows P)
    (answers : List P.K) (lengths : rows.length = answers.length) :
    (diagonalSampleReadoutProgram P).run (target, rows, answers) =
      (guoWilliamsDiagonalReadoutProgram P).run (target, (rows.map Prod.snd).zip answers) := by
  change (guoWilliamsDiagonalReadoutProgram P).run
    (target, (zipFramedListsWithDefault (guoWilliamsDiagonalCoordinatesEncoding P)
      (valueBitEncoding P) 0).run
        ((mapFramedList (projectSecond natBitEncoding
          (guoWilliamsDiagonalCoordinatesEncoding P))).run rows, answers)) = _
  rw [mapFramedList_run]
  change (guoWilliamsDiagonalReadoutProgram P).run
    (target, (zipFramedListsWithDefault (guoWilliamsDiagonalCoordinatesEncoding P)
      (valueBitEncoding P) 0).run (rows.map Prod.snd, answers)) = _
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq]
  simpa only [List.length_map] using lengths

def diagonalQueryReadoutProgram
    (family : GuoWilliamsDiagonalQueryFamily P sourceEncoding targetEncoding targetValue)
    (target : GuoWilliamsDiagonalCoordinates P) :
    Program (Source × List P.K) P.K
      (prodBitEncoding sourceEncoding (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let R := listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P)
  let A := listBitEncoding (valueBitEncoding P)
  let source := projectFirst sourceEncoding A
  let answers := projectSecond sourceEncoding A
  let rows := (projectSecond natBitEncoding R).comp ((diagonalSelectedProgram P family).comp source)
  exact (diagonalSampleReadoutProgram P).comp
    ((constant (prodBitEncoding sourceEncoding A) C target).fanout (rows.fanout answers))

theorem zip_map_diagonal_samples (rows : GuoWilliamsFinisherSlopeRows P)
    (answer : GuoWilliamsFinisherSlopeRow P → P.K) :
    (rows.map Prod.snd).zip (rows.map answer) = rows.map (fun row => (row.2, answer row)) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    simp [List.getElem_zip, List.getElem_map]

/-- Kowalczyk's diagonal interpolation as a standard-TM2 finite-query
reduction. The query family supplies the physical substitutions; the
selector and readout are constructed from the paid algebraic rows. -/
def GuoWilliamsDiagonalQueryFamily.finiteQuery
    (family : GuoWilliamsDiagonalQueryFamily P sourceEncoding targetEncoding targetValue)
    (target : GuoWilliamsDiagonalCoordinates P) :
    StructuredFiniteQuery sourceEncoding targetEncoding
      (valueBitEncoding P) (valueBitEncoding P)
      (family.targetPartition P target) targetValue where
  queries := (diagonalQueryRowProgram P family).run
  recover source answers := (diagonalQueryReadoutProgram P family target).run (source, answers)
  correct := by
    intro source
    let batch := family.columnProgram.run source
    let selected := (diagonalSelectedProgram P family).run source
    have ready := guoWilliamsFinisherSelectSlopeBatchProgram_ready P batch.1 batch.2.1
      batch.2.2.1 batch.2.2.2 (family.enough source)
    change selected.1 < 3 ∧ selected.2.length = batch.1 ∧ _ at ready
    obtain ⟨tag, size, different, legitimate⟩ := ready
    let cols := selected.2
    have dimension : cols.length = family.degree source + 1 :=
      size.trans (family.count source)
    let row (i : Fin (family.degree source + 1)) := cols.get (Fin.cast dimension.symm i)
    have rowList : List.ofFn row = cols := by
      simpa only [row, List.ofFn_get] using (List.ofFn_congr dimension cols.get).symm
    have member (i : Fin (family.degree source + 1)) : row i ∈ cols :=
      List.get_mem cols (Fin.cast dimension.symm i)
    have hdenom (i : Fin (family.degree source + 1)) : (row i).2.1 ≠ 0 :=
      (legitimate (row i) (member i)).1
    have hinj : Function.Injective (fun i : Fin (family.degree source + 1) =>
        (row i).2.2 / (row i).2.1) := by
      change (cols.map _).Nodup at different
      rw [← rowList, List.map_ofFn, List.nodup_ofFn] at different
      exact different
    let answer (r : GuoWilliamsFinisherSlopeRow P) :=
      targetValue (family.queryEntry.run ((source, selected.1), r.1))
    have answers : ∀ i : Fin (family.degree source + 1),
        answer (row i) = guoWilliamsDiagonalHomogeneousValue (family.coefficient source)
          (row i).2.2 (row i).2.1 := fun i =>
      family.value source selected.1 (row i) tag (legitimate (row i) (member i)).2
    rw [diagonalQueryRowProgram_run]
    change (diagonalSampleReadoutProgram P).run (target, cols, (cols.map _).map targetValue) = _
    rw [List.map_map]
    change (diagonalSampleReadoutProgram P).run (target, cols, cols.map answer) = _
    rw [diagonalSampleReadoutProgram_run P target cols _ (by simp), zip_map_diagonal_samples P,
      ← rowList, List.map_ofFn]
    change (guoWilliamsDiagonalReadoutProgram P).run
      (target, List.ofFn fun i => ((row i).2, answer (row i))) = _
    have correctAnswers :
        (fun i => ((row i).2, answer (row i))) =
          fun i => ((row i).2, guoWilliamsDiagonalHomogeneousValue (family.coefficient source)
            (row i).2.2 (row i).2.1) := funext fun i => congrArg ((row i).2, ·) (answers i)
    rw [correctAnswers]
    exact guoWilliamsDiagonalReadoutProgram_correct P (family.coefficient source)
      (fun i => (row i).2.1) (fun i => (row i).2.2) hdenom hinj target.2 target.1
  queryProgram := diagonalQueryRowProgram P family
  recoveryProgram := diagonalQueryReadoutProgram P family target
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- A printed query comes from the original selected finisher and a
row of its original input column. -/
theorem GuoWilliamsDiagonalQueryFamily.finiteQuery_mem_origin
    (family : GuoWilliamsDiagonalQueryFamily P sourceEncoding targetEncoding targetValue)
    (target : GuoWilliamsDiagonalCoordinates P) (source : Source) (output : Target)
    (member : output ∈ (family.finiteQuery P target).queries source) :
    ∃ (label : ℕ) (row : GuoWilliamsFinisherSlopeRow P), label < 3 ∧
      row ∈ (let batch := family.columnProgram.run source
        if label = 0 then batch.2.1 else if label = 1 then batch.2.2.1 else batch.2.2.2) ∧
      output = family.queryEntry.run ((source, label), row.1) := by
  let batch := family.columnProgram.run source
  let selected := (diagonalSelectedProgram P family).run source
  have ready := guoWilliamsFinisherSelectSlopeBatchProgram_ready P batch.1 batch.2.1
    batch.2.2.1 batch.2.2.2 (family.enough source)
  change selected.1 < 3 ∧ selected.2.length = batch.1 ∧ _ at ready
  obtain ⟨tag, _, _, eligible⟩ := ready
  change output ∈ (diagonalQueryRowProgram P family).run source at member
  rw [diagonalQueryRowProgram_run] at member
  obtain ⟨row, occurs, equality⟩ := List.mem_map.mp member
  exact ⟨selected.1, row, tag, (eligible row occurs).2, equality.symm⟩

end

end SymPlGH.Bridge
