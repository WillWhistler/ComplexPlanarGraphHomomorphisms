module

public import SymPlGH.Evaluation.Odd.Record.ReadingFibres
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The segments of the labels of the support fold

Section 12 with the quotient lemma of Section 12 (the fibres of a label congruence
of a preserved relation, the label read at a complete assignment). The labels of the support fold come in three
segments, all valued in one `Fin r`: the readings of the word tables, those of the island cores, in the order of the
tokens of their roots, and those of the other leaves with the root labels. A segment (`LabelSegment`) has its number
of labels and its readings (labels numbered from `0` in the segment, with the codes of their values) as programs of the
context, its labels at the points of the context, and a query program reading them.

The labels of three segments are numbered one after the other (`labelsLab`, read by `labelsQueryProgram`,
`labelsQueryProgram_run`), and so are their readings (`labelsRds`, `labelsRdsProgram`): a label of a segment is the label of the
segment at the label minus the labels before it (`labelsLab_first`, `labelsLab_second`, `labelsLab_third`). The fibres
of the readings of the three segments (`fibreDefs`) start with those of the first, then of the second from
`secondFibreBase`, then of the third from `thirdFibreBase` (`fibreIdx_second`, `fibreIdx_third`), and end at
`labelsFibreLenProgram` (`length_fibreDefs_labels`), all programs of the context. The labels of the readings of three
segments congruent on a domain (`LabelSegment.Congruent`) are congruent there (`labelsRds_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (ltP ltP_run addP addP_run subP subP_run appP appP_run)

/-! ## Segments -/

section Segments

variable {Context : Type} (bits : BitEncoding Context) (q r : ℕ) (arity : Context → ℕ)

/-- The encoding of the readings: labels with the codes of their values. -/
abbrev readingsBits : BitEncoding (List (ℕ × List (Fin r))) :=
  listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding (finBitEncoding r)))

/-- The encoding of a query of a label: a context, a label and a point. -/
abbrev labelQueryBits : BitEncoding ((Context × ℕ) × List (Fin q)) :=
  prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))

/-- **A segment of the labels of the support fold** (for Lemma 12.4): the number of its labels and its readings
(labels numbered from `0` in the segment, with the codes of their values) as programs of the context, its labels at the
points of the context, and a query program reading them at every point. -/
structure LabelSegment where
  lenP : Program Context ℕ bits NB
  rdsProgram : Program Context (List (ℕ × List (Fin r))) bits (readingsBits r)
  lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r
  queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r)
  read : ∀ x ℓ (a : Fin (arity x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = lab x ℓ a
  rds_lt : ∀ x, ∀ lv ∈ rdsProgram.run x, lv.1 < lenP.run x

variable {bits q r arity} in
/-- **The labels of the readings of a segment are label congruences** of an operation on a domain at every context
(Section 12): the condition under which the fibres of the readings are preserved and have witness frames. -/
def LabelSegment.Congruent (S : LabelSegment bits q r arity) (op : Fin q → Fin q → Fin q → Fin q)
    (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) : Prop :=
  ∀ x, ∀ lv ∈ S.rdsProgram.run x, LabelCongruence op (D x) (S.lab x lv.1)

end Segments

/-! ## Three segments numbered one after the other -/

section Labels

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (W K F : LabelSegment bits q r arity)

/-- **The labels of three segments numbered one after the other**: a label of the first segment, of the second after
the labels of the first, of the third after those of the first two. -/
def labelsLab (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) : Fin r :=
  if ℓ < W.lenP.run x then W.lab x ℓ a
  else if ℓ < W.lenP.run x + K.lenP.run x then K.lab x (ℓ - W.lenP.run x) a
  else F.lab x (ℓ - (W.lenP.run x + K.lenP.run x)) a

/-- On the first segment the combined labels are the labels of `W`. -/
theorem labelsLab_first (x : Context) {ℓ : ℕ} (hℓ : ℓ < W.lenP.run x) (a : Fin (arity x) → Fin q) :
    labelsLab W K F x ℓ a = W.lab x ℓ a := by
  simp only [labelsLab, hℓ, ↓reduceIte]

/-- On the second segment the combined labels are the labels of `K`, shifted by the length of `W`. -/
theorem labelsLab_second (x : Context) {ℓ : ℕ} (hℓ : ℓ < K.lenP.run x) (a : Fin (arity x) → Fin q) :
    labelsLab W K F x (W.lenP.run x + ℓ) a = K.lab x ℓ a := by
  simp only [labelsLab, show ¬ W.lenP.run x + ℓ < W.lenP.run x by omega,
    show W.lenP.run x + ℓ < W.lenP.run x + K.lenP.run x by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- On the third segment the combined labels are the labels of `F`, shifted by the lengths of `W` and `K`. -/
theorem labelsLab_third (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) :
    labelsLab W K F x (W.lenP.run x + K.lenP.run x + ℓ) a = F.lab x ℓ a := by
  simp only [labelsLab, show ¬ W.lenP.run x + K.lenP.run x + ℓ < W.lenP.run x by omega,
    show ¬ W.lenP.run x + K.lenP.run x + ℓ < W.lenP.run x + K.lenP.run x by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- **The query program of the labels of three segments**: the query of the segment of the label, at the label minus
the labels before the segment. -/
def labelsQueryProgram : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r) :=
  let I := labelQueryBits bits q
  let x : Program _ Context I bits := (projectFirst _ _).comp (projectFirst _ _)
  let ℓ : Program _ ℕ I NB := (projectSecond _ _).comp (projectFirst _ _)
  let a : Program _ (List (Fin q)) I (listBitEncoding (finBitEncoding q)) := projectSecond _ _
  let lW : Program _ ℕ I NB := W.lenP.comp x
  let lWK : Program _ ℕ I NB := addP lW (K.lenP.comp x)
  ifProgram (ltP ℓ lW) W.queryP (ifProgram (ltP ℓ lWK) (K.queryP.comp ((x.fanout (subP ℓ lW)).fanout a))
    (F.queryP.comp ((x.fanout (subP ℓ lWK)).fanout a)))

/-- **The query program reads the labels of the three segments.** -/
theorem labelsQueryProgram_run (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) :
    (labelsQueryProgram W K F).run ((x, ℓ), List.ofFn a) = labelsLab W K F x ℓ a := by
  simp only [labelsQueryProgram, ifProgram_run, ltP_run, addP_run, subP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]
  by_cases h₁ : ℓ < W.lenP.run x
  · simp only [h₁, decide_true, ↓reduceIte, labelsLab]
    exact W.read x ℓ a
  · by_cases h₂ : ℓ < W.lenP.run x + K.lenP.run x
    · simp only [h₁, h₂, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, labelsLab]
      exact K.read x _ a
    · simp only [h₁, h₂, decide_false, Bool.false_eq_true, ↓reduceIte, labelsLab]
      exact F.read x _ a

/-- The readings with their labels moved by `k`. -/
def shiftReadings (k : ℕ) (rds : List (ℕ × List (Fin r))) : List (ℕ × List (Fin r)) :=
  rds.map fun lv => (lv.1 + k, lv.2)

/-- **The readings of three segments numbered one after the other.** -/
def labelsRds (x : Context) : List (ℕ × List (Fin r)) :=
  W.rdsProgram.run x ++ shiftReadings (W.lenP.run x) (K.rdsProgram.run x) ++
    shiftReadings (W.lenP.run x + K.lenP.run x) (F.rdsProgram.run x)

/-- The readings of a program with their labels moved by a program. -/
def shiftReadingsProgram {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB)
    (rds : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) :
    Program I (List (ℕ × List (Fin r))) eI (readingsBits r) :=
  let eL := prodBitEncoding natBitEncoding (listBitEncoding (finBitEncoding r))
  let J := prodBitEncoding eL NB
  let body : Program ((ℕ × List (Fin r)) × ℕ) (ℕ × List (Fin r)) J eL :=
    (addP ((projectFirst _ _).comp (projectFirst _ _)) (projectSecond _ _)).fanout
      ((projectSecond _ _).comp (projectFirst _ _))
  (mapFramedList body).comp ((attachRetainedToFramedList eL NB).comp (rds.fanout k))

/-- The shift program shifts the computed readings by the computed offset. -/
theorem shiftReadingsProgram_run {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB)
    (rds : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) (i : I) :
    (shiftReadingsProgram k rds).run i = shiftReadings (k.run i) (rds.run i) := by
  simp only [shiftReadingsProgram, shiftReadings, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, List.map_map]
  rfl

/-- **The readings of three segments as a program.** -/
def labelsRdsProgram : Program Context (List (ℕ × List (Fin r))) bits (readingsBits r) :=
  appP (appP W.rdsProgram (shiftReadingsProgram W.lenP K.rdsProgram)) (shiftReadingsProgram (addP W.lenP K.lenP) F.rdsProgram)

/-- The program `labelsRdsProgram` computes the combined readings of the three segments. -/
theorem labelsRdsProgram_run (x : Context) : (labelsRdsProgram W K F).run x = labelsRds W K F x := by
  simp only [labelsRdsProgram, labelsRds, appP_run, shiftReadingsProgram_run, addP_run]

/-- The number of the values of the readings. -/
def valueCount (rds : List (ℕ × List (Fin r))) : ℕ := (rds.map fun lv => lv.2.length).sum

/-- The number of the values of the readings of a program, as a program. -/
def valueCountProgram {I : Type} {eI : BitEncoding I} (rds : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) :
    Program I ℕ eI NB :=
  naturalListSum.comp ((mapFramedList ((lengthFramedList _).comp (projectSecond _ _))).comp rds)

/-- The value count program counts the values of the computed readings. -/
theorem valueCountProgram_run {I : Type} {eI : BitEncoding I} (rds : Program I (List (ℕ × List (Fin r))) eI (readingsBits r))
    (i : I) : (valueCountProgram rds).run i = valueCount (rds.run i) := by
  simp only [valueCountProgram, valueCount, Program.comp_run, naturalListSum_run, mapFramedList_run]
  rfl

/-- The value count is additive in concatenation. -/
theorem valueCount_append (l₁ l₂ : List (ℕ × List (Fin r))) :
    valueCount (l₁ ++ l₂) = valueCount l₁ + valueCount l₂ := by
  simp only [valueCount, List.map_append, List.sum_append]

/-- Shifting readings keeps their value count. -/
theorem valueCount_shiftReadings (k : ℕ) (rds : List (ℕ × List (Fin r))) :
    valueCount (shiftReadings k rds) = valueCount rds := by
  simp only [valueCount, shiftReadings, List.map_map]
  rfl

/-- **The first fibre of the readings of the second segment**: after the domain, the empty union and the fibres of the
first segment. -/
def secondFibreBaseProgram : Program Context ℕ bits NB := addP (constant _ NB 2) (valueCountProgram W.rdsProgram)

/-- **The first fibre of the readings of the third segment**: after those of the first two. -/
def thirdFibreBaseProgram : Program Context ℕ bits NB :=
  addP (secondFibreBaseProgram W) (valueCountProgram K.rdsProgram)

/-- **The number of the definitions of the fibres of the readings of the three segments** (`L0`). -/
def labelsFibreLenProgram : Program Context ℕ bits NB := addP (thirdFibreBaseProgram W K) (valueCountProgram F.rdsProgram)

/-- The base of the second fibre segment is `2` plus the value count of the readings of `W`. -/
theorem secondFibreBaseProgram_run (x : Context) :
    (secondFibreBaseProgram W).run x = 2 + valueCount (W.rdsProgram.run x) := by
  simp only [secondFibreBaseProgram, addP_run, constant_run, valueCountProgram_run]

/-- The base of the third fibre segment is `2` plus the value counts of the readings of `W` and `K`. -/
theorem thirdFibreBaseProgram_run (x : Context) :
    (thirdFibreBaseProgram W K).run x = 2 + valueCount (W.rdsProgram.run x) + valueCount (K.rdsProgram.run x) := by
  simp only [thirdFibreBaseProgram, addP_run, secondFibreBaseProgram_run, valueCountProgram_run]

/-- The fibre definitions of the combined readings have the length computed by `labelsFibreLenProgram`. -/
theorem length_fibreDefs_labels (x : Context) :
    (fibreDefs id (labelsRds W K F x)).length = (labelsFibreLenProgram W K F).run x := by
  rw [length_fibreDefs, show ((labelsRds W K F x).map fun lv => lv.2.length).sum = valueCount (labelsRds W K F x)
    from rfl, labelsRds, valueCount_append, valueCount_append, valueCount_shiftReadings, valueCount_shiftReadings,
    labelsFibreLenProgram, addP_run, thirdFibreBaseProgram_run, valueCountProgram_run]
  omega

/-- The index of the value at `j` of the reading at `i` among the values of the readings. -/
theorem fibreIdx_eq (rds : List (ℕ × List (Fin r))) (i j : ℕ) :
    fibreIdx rds i j = 2 + valueCount (rds.take i) + j := by
  simp only [fibreIdx, valueCount]

/-- Shifting readings keeps their number. -/
theorem length_shiftReadings (k : ℕ) (rds : List (ℕ × List (Fin r))) :
    (shiftReadings k rds).length = rds.length := by
  simp only [shiftReadings, List.length_map]

/-- The value count of an initial segment of shifted readings is that of the unshifted segment. -/
theorem valueCount_take_shiftReadings (k i : ℕ) (rds : List (ℕ × List (Fin r))) :
    valueCount ((shiftReadings k rds).take i) = valueCount (rds.take i) := by
  rw [shiftReadings, ← List.map_take, ← shiftReadings, valueCount_shiftReadings]

/-- **The fibre of a value of a reading of the second segment** is at the first fibre of the second segment and the
index of the value among the values of the second segment. -/
theorem fibreIdx_second (x : Context) {i : ℕ} (hi : i ≤ (K.rdsProgram.run x).length) (j : ℕ) :
    fibreIdx (labelsRds W K F x) ((W.rdsProgram.run x).length + i) j =
      (secondFibreBaseProgram W).run x + valueCount ((K.rdsProgram.run x).take i) + j := by
  have hle : (W.rdsProgram.run x).length + i ≤
      (W.rdsProgram.run x ++ shiftReadings (W.lenP.run x) (K.rdsProgram.run x)).length := by
    rw [List.length_append, length_shiftReadings]
    omega
  rw [fibreIdx_eq, labelsRds, List.take_append_of_le_length hle, List.take_append, valueCount_append,
    List.take_of_length_le (by omega), Nat.add_sub_cancel_left, valueCount_take_shiftReadings,
    secondFibreBaseProgram_run]
  omega

/-- **The fibre of a value of a reading of the third segment** is at the first fibre of the third segment and the
index of the value among the values of the third segment. -/
theorem fibreIdx_third (x : Context) (i j : ℕ) :
    fibreIdx (labelsRds W K F x) ((W.rdsProgram.run x).length + (K.rdsProgram.run x).length + i) j =
      (thirdFibreBaseProgram W K).run x + valueCount ((F.rdsProgram.run x).take i) + j := by
  have hlen : (W.rdsProgram.run x).length + (K.rdsProgram.run x).length =
      (W.rdsProgram.run x ++ shiftReadings (W.lenP.run x) (K.rdsProgram.run x)).length := by
    rw [List.length_append, length_shiftReadings]
  rw [fibreIdx_eq, labelsRds, hlen, List.take_append, valueCount_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, valueCount_take_shiftReadings, thirdFibreBaseProgram_run, valueCount_append,
    valueCount_shiftReadings]
  omega

/-- **The labels of the readings of three congruent segments, numbered one after the other, are label
congruences.** -/
theorem labelsRds_congruent {op : Fin q → Fin q → Fin q → Fin q} {D : (x : Context) → (Fin (arity x) → Fin q) → Prop}
    (hW : W.Congruent op D) (hK : K.Congruent op D) (hF : F.Congruent op D) (x : Context) :
    ∀ lv ∈ labelsRds W K F x, LabelCongruence op (D x) (labelsLab W K F x lv.1) := by
  intro lv hlv
  rcases List.mem_append.mp hlv with hlv | hlv
  · rcases List.mem_append.mp hlv with hlv | hlv
    · have h := W.rds_lt x lv hlv
      have e : labelsLab W K F x lv.1 = W.lab x lv.1 := funext fun a => labelsLab_first W K F x h a
      rw [e]
      exact hW x lv hlv
    · obtain ⟨lv', hlv', rfl⟩ := List.mem_map.mp hlv
      have h := K.rds_lt x lv' hlv'
      have e : labelsLab W K F x (lv'.1 + W.lenP.run x) = K.lab x lv'.1 := funext fun a => by
        rw [Nat.add_comm]
        exact labelsLab_second W K F x h a
      rw [e]
      exact hK x lv' hlv'
  · obtain ⟨lv', hlv', rfl⟩ := List.mem_map.mp hlv
    have e : labelsLab W K F x (lv'.1 + (W.lenP.run x + K.lenP.run x)) = F.lab x lv'.1 := funext fun a => by
      rw [Nat.add_comm]
      exact labelsLab_third W K F x lv'.1 a
    rw [e]
    exact hF x lv' hlv'

end Labels

end SymPlGH.Evaluation.Odd.Record
