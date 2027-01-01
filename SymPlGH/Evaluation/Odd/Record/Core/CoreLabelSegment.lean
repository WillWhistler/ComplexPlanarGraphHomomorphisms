module

public import SymPlGH.Evaluation.Odd.Record.LabelSegments

/-!
# A segment of labels given by descriptors

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37, and
that of the column of `J`), with the quotient lemma of Lemma 12.4 (the fibres of a
label congruence of a preserved relation, the label read at a complete assignment).

The labels of a segment of the support fold may be listed by descriptors, as functions of the context: first the
descriptors whose labels are read through the fibres of their values (`DescLabels.readP`, each with the list of the
codes of its values), then those whose labels are read inside the blocks only (`DescLabels.dirP`). Each descriptor gives
a label at the points of the context with a query program. The segment (`DescLabels.segment`) numbers the labels of the
read descriptors first: its readings are the read descriptors in order with their values (`segment_rdsP_run`), its
labels those of the descriptors (`segment_lab_read`, `segment_lab_dir`). Placed second among three segments, the fibre
of a value of a read descriptor follows the fibres of the first segment and of the values of the earlier read
descriptors (`fibreIdx_read`), and its relation is the domain where the label of the descriptor is the code of the value
(`rel_fibre_read`). The segment is congruent when the labels of its read descriptors are label congruences
(`segment_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (ltP ltP_run addP addP_run subP subP_run getDP getDP_run)

/-! ## The data of the descriptors -/

section Desc

variable {Context : Type} (bits : BitEncoding Context) (q r : ℕ) (arity : Context → ℕ) {Δ Θ : Type}
  (eΔ : BitEncoding Δ) (eΘ : BitEncoding Θ)

/-- **The labels of a segment given by descriptors**: the read descriptors of a context, read through the fibres of the
codes of their values, and the descriptors read inside the blocks only, each with its label at the points of the context
and a query program reading it, and defaults off the lists. -/
structure DescLabels where
  readP : Program Context (List Δ) bits (listBitEncoding eΔ)
  dirP : Program Context (List Θ) bits (listBitEncoding eΘ)
  valsProgram : Program Δ (List (Fin r)) eΔ (listBitEncoding (finBitEncoding r))
  labR : (x : Context) → Δ → (Fin (arity x) → Fin q) → Fin r
  labD : (x : Context) → Θ → (Fin (arity x) → Fin q) → Fin r
  queryR : Program ((Context × Δ) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits eΔ) (listBitEncoding (finBitEncoding q))) (finBitEncoding r)
  queryD : Program ((Context × Θ) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits eΘ) (listBitEncoding (finBitEncoding q))) (finBitEncoding r)
  readR : ∀ x d (a : Fin (arity x) → Fin q), queryR.run ((x, d), List.ofFn a) = labR x d a
  readD : ∀ x t (a : Fin (arity x) → Fin q), queryD.run ((x, t), List.ofFn a) = labD x t a
  dR : Δ
  dD : Θ

end Desc

/-! ## The segment of the descriptors -/

section Segment

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} (L : DescLabels bits q r arity eΔ eΘ)

/-- The labels of the descriptors: those of the read descriptors, then those of the others. -/
def DescLabels.lab (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) : Fin r :=
  if ℓ < (L.readP.run x).length then L.labR x ((L.readP.run x).getD ℓ L.dR) a
  else L.labD x ((L.dirP.run x).getD (ℓ - (L.readP.run x).length) L.dD) a

/-- The query program of the labels of the descriptors. -/
def DescLabels.queryP :
    Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r) :=
  let I := labelQueryBits bits q
  let x : Program _ Context I bits := (projectFirst _ _).comp (projectFirst _ _)
  let ℓ : Program _ ℕ I NB := (projectSecond _ _).comp (projectFirst _ _)
  let a : Program _ (List (Fin q)) I (listBitEncoding (finBitEncoding q)) := projectSecond _ _
  let nR : Program _ ℕ I NB := (lengthFramedList eΔ).comp (L.readP.comp x)
  ifProgram (ltP ℓ nR) (L.queryR.comp ((x.fanout (getDP ℓ (L.readP.comp x) L.dR)).fanout a))
    (L.queryD.comp ((x.fanout (getDP (subP ℓ nR) (L.dirP.comp x) L.dD)).fanout a))

/-- The query program of descriptor labels returns the label of the context at `ℓ` and the tuple. -/
theorem DescLabels.queryP_run (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) :
    L.queryP.run ((x, ℓ), List.ofFn a) = L.lab x ℓ a := by
  simp only [DescLabels.queryP, ifProgram_run, ltP_run, subP_run, getDP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lengthFramedList_run]
  unfold DescLabels.lab
  by_cases h : ℓ < (L.readP.run x).length
  · simp only [h, decide_true, ↓reduceIte]
    exact L.readR x _ a
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact L.readD x _ a

/-- The readings of the descriptors: the read descriptors in order with the codes of their values. -/
def DescLabels.rdsProgram : Program Context (List (ℕ × List (Fin r))) bits (readingsBits r) :=
  (mapFramedList ((projectFirst natBitEncoding eΔ).fanout (L.valsProgram.comp (projectSecond natBitEncoding eΔ)))).comp
    ((enumerateFramedList eΔ).comp L.readP)

/-- The readings program of descriptor labels returns the readings paired with their indices and
    values. -/
theorem DescLabels.rdsProgram_run (x : Context) :
    L.rdsProgram.run x = (L.readP.run x).mapIdx fun i d => (i, L.valsProgram.run d) := by
  simp only [DescLabels.rdsProgram, Program.comp_run, enumerateFramedList_run, mapFramedList_run]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_mapIdx]
  · intro n h₁ h₂
    simp [Program.fanout_run]

/-- The number of the labels of the descriptors. -/
def DescLabels.lenP : Program Context ℕ bits NB :=
  addP ((lengthFramedList eΔ).comp L.readP) ((lengthFramedList eΘ).comp L.dirP)

/-- The length program of descriptor labels returns the number of readings plus the number of
    directions. -/
theorem DescLabels.lenP_run (x : Context) :
    L.lenP.run x = (L.readP.run x).length + (L.dirP.run x).length := by
  simp only [DescLabels.lenP, addP_run, Program.comp_run, lengthFramedList_run]

/-- **The segment of the labels of the descriptors** (Section 12). -/
def DescLabels.segment : LabelSegment bits q r arity where
  lenP := L.lenP
  rdsProgram := L.rdsProgram
  lab := L.lab
  queryP := L.queryP
  read := L.queryP_run
  rds_lt := by
    intro x lv hlv
    rw [L.rdsProgram_run] at hlv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlv
    rw [List.length_mapIdx] at hi
    simp only [List.getElem_mapIdx, L.lenP_run]
    omega

/-- The length program of the segment of descriptor labels returns the number of readings plus the
    number of directions. -/
theorem DescLabels.segment_lenP_run (x : Context) :
    L.segment.lenP.run x = (L.readP.run x).length + (L.dirP.run x).length :=
  L.lenP_run x

/-- The readings program of the segment of descriptor labels returns the readings paired with their
    indices and values. -/
theorem DescLabels.segment_rdsP_run (x : Context) :
    L.segment.rdsProgram.run x = (L.readP.run x).mapIdx fun i d => (i, L.valsProgram.run d) :=
  L.rdsProgram_run x

/-- **The label of a read descriptor.** -/
theorem DescLabels.segment_lab_read (x : Context) {i : ℕ} (hi : i < (L.readP.run x).length)
    (a : Fin (arity x) → Fin q) : L.segment.lab x i a = L.labR x (L.readP.run x)[i] a := by
  change L.lab x i a = _
  unfold DescLabels.lab
  rw [ite_eq_left hi, List.getD_eq_getElem _ _ hi]

/-- **The label of a descriptor read inside the blocks only.** -/
theorem DescLabels.segment_lab_dir (x : Context) {j : ℕ} (hj : j < (L.dirP.run x).length)
    (a : Fin (arity x) → Fin q) :
    L.segment.lab x ((L.readP.run x).length + j) a = L.labD x (L.dirP.run x)[j] a := by
  change L.lab x _ a = _
  unfold DescLabels.lab
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hj]

/-! ## The segment placed second -/

variable (W F : LabelSegment bits q r arity)

/-- **The fibre of a value of a read descriptor** of the segment placed second follows the fibres of the first segment
and of the values of the earlier read descriptors. -/
theorem DescLabels.fibreIdx_read (x : Context) {i : ℕ} (hi : i < (L.readP.run x).length) (k : ℕ) :
    fibreIdx (labelsRds W L.segment F x) ((W.rdsProgram.run x).length + i) k =
      (secondFibreBaseProgram W).run x + valueCount ((L.segment.rdsProgram.run x).take i) + k :=
  fibreIdx_second W L.segment F x (by rw [L.segment_rdsP_run, List.length_mapIdx]; exact hi.le) k

/-- **The relation of the fibre of a value of a read descriptor**: the domain where the label of the descriptor is the
code of the value. -/
theorem DescLabels.rel_fibre_read (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context)
    (base : ℕ → (Fin (arity x) → Fin q) → Prop) {i k : ℕ} (hi : i < (L.readP.run x).length)
    (hk : k < (L.valsProgram.run (L.readP.run x)[i]).length) (z : Fin (arity x) → Fin q) :
    FoldRel (D x) base (labelsLab W L.segment F x) (fibreDefs id (labelsRds W L.segment F x))
        (fibreIdx (labelsRds W L.segment F x) ((W.rdsProgram.run x).length + i) k) z ↔
      D x z ∧ L.labR x (L.readP.run x)[i] z = (L.valsProgram.run (L.readP.run x)[i])[k] := by
  have hK : i < (L.segment.rdsProgram.run x).length := by rw [L.segment_rdsP_run, List.length_mapIdx]; exact hi
  have hS : i < (shiftReadings (W.lenP.run x) (L.segment.rdsProgram.run x)).length := by
    rw [length_shiftReadings]; exact hK
  have hget : (labelsRds W L.segment F x)[(W.rdsProgram.run x).length + i]'(by
      rw [labelsRds, List.length_append, List.length_append]; omega) =
      (i + W.lenP.run x, L.valsProgram.run (L.readP.run x)[i]) := by
    have e₁ : (labelsRds W L.segment F x)[(W.rdsProgram.run x).length + i]'(by
        rw [labelsRds, List.length_append, List.length_append]; omega) =
        (shiftReadings (W.lenP.run x) (L.segment.rdsProgram.run x))[i] := by
      unfold labelsRds
      rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    rw [e₁]
    simp only [shiftReadings, List.getElem_map, L.segment_rdsP_run, List.getElem_mapIdx]
  have hlen : (W.rdsProgram.run x).length + i < (labelsRds W L.segment F x).length := by
    rw [labelsRds, List.length_append, List.length_append]; omega
  have hk' : k < ((labelsRds W L.segment F x)[(W.rdsProgram.run x).length + i]).2.length := by
    rw [hget]; exact hk
  rw [foldRel_fibreDefs id (D x) base (labelsLab W L.segment F x) (labelsRds W L.segment F x) hlen hk' z]
  have hv : ((labelsRds W L.segment F x)[(W.rdsProgram.run x).length + i]).2[k]'hk' =
      (L.valsProgram.run (L.readP.run x)[i])[k] := by
    simp only [hget]
  have hl : (labelsRds W L.segment F x)[(W.rdsProgram.run x).length + i].1 = W.lenP.run x + i := by
    rw [hget]
    exact Nat.add_comm _ _
  have hlt : i < L.segment.lenP.run x := by rw [L.segment_lenP_run]; omega
  rw [hv, hl, labelsLab_second W L.segment F x hlt, L.segment_lab_read x hi]
  rfl

/-- **The segment of the descriptors is congruent** when the labels of its read descriptors are label congruences. -/
theorem DescLabels.segment_congruent {op : Fin q → Fin q → Fin q → Fin q}
    {D : (x : Context) → (Fin (arity x) → Fin q) → Prop}
    (h : ∀ x, ∀ d ∈ L.readP.run x, LabelCongruence op (D x) (L.labR x d)) : L.segment.Congruent op D := by
  intro x lv hlv
  rw [L.segment_rdsP_run] at hlv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlv
  rw [List.length_mapIdx] at hi
  simp only [List.getElem_mapIdx]
  have e : L.segment.lab x i = L.labR x (L.readP.run x)[i] := funext fun a => L.segment_lab_read x hi a
  rw [e]
  exact h x _ (List.getElem_mem hi)

end Segment

end SymPlGH.Evaluation.Odd.Record
