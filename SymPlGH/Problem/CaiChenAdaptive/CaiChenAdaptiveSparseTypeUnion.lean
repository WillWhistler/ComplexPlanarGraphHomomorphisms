module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveMarginalTypeQuery

/-!
# Sparse weighted-ray child union

The physical Mal'tsev scanner lists only next values with a
supported continuation. An exhausted stack frame therefore stores
one exact weighted type row per scanned value, not necessarily one
row per domain element. If the scanner covers every nonzero actual
continuation, the union of those rows is the complete parent type.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- Returned physical rows correspond in order to the scanner's
next values, and each row is an exact weighted-ray child type. -/
def AreExactAdaptiveChildRows
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (values : List (Fin d))
    (rows : List (List (Fin d))) : Prop :=
  List.Forall₂
    (fun value row =>
      IsExactAdaptiveTypeRow P f registry
        (pre ++ [value]) row)
    values rows

/-- Every returned row has the exact child prefix of some scanned
value. -/
theorem AreExactAdaptiveChildRows.row
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (values : List (Fin d))
    (rows : List (List (Fin d)))
    (haligned : AreExactAdaptiveChildRows
      P f registry pre values rows)
    (row : List (Fin d))
    (hrow : row ∈ rows) :
    ∃ value ∈ values,
      IsExactAdaptiveTypeRow P f registry
        (pre ++ [value]) row := by
  induction haligned with
  | nil => cases hrow
  | @cons value first restValues restRows hfirst _ ih =>
      rcases List.mem_cons.mp hrow with
        rfl | htail
      · exact ⟨value, by simp, hfirst⟩
      · obtain ⟨other, hother, hexact⟩ := ih htail
        exact ⟨other, by simp [hother], hexact⟩

/-- Every scanned value has a returned exact child row. -/
theorem AreExactAdaptiveChildRows.value
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (values : List (Fin d))
    (rows : List (List (Fin d)))
    (haligned : AreExactAdaptiveChildRows
      P f registry pre values rows)
    (value : Fin d)
    (hvalue : value ∈ values) :
    ∃ row ∈ rows,
      IsExactAdaptiveTypeRow P f registry
        (pre ++ [value]) row := by
  induction haligned with
  | nil => cases hvalue
  | @cons first firstRow restValues restRows hfirst _ ih =>
      rcases List.mem_cons.mp hvalue with
        rfl | htail
      · exact ⟨firstRow, by simp, hfirst⟩
      · obtain ⟨row, hrow, hexact⟩ := ih htail
        exact ⟨row, by simp [hrow], hexact⟩

/-- Completed child rows remain aligned and exact when later
queries append new weighted rays to the registry. -/
theorem AreExactAdaptiveChildRows.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (pre : List (Fin d))
    (values : List (Fin d))
    (rows : List (List (Fin d)))
    (haligned : AreExactAdaptiveChildRows
      P f old pre values rows) :
    AreExactAdaptiveChildRows P f newer
      pre values rows := by
  induction haligned with
  | nil => exact .nil
  | @cons value row restValues restRows hrow _ ih =>
      exact .cons
        (hrow.of_registry_prefix P f old newer
          hprefix (pre ++ [value]) row)
        ih

/-- Exact child rows for the scanned values give an exact parent
row when every actual nonzero continuation is among those values.
The physical union program deduplicates numeric names. -/
theorem adaptiveSparseTypeUnionProgram_exact_parent
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (hlen : pre.length < n)
    (values : List (Fin d))
    (rows : List (List (Fin d)))
    (haligned : AreExactAdaptiveChildRows
      P f registry pre values rows)
    (hcover : ∀ tuple : Fin n → Fin d,
      nonplanarRowVector f tuple ≠ 0 →
      (List.ofFn tuple).take pre.length = pre →
      tuple ⟨pre.length, hlen⟩ ∈ values) :
    IsExactAdaptiveTypeRow P f registry pre
      ((typeUnionProgram d).run rows) ∧
    ((typeUnionProgram d).run rows).length ≤ d := by
  constructor
  · constructor
    · intro name hname
      obtain ⟨row, hrow, hmember⟩ :=
        (mem_typeUnionProgram_run d rows name).1 hname
      obtain ⟨value, _, hexact⟩ :=
        haligned.row P f registry pre
          values rows row hrow
      obtain ⟨hindex, tuple, hnonzero,
        hchildPrefix, hray⟩ :=
        hexact.1 name hmember
      have hparentPrefix :
          (List.ofFn tuple).take pre.length = pre := by
        have htaken := congrArg
          (List.take pre.length) hchildPrefix
        simpa [List.take_take,
          List.take_left] using htaken
      exact ⟨hindex, tuple, hnonzero,
        hparentPrefix, hray⟩
    · intro tuple hnonzero hparentPrefix
      let value := tuple ⟨pre.length, hlen⟩
      obtain ⟨row, hrow, hexact⟩ :=
        haligned.value P f registry pre
          values rows value
          (hcover tuple hnonzero hparentPrefix)
      have hchildPrefix :
          (List.ofFn tuple).take
            (pre ++ [value]).length =
              pre ++ [value] := by
        have htake := List.take_succ_eq_append_getElem
          (l := List.ofFn tuple)
          (i := pre.length)
          (by simpa using hlen)
        simpa [value, hparentPrefix] using htake
      obtain ⟨name, hname, hindex, hray⟩ :=
        hexact.2 tuple hnonzero hchildPrefix
      refine ⟨name, ?_, hindex, hray⟩
      exact (mem_typeUnionProgram_run d rows name).2
        ⟨row, hrow, hname⟩
  · have hnodup := typeUnionProgram_run_nodup d rows
    simpa using hnodup.length_le_card

end SymPlGH.Problem.CaiChen
