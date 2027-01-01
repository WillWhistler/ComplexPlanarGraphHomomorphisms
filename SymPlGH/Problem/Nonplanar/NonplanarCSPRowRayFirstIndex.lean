module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayCompareTotal
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# First matching original row ray in a supplied representative table

The candidate rows are physical input data. The program compares the
target with each candidate by the exact nonzero-ray machine and scans
the resulting Boolean list. It returns the table length if no ray
matches. A caller must separately establish that its representatives
cover the supported original-language rows.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Search a physical list of exact field rows for the first row on
the target's nonzero projective ray. -/
noncomputable def firstNonzeroRowRayIndexProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K × List (List P.K)) ℕ
      (prodBitEncoding
        (listBitEncoding P.bitEncoding)
        (listBitEncoding (listBitEncoding P.bitEncoding)))
      natBitEncoding := by
  let Row := listBitEncoding P.bitEncoding
  let Rows := listBitEncoding Row
  let Input := prodBitEncoding Row Rows
  let bits : Program (List P.K × List (List P.K))
      (List Bool) Input (listBitEncoding boolBitEncoding) :=
    retainedWordRow (fieldRowsSameNonzeroRayProgram P)
  let trueBit : Program (List P.K × List (List P.K))
      Bool Input boolBitEncoding :=
    constant Input boolBitEncoding true
  exact (firstIndexFramedList boolBitEncoding).comp
    (trueBit.fanout bits)

/-- The program returns the index of the first representative spanning the same nonzero ray as the
    target row, or the number of representatives when there is none. -/
@[simp] theorem firstNonzeroRowRayIndexProgram_run
    {d : ℕ} (P : Presentation d)
    (target : List P.K) (representatives : List (List P.K)) :
    (firstNonzeroRowRayIndexProgram P).run
      (target, representatives) =
        (representatives.map fun row =>
          (fieldRowsSameNonzeroRayProgram P).run
            (target, row)).idxOf true := by
  simp [firstNonzeroRowRayIndexProgram]

/-- A matching typed representative makes the physical search index
strictly smaller than the supplied table length. -/
theorem firstNonzeroRowRayIndexProgram_lt_of_match
    {d : ℕ} (P : Presentation d)
    (target : Fin d → P.K)
    (representatives : List (Fin d → P.K))
    (hmatch : ∃ row ∈ representatives,
      target ≠ 0 ∧ row ≠ 0 ∧
      projectiveRay P.K target = projectiveRay P.K row) :
    (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn target,
        representatives.map List.ofFn) < representatives.length := by
  obtain ⟨row, hrow, htarget, hnonzero, hray⟩ := hmatch
  rw [firstNonzeroRowRayIndexProgram_run]
  have hmem : true ∈
      (representatives.map List.ofFn).map fun row =>
        (fieldRowsSameNonzeroRayProgram P).run
          (List.ofFn target, row) := by
    apply List.mem_map.mpr
    refine ⟨List.ofFn row,
      List.mem_map.mpr ⟨row, hrow, rfl⟩, ?_⟩
    exact (fieldRowsSameNonzeroRayProgram_correct
      P target row).mpr ⟨htarget, hnonzero, hray⟩
  simpa only [List.length_map] using
    List.idxOf_lt_length_of_mem hmem

/-- At a successful index, the selected candidate has the same
nonzero projective ray as the typed target. -/
theorem firstNonzeroRowRayIndexProgram_selected
    {d : ℕ} (P : Presentation d)
    (target : Fin d → P.K)
    (representatives : List (Fin d → P.K))
    (hindex :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn target,
          representatives.map List.ofFn) < representatives.length) :
    target ≠ 0 ∧
      representatives[(firstNonzeroRowRayIndexProgram P).run
        (List.ofFn target,
          representatives.map List.ofFn)] ≠ 0 ∧
      projectiveRay P.K target =
        projectiveRay P.K
          representatives[(firstNonzeroRowRayIndexProgram P).run
            (List.ofFn target,
              representatives.map List.ofFn)] := by
  let bits := (representatives.map List.ofFn).map fun row =>
    (fieldRowsSameNonzeroRayProgram P).run
      (List.ofFn target, row)
  have hindexEq :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn target,
          representatives.map List.ofFn) = bits.idxOf true := by
    rfl
  have hindexBits :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn target,
          representatives.map List.ofFn) < bits.length := by
    simpa [bits] using hindex
  have htrue : bits[bits.idxOf true] = true := by
    exact List.getElem_idxOf (by simpa [hindexEq] using hindexBits)
  have hidx : bits.idxOf true < representatives.length := by
    rw [hindexEq] at hindex
    exact hindex
  have hidxMap : bits.idxOf true <
      (representatives.map List.ofFn).length := by
    simpa only [List.length_map] using hidx
  have hinner :
      (representatives.map List.ofFn)[bits.idxOf true]'hidxMap =
        List.ofFn (representatives[bits.idxOf true]'hidx) := by
    simp
  have houter :
      bits[bits.idxOf true] =
        (fieldRowsSameNonzeroRayProgram P).run
          (List.ofFn target,
            (representatives.map List.ofFn)[bits.idxOf true]'hidxMap) := by
    change ((representatives.map List.ofFn).map
      (fun row => (fieldRowsSameNonzeroRayProgram P).run
        (List.ofFn target, row)))[bits.idxOf true] = _
    exact List.getElem_map _
  have hcompare :
      (fieldRowsSameNonzeroRayProgram P).run
        (List.ofFn target,
          List.ofFn representatives[
            (firstNonzeroRowRayIndexProgram P).run
              (List.ofFn target,
                representatives.map List.ofFn)]) = true := by
    change (fieldRowsSameNonzeroRayProgram P).run
      (List.ofFn target,
        List.ofFn (representatives[bits.idxOf true]'hidx)) = true
    calc
      (fieldRowsSameNonzeroRayProgram P).run
          (List.ofFn target,
            List.ofFn (representatives[bits.idxOf true]'hidx)) =
        (fieldRowsSameNonzeroRayProgram P).run
          (List.ofFn target,
            (representatives.map List.ofFn)[bits.idxOf true]'hidxMap) := by
            rw [hinner]
      _ = bits[bits.idxOf true] := houter.symm
      _ = true := htrue
  exact (fieldRowsSameNonzeroRayProgram_correct P _ _).mp
    hcompare

/-- Equal nonzero target rays produce identical comparison bits and
therefore the same first class index in every typed representative
table, including tables with repeated rows. -/
theorem firstNonzeroRowRayIndexProgram_eq_of_ray_eq
    {d : ℕ} (P : Presentation d)
    (first second : Fin d → P.K)
    (representatives : List (Fin d → P.K))
    (hfirst : first ≠ 0) (hsecond : second ≠ 0)
    (hray : projectiveRay P.K first =
      projectiveRay P.K second) :
    (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn first,
        representatives.map List.ofFn) =
    (firstNonzeroRowRayIndexProgram P).run
      (List.ofFn second,
        representatives.map List.ofFn) := by
  rw [firstNonzeroRowRayIndexProgram_run,
    firstNonzeroRowRayIndexProgram_run]
  congr 1
  apply List.map_congr_left
  intro physical hphysical
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hphysical
  let left := (fieldRowsSameNonzeroRayProgram P).run
    (List.ofFn first, List.ofFn row)
  let right := (fieldRowsSameNonzeroRayProgram P).run
    (List.ofFn second, List.ofFn row)
  have hiff : left = true ↔ right = true := by
    rw [fieldRowsSameNonzeroRayProgram_correct,
      fieldRowsSameNonzeroRayProgram_correct]
    constructor
    · rintro ⟨_, hrow, hsame⟩
      exact ⟨hsecond, hrow, hray.symm.trans hsame⟩
    · rintro ⟨_, hrow, hsame⟩
      exact ⟨hfirst, hrow, hray.trans hsame⟩
  change left = right
  cases hleft : left <;> cases hright : right <;>
    simp_all

/-- If both searches succeed at the same index, their nonzero target
rays agree because they meet the same typed representative. -/
theorem firstNonzeroRowRayIndexProgram_ray_eq_of_index_eq
    {d : ℕ} (P : Presentation d)
    (first second : Fin d → P.K)
    (representatives : List (Fin d → P.K))
    (hfirst :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn first,
          representatives.map List.ofFn) <
        representatives.length)
    (hsecond :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn second,
          representatives.map List.ofFn) <
        representatives.length)
    (hequal :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn first,
          representatives.map List.ofFn) =
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn second,
          representatives.map List.ofFn)) :
    projectiveRay P.K first = projectiveRay P.K second := by
  obtain ⟨_, _, hfirstRay⟩ :=
    firstNonzeroRowRayIndexProgram_selected
      P first representatives hfirst
  obtain ⟨_, _, hsecondRay⟩ :=
    firstNonzeroRowRayIndexProgram_selected
      P second representatives hsecond
  simp only [hequal] at hfirstRay
  exact hfirstRay.trans hsecondRay.symm

end SymPlGH.Problem.CaiChen
