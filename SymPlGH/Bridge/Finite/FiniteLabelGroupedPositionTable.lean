module

public import SymPlGH.Complexity.Structured.FiniteLabelGroupedOccurrences
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Bridge.PaletteActual.PaletteActualNumericRouteRowTable
public import SymPlGH.Bridge.PermutationTableWordProgramCorrect
public import Mathlib.Data.List.NodupEquivFin

/-!
# Costed position table for grouped finite-label incidences

The grouped occurrence printer retains both source positions and labels.
Projecting the positions gives a source-paid numeric table. Its rows are a
permutation of the physical input positions, even when labels repeat.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured

/-- The numeric source-position row, ordered by the fixed finite labels. -/
noncomputable def finiteLabelGroupedPositionTableProgram (v : ℕ) :
    Program (List (Fin v)) (List ℕ)
      (listBitEncoding (finBitEncoding v))
      (listBitEncoding natBitEncoding) :=
  (mapFramedList
    (projectFirst natBitEncoding (finBitEncoding v))).comp
      (finiteLabelGroupedOccurrencesProgram v)

/-- The grouped position table program lists the positions of each label. -/
@[simp] theorem finiteLabelGroupedPositionTableProgram_run
    (v : ℕ) (incidence : List (Fin v)) :
    (finiteLabelGroupedPositionTableProgram v).run incidence =
      ((finiteLabelGroupedOccurrencesProgram v).run incidence).map
        Prod.fst := by
  rfl

/-- Every physical source position occurs exactly once in the numeric
table. No finite permutation is supplied as an input certificate. -/
theorem finiteLabelGroupedPositionTableProgram_perm
    (v : ℕ) (incidence : List (Fin v)) :
    List.Perm
      ((finiteLabelGroupedPositionTableProgram v).run incidence)
      (List.range incidence.length) := by
  rw [finiteLabelGroupedPositionTableProgram_run]
  have h := (finiteLabelGroupedOccurrencesProgram_perm v incidence).map
    (Prod.fst : ℕ × Fin v → ℕ)
  simpa only [List.map_map, Function.comp_def,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    List.ofFn_eq_map, List.map_coe_finRange_eq_range] using h

/-- A total numeric adjacent-word printer, including the empty
incidence row. The positive-width dependent word below is its typed
specialization. -/
noncomputable def finiteLabelGroupedNumericAdjacentWordProgram (v : ℕ) :
    Program (List (Fin v)) (List ℕ)
      (listBitEncoding (finBitEncoding v))
      (listBitEncoding natBitEncoding) :=
  adjacentWordFromFramedTable.comp
    (finiteLabelGroupedPositionTableProgram v)

/-- The grouped adjacent word program computes the numeric adjacency word. -/
@[simp] theorem finiteLabelGroupedNumericAdjacentWordProgram_run
    (v : ℕ) (incidence : List (Fin v)) :
    (finiteLabelGroupedNumericAdjacentWordProgram v).run incidence =
      adjacentWordFromFramedTable.run
        ((finiteLabelGroupedPositionTableProgram v).run
          incidence) :=
  rfl

/-- The adjacent word program sends the empty word to the empty word. -/
@[simp] theorem finiteLabelGroupedNumericAdjacentWordProgram_nil
    (v : ℕ) :
    (finiteLabelGroupedNumericAdjacentWordProgram v).run [] =
      [] := by
  simp [finiteLabelGroupedNumericAdjacentWordProgram,
    finiteLabelGroupedPositionTableProgram_run,
    finiteLabelGroupedOccurrencesProgram_run,
    adjacentWordFromFramedTable_run,
    SymPlGH.Complexity.TM2ThreadedListFold.stateAfter]

/-- Reverse the printed crossing word. Since every adjacent crossing
is involutive, this is the source-paid inverse route for the grouped
position table. -/
noncomputable def finiteLabelGroupedInverseNumericWordProgram (v : ℕ) :
    Program (List (Fin v)) (List ℕ)
      (listBitEncoding (finBitEncoding v))
      (listBitEncoding natBitEncoding) :=
  (reverseFramedList natBitEncoding).comp
    (finiteLabelGroupedNumericAdjacentWordProgram v)

/-- The grouped inverse word program computes the inverse numeric word. -/
@[simp] theorem finiteLabelGroupedInverseNumericWordProgram_run
    (v : ℕ) (incidence : List (Fin v)) :
    (finiteLabelGroupedInverseNumericWordProgram v).run incidence =
      ((finiteLabelGroupedNumericAdjacentWordProgram v).run
        incidence).reverse :=
  rfl

/-- The inverse word program sends the empty word to the empty word. -/
@[simp] theorem finiteLabelGroupedInverseNumericWordProgram_nil
    (v : ℕ) :
    (finiteLabelGroupedInverseNumericWordProgram v).run [] = [] := by
  simp

/-- A list that prints every bounded position exactly once is a
permutation table. This lemma also applies to other source-paid row
printers. -/
theorem exists_permutation_of_perm_range
    (width : ℕ) (row : List ℕ)
    (hrow : row.Perm (List.range width)) :
    ∃ permutation : Equiv.Perm (Fin width),
      row = List.ofFn (fun index : Fin width =>
        (permutation index).val) := by
  classical
  have hlength : row.length = width := by
    simpa using hrow.length_eq
  have hbound : ∀ value ∈ row, value < width := by
    intro value hvalue
    exact List.mem_range.mp ((hrow.mem_iff).mp hvalue)
  have hnodup : row.Nodup :=
    hrow.nodup_iff.mpr List.nodup_range
  let table : Fin width → Fin width := fun index =>
    ⟨row.get (Fin.cast hlength.symm index),
      hbound _ (List.get_mem _ _)⟩
  have hinjective : Function.Injective table := by
    intro first second heq
    have hget :
        row.get (Fin.cast hlength.symm first) =
          row.get (Fin.cast hlength.symm second) :=
      congrArg Fin.val heq
    have hindices := hnodup.get_inj_iff.mp hget
    apply Fin.ext
    simpa using congrArg Fin.val hindices
  have hsurjective : Function.Surjective table := by
    intro value
    have hmem : value.val ∈ row :=
      (hrow.mem_iff).mpr (List.mem_range.mpr value.isLt)
    obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hmem
    refine ⟨Fin.cast hlength index, ?_⟩
    apply Fin.ext
    simpa [table] using hindex
  let permutation : Equiv.Perm (Fin width) :=
    Equiv.ofBijective table ⟨hinjective, hsurjective⟩
  refine ⟨permutation, ?_⟩
  apply List.ext_get (by simpa using hlength)
  intro index hleft hright
  have hright' : index < width := by simpa using hright
  simp only [List.get_ofFn]
  change row.get ⟨index, hleft⟩ =
    (table ⟨index, hright'⟩).val
  rfl

/-- The positive-width incidence input has a proof-erased width
certificate. Zero-width inputs are handled by the identity schedule. -/
abbrev PositiveFiniteLabelIncidence (v : ℕ) :=
  {incidence : List (Fin v) // 0 < incidence.length}

/-- The bit encoding of `PositiveFiniteLabelIncidence v`. -/
noncomputable def positiveFiniteLabelIncidenceBitEncoding (v : ℕ) :
    BitEncoding (PositiveFiniteLabelIncidence v) :=
  BitEncoding.restrict
    (listBitEncoding (finBitEncoding v))
      (fun incidence => 0 < incidence.length)

theorem finiteLabelGroupedPositionTable_certified
    (v : ℕ) (incidence : PositiveFiniteLabelIncidence v) :
    ∃ n : ℕ, ∃ permutation : Equiv.Perm (Fin (n + 1)),
      (finiteLabelGroupedPositionTableProgram v).run incidence.val =
        List.ofFn (fun index : Fin (n + 1) =>
          (permutation index).val) := by
  let n := incidence.val.length - 1
  have hwidth : n + 1 = incidence.val.length := by
    dsimp [n]
    omega
  have hrow :
      ((finiteLabelGroupedPositionTableProgram v).run incidence.val).Perm
        (List.range (n + 1)) := by
    rw [hwidth]
    exact finiteLabelGroupedPositionTableProgram_perm v incidence.val
  obtain ⟨permutation, htable⟩ :=
    exists_permutation_of_perm_range (n + 1)
      ((finiteLabelGroupedPositionTableProgram v).run incidence.val)
      hrow
  exact ⟨n, permutation, htable⟩

/-- A standard TM2 prints the complete grouped numeric row and
certifies it as a finite permutation table. The proof has no encoded
payload. -/
noncomputable def finiteLabelGroupedCertifiedRowProgram (v : ℕ) :
    Program (PositiveFiniteLabelIncidence v)
      CertifiedNumericRouteRow
      (positiveFiniteLabelIncidenceBitEncoding v)
      certifiedNumericRouteRowBitEncoding :=
  ((finiteLabelGroupedPositionTableProgram v).restrictInput).certifyOutput
    (finiteLabelGroupedPositionTable_certified v)

/-- The certified row program computes the position table. -/
@[simp] theorem finiteLabelGroupedCertifiedRowProgram_run_val
    (v : ℕ) (incidence : PositiveFiniteLabelIncidence v) :
    ((finiteLabelGroupedCertifiedRowProgram v).run incidence).val =
      (finiteLabelGroupedPositionTableProgram v).run incidence.val :=
  rfl

end SymPlGH.Bridge
