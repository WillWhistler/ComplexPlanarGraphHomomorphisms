module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativePinValue
public import SymPlGH.Problem.Nonplanar.NonplanarPinHeredity
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Paid extraction of a two-pin source

The source language is `((L.withPin 0).withPin 1)`.  This module
retains the original rows and prints the ordered zero- and one-pin
sites.  Repeated rows and repeated variable positions are retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuComplementPinnedExtract := natBitEncoding
abbrev BooleanCSPCaiFuComplementPinnedExtract.LN := listBitEncoding N_booleanCSPCaiFuComplementPinnedExtract
open BooleanCSPCaiFuComplementPinnedExtract
abbrev C_booleanCSPCaiFuComplementPinnedExtract := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuComplementPinnedExtract.LC := listBitEncoding C_booleanCSPCaiFuComplementPinnedExtract
abbrev Raw_booleanCSPCaiFuComplementPinnedExtract := RawInstance.complexityBitEncoding

/-- Retain original-language rows of a two-pin source. -/
def caiFuPinnedOldCode (baseLabelCount : ℕ) (source : RawInstance) : RawInstance :=
  { variableCount := source.variableCount,
    constraints := source.constraints.filter (fun row => row.label < baseLabelCount) }

/-- The ordered numeric sites of the pin at one source label. -/
def caiFuPinnedSites (label : ℕ) (source : RawInstance) : List ℕ :=
  (source.constraints.filter (fun row => row.label = label)).map
    (fun row => row.scope[0]?.getD 0)

/-- The paid raw projection of ordinary source rows. -/
noncomputable def caiFuPinnedOldCodeProgram (baseLabelCount : ℕ) :
    Program RawInstance RawInstance Raw_booleanCSPCaiFuComplementPinnedExtract Raw_booleanCSPCaiFuComplementPinnedExtract := by
  let selected : Program RawConstraint Bool C_booleanCSPCaiFuComplementPinnedExtract boolBitEncoding :=
    lessThan.comp (RawConstraint.labelProgram.fanout
      (constant C_booleanCSPCaiFuComplementPinnedExtract N_booleanCSPCaiFuComplementPinnedExtract baseLabelCount))
  let rows := (filterFramedList selected).comp RawInstance.constraintsFrameProgram
  let fields := RawInstance.variableCountUnaryProgram.fanout rows
  have hpoly : PolytimeComputable
      (prodBitEncoding unaryNatBitEncoding LC) Raw_booleanCSPCaiFuComplementPinnedExtract
      RawInstance.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity
        (prodBitEncoding unaryNatBitEncoding LC)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact (Program.ofPolytime _ _ RawInstance.deserialise hpoly).comp fields

/-- The old-code program computes the pinned old code. -/
@[simp] theorem caiFuPinnedOldCodeProgram_run
    (baseLabelCount : ℕ) (source : RawInstance) :
    (caiFuPinnedOldCodeProgram baseLabelCount).run source =
      caiFuPinnedOldCode baseLabelCount source := by
  apply RawInstance.ext
  · simp [caiFuPinnedOldCodeProgram, caiFuPinnedOldCode,
      RawInstance.deserialise]
  · simp [caiFuPinnedOldCodeProgram, caiFuPinnedOldCode,
      RawInstance.deserialise, filterFramedList_run]
    have hpred :
        (lessThan.comp (RawConstraint.labelProgram.fanout
          (constant C_booleanCSPCaiFuComplementPinnedExtract N_booleanCSPCaiFuComplementPinnedExtract baseLabelCount))).run =
          fun row : RawConstraint => decide (row.label < baseLabelCount) := by
      funext row
      simp
    rw [hpred]

/-- The paid ordered site list at one of the source pin labels. -/
noncomputable def caiFuPinnedSitesProgram (label : ℕ) :
    Program RawInstance (List ℕ) Raw_booleanCSPCaiFuComplementPinnedExtract LN := by
  let selected : Program RawConstraint Bool C_booleanCSPCaiFuComplementPinnedExtract boolBitEncoding :=
    equal.comp (RawConstraint.labelProgram.fanout (constant C_booleanCSPCaiFuComplementPinnedExtract N_booleanCSPCaiFuComplementPinnedExtract label))
  let rows := (filterFramedList selected).comp RawInstance.constraintsFrameProgram
  exact (mapFramedList (rawEndpointProgram 0)).comp rows

/-- The pinned sites program lists the sites with the given label. -/
@[simp] theorem caiFuPinnedSitesProgram_run (label : ℕ)
    (source : RawInstance) :
    (caiFuPinnedSitesProgram label).run source =
      caiFuPinnedSites label source := by
  simp only [caiFuPinnedSitesProgram, caiFuPinnedSites,
    Program.comp_run, mapFramedList_run,
    RawInstance.constraintsFrameProgram_run, filterFramedList_run]
  have hpred :
      (equal.comp (RawConstraint.labelProgram.fanout
        (constant C_booleanCSPCaiFuComplementPinnedExtract N_booleanCSPCaiFuComplementPinnedExtract label))).run =
        fun row : RawConstraint => decide (row.label = label) := by
    funext row
    simp
  rw [hpred]
  apply List.map_congr_left
  intro item _
  exact rawEndpointProgram_run 0 item

/-- A fixed-label source-paid projection of the two pin lists and
all original rows, in the exact packet type of the relative-pin
writer. -/
noncomputable def caiFuPinnedExtractProgram (baseLabelCount : ℕ) :
    Program RawInstance (RawInstance × (List ℕ × List ℕ)) Raw_booleanCSPCaiFuComplementPinnedExtract
      (prodBitEncoding Raw_booleanCSPCaiFuComplementPinnedExtract (prodBitEncoding LN LN)) :=
  (caiFuPinnedOldCodeProgram baseLabelCount).fanout
    ((caiFuPinnedSitesProgram baseLabelCount).fanout
      (caiFuPinnedSitesProgram (baseLabelCount + 1)))

/-- The pinned extraction program returns the old code and the zero and one pinned sites. -/
@[simp] theorem caiFuPinnedExtractProgram_run
    (baseLabelCount : ℕ) (source : RawInstance) :
    (caiFuPinnedExtractProgram baseLabelCount).run source =
      (caiFuPinnedOldCode baseLabelCount source,
        (caiFuPinnedSites baseLabelCount source,
          caiFuPinnedSites (baseLabelCount + 1) source)) := by
  simp [caiFuPinnedExtractProgram]

/-- A checked two-pin source has a checked ordinary-row projection. -/
theorem caiFuPinnedOldCode_wellFormed
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : RawInstance)
    (hsource : source.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily)) :
    (caiFuPinnedOldCode L.signatureCount source).WellFormed
      L.toIndexedArityFamily := by
  constructor
  intro row hrow
  have hmem : row ∈ source.constraints :=
    (List.mem_filter.mp hrow).1
  have hlt : row.label < L.signatureCount :=
    of_decide_eq_true (List.mem_filter.mp hrow).2
  have hvalid := hsource.constraintWellFormed row hmem
  refine ⟨hlt, ?_, ?_⟩
  · have hlength := hvalid.scopeLength
    change row.scope.length =
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hvalid.label_lt⟩ at hlength
    have hle : row.label ≤ L.signatureCount := Nat.le_of_lt hlt
    simp [WeightedLanguage.withPin, Fin.snoc, hle, hlt] at hlength
    convert hlength using 1
    exact congrArg L.arity (Fin.ext rfl)
  · intro site hsite
    exact hvalid.variables_lt site hsite

/-- Every printed pin site belongs to the original variable range. -/
theorem caiFuPinnedSites_bound
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : RawInstance)
    (hsource : source.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily))
    (pin : Fin 2) (site : ℕ)
    (hsite : site ∈ caiFuPinnedSites (L.signatureCount + pin.val) source) :
    site < source.variableCount := by
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hsite
  have hlabel : row.label = L.signatureCount + pin.val :=
    of_decide_eq_true (List.mem_filter.mp hrow).2
  have hvalid := hsource.constraintWellFormed row (List.mem_filter.mp hrow).1
  have hlength : row.scope.length = 1 := by
    have h := hvalid.scopeLength
    change row.scope.length =
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hvalid.label_lt⟩ at h
    fin_cases pin <;>
      simpa [WeightedLanguage.withPin, Fin.snoc, hlabel] using h
  cases hrowScope : row.scope with
  | nil => simp [hrowScope] at hlength
  | cons first rest =>
      cases rest with
      | nil =>
          simpa [hrowScope] using
            hvalid.variables_lt first (by simp [hrowScope])
      | cons second tail => simp [hrowScope] at hlength

/-- One standard-TM2 program from a two-pin source record to the
one-reference equality/disequality target. -/
noncomputable def caiFuPinnedRelativeRawProgram (baseLabelCount : ℕ) :
    Program RawInstance RawInstance Raw_booleanCSPCaiFuComplementPinnedExtract Raw_booleanCSPCaiFuComplementPinnedExtract :=
  (caiFuRelativePinRawProgram baseLabelCount).comp
    (caiFuPinnedExtractProgram baseLabelCount)

/-- The pinned relative raw program computes the relative pin code of a source instance. -/
@[simp] theorem caiFuPinnedRelativeRawProgram_run
    (baseLabelCount : ℕ) (source : RawInstance) :
    (caiFuPinnedRelativeRawProgram baseLabelCount).run source =
      caiFuRelativePinRawCode baseLabelCount
        (caiFuPinnedOldCode baseLabelCount source,
          (caiFuPinnedSites baseLabelCount source,
            caiFuPinnedSites (baseLabelCount + 1) source)) := by
  simp [caiFuPinnedRelativeRawProgram]

end SymPlGH.Bridge
