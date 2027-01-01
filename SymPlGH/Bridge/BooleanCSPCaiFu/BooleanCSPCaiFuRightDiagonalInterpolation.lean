module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMarkedRightDiagonalSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightDiagonalSamples
public import SymPlGH.Bridge.SingleRightDynamicBoundaryQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFiniteQuery

/-!
# Exact interpolation of a marked right diagonal

Every query installs a physical chain with the same sample at all
marked occurrences. The original mark count pays for the length of
each chain. Homogeneous interpolation recovers any prescribed
diagonal, including a zero entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (targetZero targetOne : P.K)
variable (diagonal : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
variable (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))

abbrev sourcePresentation := caiFuMarkedRightDiagonalPresentation P targetZero targetOne
abbrev BooleanCSPCaiFuRightDiagonalInterpolation.sourceBits := planeInputBitEncoding (sourcePresentation P targetZero targetOne)
open BooleanCSPCaiFuRightDiagonalInterpolation
abbrev sourceInput := PlaneInput (sourcePresentation P targetZero targetOne)

def sampleQueryProgram :
    Program ((sourceInput P targetZero targetOne × ℕ) × ℕ) (PlaneInput P)
      (prodBitEncoding (prodBitEncoding (sourceBits P targetZero targetOne) natBitEncoding) natBitEncoding)
      (planeInputBitEncoding P) := by
  let S := sourceBits P targetZero targetOne
  let source := (projectFirst S natBitEncoding).comp (projectFirst (prodBitEncoding S natBitEncoding) natBitEncoding)
  let index := projectSecond (prodBitEncoding S natBitEncoding) natBitEncoding
  let degree := (caiFuMarkedRightDiagonalDegreeProgram P targetZero targetOne).comp source
  let markers := caiFuRightDiagonalMarkerProgram.comp (degree.fanout index)
  let sample := (caiFuRightDiagonalPowerProgram P diagonal wire).comp markers
  exact (singleRightDynamicBoundaryQueryProgram P
    (guoWilliamsMarkedDiagonalSignature targetZero targetOne) rfl).comp (source.fanout sample)

theorem sampleQuery_value
    (wireScale a b : P.K)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] =
      if u = v then (if u = 0 then a else b) else 0)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then wireScale else 0)
    (diagonalFree : diagonal.gadget.shape.circles = 0)
    (wireFree : wire.gadget.shape.circles = 0)
    (source : sourceInput P targetZero targetOne) (column i : ℕ)
    (eligible : i ≤ caiFuMarkedRightDiagonalDegree P.palette source.val) :
    planarHolantTarget P ((sampleQueryProgram P targetZero targetOne diagonal wire).run ((source,column),i)) =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuMarkedRightDiagonalCoefficient P.palette source.val)
        (caiFuRightDiagonalPowerEntry P wireScale b i) (caiFuRightDiagonalPowerEntry P wireScale a i) := by
  let first := caiFuRightDiagonalPowerEntry P wireScale a i
  let last := caiFuRightDiagonalPowerEntry P wireScale b i
  let old := guoWilliamsMarkedDiagonalSignature targetZero targetOne
  let next := guoWilliamsMarkedDiagonalSignature first last
  let retuned := caiFuMarkedRightDiagonalReweight P targetZero targetOne first last source
  let actual := caiFuRightDiagonalPowerBoundary P diagonal wire (List.replicate i ())
  have copied : actual.gadget.shape.circles = 0 :=
    caiFuRightDiagonalPowerBoundary_circleFree P diagonal wire diagonalFree wireFree _
  have pairValue (u v : Fin 2) :
      actual.sourceValue ![u,v] = guoWilliamsDiagonal first last u v := by
    have h := caiFuRightDiagonalPowerBoundary_value P diagonal wire
      (fun u => if u = 0 then a else b) wireScale diagonalValue wireValue (List.replicate i ()) u v
    fin_cases u <;> fin_cases v <;>
      simpa [actual, first, last, guoWilliamsDiagonal] using h
  have table (ports : Fin 2 → Fin 2) :
      actual.sourceValue ports =
        (1 : P.K) * closedPaletteSignature (P.palette.extend [] [next]) 2
          (true, P.palette.right.length) (ports ∘ Fin.revPerm) := by
    rw [one_mul]
    have ordered : (![ports 0,ports 1] : Fin 2 → Fin 2) = ports := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg actual.sourceValue ordered.symm).trans
      ((pairValue (ports 0) (ports 1)).trans
        ((guoWilliamsMarkedDiagonalSignature_table first last ports).symm.trans
          (caiFuRightSignature_closedDecoder P.palette next ports).symm))
  have markers :
      caiFuRightDiagonalMarkerProgram.run
        ((caiFuMarkedRightDiagonalDegreeProgram P targetZero targetOne).run source, i) =
      List.replicate i () := by
    rw [caiFuMarkedRightDiagonalDegreeProgram_run]
    exact caiFuRightDiagonalMarkerProgram_run eligible
  change planarHolantTarget P ((singleRightDynamicBoundaryQueryProgram P old rfl).run
    (source, (caiFuRightDiagonalPowerProgram P diagonal wire).run
      (caiFuRightDiagonalMarkerProgram.run ((caiFuMarkedRightDiagonalDegreeProgram P targetZero targetOne).run source,
          i)))) = _
  rw [markers, caiFuRightDiagonalPowerProgram_run]
  change planarHolantTarget P ((singleRightDynamicBoundaryQueryProgram P old rfl).run
    (source, PaletteLabelledOpenBoundary.ofBoundary actual)) = _
  rw [singleRightDynamicBoundaryQueryProgram_same_host P old next rfl rfl source retuned rfl]
  have value := singleRightDynamicBoundaryQueryProgram_value P next rfl retuned actual copied 1 one_ne_zero table
  rw [one_pow, one_mul] at value
  exact value.trans (caiFuMarkedRightDiagonalPlaneValue_eq_homogeneous P first last retuned)

variable (wireScale a b : P.K)

def sampleFamily
    (aNonzero : a ≠ 0) (bNonzero : b ≠ 0) (wireNonzero : wireScale ≠ 0)
    (noPower : ∀ i : ℕ, 0 < i → (b / a) ^ i ≠ 1)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] =
      if u = v then (if u = 0 then a else b) else 0)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then wireScale else 0)
    (diagonalFree : diagonal.gadget.shape.circles = 0)
    (wireFree : wire.gadget.shape.circles = 0) :
    GuoWilliamsDiagonalQueryFamily P (sourceBits P targetZero targetOne)
      (planeInputBitEncoding P) (planarHolantTarget P) := by
  let degree (source : sourceInput P targetZero targetOne) := caiFuMarkedRightDiagonalDegree P.palette source.val
  let columns := (caiFuRightDiagonalSampleBatchProgram P wireScale a b).comp
    (caiFuMarkedRightDiagonalDegreeProgram P targetZero targetOne)
  have batch (source : sourceInput P targetZero targetOne) : columns.run source =
      (degree source + 1, (List.range (degree source + 1)).map (caiFuRightDiagonalSampleRow P wireScale a b), [],
          []) := by
    change (caiFuRightDiagonalSampleBatchProgram P wireScale a b).run
      ((caiFuMarkedRightDiagonalDegreeProgram P targetZero targetOne).run source) = _
    rw [caiFuMarkedRightDiagonalDegreeProgram_run, caiFuRightDiagonalSampleBatchProgram_run]
  exact {
      degree := degree
      coefficient := fun source => caiFuMarkedRightDiagonalCoefficient P.palette source.val
      columnProgram := columns
      count := fun source => congrArg Prod.fst (batch source)
      enough := by
        intro source
        left
        change (columns.run source).1 ≤ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run
            (columns.run source).2.1).length
        rw [batch source]
        simpa only [caiFuRightDiagonalSampleBatchProgram_run] using
          caiFuRightDiagonalSampleBatch_enough P wireScale a b aNonzero bNonzero wireNonzero noPower (degree source)
      queryEntry := sampleQueryProgram P targetZero targetOne diagonal wire
      value := by
        intro source column row _ member
        dsimp only at member
        rw [batch source] at member
        have inRange : row ∈ (List.range (degree source + 1)).map (caiFuRightDiagonalSampleRow P wireScale a b) := by
          split_ifs at member with first second
          · exact member
          · exact (List.not_mem_nil member).elim
          · exact (List.not_mem_nil member).elim
        obtain ⟨i, inside, rfl⟩ := List.mem_map.mp inRange
        exact sampleQuery_value P targetZero targetOne diagonal wire wireScale a b
          diagonalValue wireValue diagonalFree wireFree source column i (Nat.le_of_lt_succ (List.mem_range.mp inside)) }

def changeSource {S T A B : Type} {sourceBits : BitEncoding S} {targetBits : BitEncoding T}
    {sourceValueBits : BitEncoding A} {targetValueBits : BitEncoding B}
    {before after : S → A} {target : T → B}
    (query : StructuredFiniteQuery sourceBits targetBits sourceValueBits targetValueBits before target)
    (same : ∀ input, before input = after input) :
    StructuredFiniteQuery sourceBits targetBits sourceValueBits targetValueBits after target where
  queries := query.queries
  recover := query.recover
  correct := fun input => (query.correct input).trans (same input)
  queryProgram := query.queryProgram
  recoveryProgram := query.recoveryProgram
  queryProgram_run := query.queryProgram_run
  recoveryProgram_run := query.recoveryProgram_run

/-- Every actual installed chain matches the printed homogeneous
sample row. The exact Lagrange engine does the recovery. -/
def caiFuRightDiagonalFiniteQuery
    (aNonzero : a ≠ 0) (bNonzero : b ≠ 0) (wireNonzero : wireScale ≠ 0)
    (noPower : ∀ i : ℕ, 0 < i → (b / a) ^ i ≠ 1)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] =
      if u = v then (if u = 0 then a else b) else 0)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then wireScale else 0)
    (diagonalFree : diagonal.gadget.shape.circles = 0)
    (wireFree : wire.gadget.shape.circles = 0) :
    StructuredFiniteQuery (sourceBits P targetZero targetOne) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget (sourcePresentation P targetZero targetOne))
      (planarHolantTarget P) := by
  let family := sampleFamily P targetZero targetOne diagonal wire wireScale a b
    aNonzero bNonzero wireNonzero noPower diagonalValue wireValue diagonalFree wireFree
  have exactSource (input : sourceInput P targetZero targetOne) :
      family.targetPartition P (targetZero,targetOne) input =
        planarHolantTarget (sourcePresentation P targetZero targetOne) input :=
    (caiFuMarkedRightDiagonalPlaneValue_eq_homogeneous P targetZero targetOne input).symm
  exact changeSource (family.finiteQuery P (targetZero,targetOne)) exactSource

end

end SymPlGH.Bridge
