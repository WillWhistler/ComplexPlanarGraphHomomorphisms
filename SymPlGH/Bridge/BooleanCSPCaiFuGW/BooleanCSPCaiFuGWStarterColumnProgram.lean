module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryPowerRootField
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryPowerScalarsProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherSlopeRows
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveStarterOrbit
public import SymPlGH.Bridge.CoefficientTransportHardness
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Exact columns of the recursive finisher table

The exponential number of internal assignments is avoided by computing
powers of a fixed binary transition from two scalar powers. All queries
and their original starter indices are confined to a polynomial batch
paid for by the unary number of diagonal occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable {d : ℕ}

def finisherRead {K : Type} [Field K]
    (F : Matrix (Fin 2) (Fin 3) K) (M : Matrix (Fin 2) (Fin 2) K) (port : Fin 2) : K :=
  (F *ᵥ ![M 0 0, M 0 1, M 1 1]) port

private theorem finisherRead_add_smul {K : Type} [Field K]
    (F : Matrix (Fin 2) (Fin 3) K) (A B : Matrix (Fin 2) (Fin 2) K)
    (a b : K) (port : Fin 2) :
    finisherRead F (a • A + b • B) port = a * finisherRead F A port + b * finisherRead F B port := by
  simp [finisherRead, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem finisherRead_map {K L : Type} [Field K] [Field L] (e : K →+* L)
    (F : Matrix (Fin 2) (Fin 3) K) (A : Matrix (Fin 2) (Fin 2) K) (port : Fin 2) :
    finisherRead (F.map e) (e.mapMatrix A) port = e (finisherRead F A port) := by
  change finisherRead (F.map e) (A.map e) port = _
  simp [finisherRead, Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul]

/-- One printed finisher coordinate after the specified number of
recursive steps. The coefficient field of the answer is the original
field even when the two characteristic roots are adjoined. -/
def guoWilliamsStarterCoordinateProgram (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (F : Matrix (Fin 2) (Fin 3) P.K) (port : Fin 2) :
    Program ℕ P.K unaryNatBitEncoding (valueBitEncoding P) :=
  let roots := binaryPowerRootField P (A * B)
  let Q := roots.extension
  let e := roots.embed.toRingHom
  let first := e.mapMatrix A
  let second := (e.mapMatrix (A * B) - roots.second • 1) * first
  let read := binaryPowerScalarsLinearProgram Q roots.first roots.second
    (finisherRead (F.map e) first port) (finisherRead (F.map e) second port)
  (bitizedRationalLinearProgram Q P (fieldEmbeddingRetraction P Q roots.embed)).comp read

/-- The starter coordinate program computes the port coordinate of `F` applied to the `k`-th
    recursive starter coordinates. -/
theorem guoWilliamsStarterCoordinateProgram_exact (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (F : Matrix (Fin 2) (Fin 3) P.K) (port : Fin 2) (k : ℕ) :
    (guoWilliamsStarterCoordinateProgram P A B F port).run k =
      (F *ᵥ guoWilliamsRecursiveStarterCoordinates A B k) port := by
  let roots := binaryPowerRootField P (A * B)
  let e := roots.embed.toRingHom
  let M := e.mapMatrix (A * B)
  let first := e.mapMatrix A
  let second := (M - roots.second • 1) * first
  have tr : M.trace = roots.first + roots.second := by
    change ((A * B).map e).trace = _
    have htrace := roots.trace
    rw [Matrix.trace_fin_two, map_add] at htrace
    simp only [Matrix.trace_fin_two, Matrix.map_apply]
    change roots.embed ((A * B) 0 0) + roots.embed ((A * B) 1 1) = _
    exact htrace
  have det : M.det = roots.first * roots.second := (e.map_det (A * B)).symm.trans roots.det
  have exactMatrix : e.mapMatrix ((A * B) ^ k * A) =
      roots.second ^ k • first + binaryMatrixPowerCoefficient roots.first roots.second k • second := by
    rw [map_mul, map_pow]
    change M ^ k * first = _
    rw [binaryMatrixPower_eq_twoScalars M tr det k, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
  change (bitizedRationalLinearProgram roots.extension P
      (fieldEmbeddingRetraction P roots.extension roots.embed)).run
    ((binaryPowerScalarsLinearProgram roots.extension roots.first roots.second
      (finisherRead (F.map e) first port) (finisherRead (F.map e) second port)).run k) =
    finisherRead F ((A * B) ^ k * A) port
  rw [bitizedRationalLinearProgram_run, binaryPowerScalarsLinearProgram_run,
    ← finisherRead_add_smul, ← exactMatrix, finisherRead_map]
  exact fieldEmbeddingRetraction_apply P roots.extension roots.embed _

def guoWilliamsStarterColumnEntryProgram (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (F : Matrix (Fin 2) (Fin 3) P.K) :
    Program (ℕ × ℕ) (GuoWilliamsFinisherSlopeRow P)
      (prodBitEncoding unaryNatBitEncoding natBitEncoding) (guoWilliamsFinisherSlopeRowEncoding P) := by
  let cap := projectFirst unaryNatBitEncoding natBitEncoding
  let index := projectSecond unaryNatBitEncoding natBitEncoding
  let exponent := boundedBinaryToUnary.comp (index.fanout cap)
  exact index.fanout
    (((guoWilliamsStarterCoordinateProgram P A B F 0).comp exponent).fanout
      ((guoWilliamsStarterCoordinateProgram P A B F 1).comp exponent))

private theorem guoWilliamsStarterColumnEntryProgram_exact (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (F : Matrix (Fin 2) (Fin 3) P.K)
    (cap i : ℕ) (within : i ≤ cap) :
    (guoWilliamsStarterColumnEntryProgram P A B F).run (cap, i) =
      let column := F *ᵥ guoWilliamsRecursiveStarterCoordinates A B i
      (i, column 0, column 1) := by
  change (i, (guoWilliamsStarterCoordinateProgram P A B F 0).run (min i cap),
    (guoWilliamsStarterCoordinateProgram P A B F 1).run (min i cap)) = _
  simp only [min_eq_left within, guoWilliamsStarterCoordinateProgram_exact]

def guoWilliamsStarterColumnProgram (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (F : Matrix (Fin 2) (Fin 3) P.K) :
    Program ℕ (GuoWilliamsFinisherSlopeRows P)
      unaryNatBitEncoding (listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P)) :=
  (retainedWordRow (guoWilliamsStarterColumnEntryProgram P A B F)).comp
    ((Program.identity unaryNatBitEncoding).fanout unaryRange)

private theorem guoWilliamsStarterColumnProgram_exact (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (F : Matrix (Fin 2) (Fin 3) P.K) (width : ℕ) :
    (guoWilliamsStarterColumnProgram P A B F).run width =
      guoWilliamsFinisherColumnRows P F (fun i : Fin width => guoWilliamsRecursiveStarterCoordinates A B i.val) := by
  change (retainedWordRow (guoWilliamsStarterColumnEntryProgram P A B F)).run
    (width, unaryRange.run width) = _
  rw [unaryRange_run, retainedWordRow_run]
  unfold guoWilliamsFinisherColumnRows
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro i _
  exact guoWilliamsStarterColumnEntryProgram_exact P A B F width i.val i.isLt.le

/-- The polynomial bound on candidate starter indices for a source
with `n` diagonal occurrences. -/
abbrev guoWilliamsStarterBatchWidth (n : ℕ) : ℕ := (n + 2) ^ 3 + 1

/-- Print the same unary starter-index cap used by both the numerical
column batch and the physical query writer. -/
def guoWilliamsStarterBatchWidthProgram :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  let enlarged := addUnary.comp ((Program.identity unaryNatBitEncoding).fanout
    (constant unaryNatBitEncoding unaryNatBitEncoding 2))
  successorUnary.comp ((powerUnary 3).comp enlarged)

/-- The starter batch width program computes the batch width of a degree. -/
@[simp] theorem guoWilliamsStarterBatchWidthProgram_run (degree : ℕ) :
    guoWilliamsStarterBatchWidthProgram.run degree = guoWilliamsStarterBatchWidth degree := by
  simp [guoWilliamsStarterBatchWidthProgram, guoWilliamsStarterBatchWidth]

/-- Print the exact three numerical finisher rows for a degree paid
for by its unary encoding. -/
def guoWilliamsStarterBatchProgram (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K) :
    Program ℕ (GuoWilliamsFinisherSlopeBatch P) unaryNatBitEncoding
      (guoWilliamsFinisherSlopeBatchEncoding P) := by
  let count := unaryToBinary.comp successorUnary
  let row (label : Fin 3) := (guoWilliamsStarterColumnProgram P A B (finisher label)).comp
    guoWilliamsStarterBatchWidthProgram
  exact count.fanout ((row 0).fanout ((row 1).fanout (row 2)))

/-- The starter batch program returns `n + 1` together with, for each of the three finisher labels,
    the finisher column rows of the recursive starter coordinates over the batch. -/
theorem guoWilliamsStarterBatchProgram_exact (P : Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K) (n : ℕ) :
    let row (label : Fin 3) := guoWilliamsFinisherColumnRows P (finisher label)
      (fun i : Fin (guoWilliamsStarterBatchWidth n) => guoWilliamsRecursiveStarterCoordinates A B i.val)
    (guoWilliamsStarterBatchProgram P A B finisher).run n = (n + 1, row 0, row 1, row 2) := by
  simp [guoWilliamsStarterBatchProgram, Program.comp_run, guoWilliamsStarterColumnProgram_exact]


end

end SymPlGH.Bridge
