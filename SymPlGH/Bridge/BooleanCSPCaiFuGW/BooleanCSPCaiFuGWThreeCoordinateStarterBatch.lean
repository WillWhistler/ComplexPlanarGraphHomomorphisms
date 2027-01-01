module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeCoordinateOrbitProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWStarterColumnProgram

/-!
# Paid finisher columns for a three-coordinate orbit

The numeric row for index i reads the same i unary markers that the
physical orbit compiler uses. Both entries are returned in the
presentation's original exact value encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable {d : ℕ} (P : Presentation d)
variable (M : Matrix (Fin 3) (Fin 3) P.K) (v : Fin 3 → P.K)

def threeCoordinateEntryProgram (F : Matrix (Fin 2) (Fin 3) P.K) :
    Program (ℕ × ℕ) (GuoWilliamsFinisherSlopeRow P)
      (prodBitEncoding unaryNatBitEncoding natBitEncoding)
      (guoWilliamsFinisherSlopeRowEncoding P) := by
  let cap := projectFirst unaryNatBitEncoding natBitEncoding
  let index := projectSecond unaryNatBitEncoding natBitEncoding
  let markers := unaryMarkers.comp (boundedBinaryToUnary.comp (index.fanout cap))
  let state := (threeCoordinateOrbitProgram P M v).comp markers
  let read (i : Fin 2) := ((presentation_value_encoding_adapters P).toStatementProgram.comp
    (threeOrbitReadProgram P (F i))).comp state
  exact index.fanout ((read 0).fanout (read 1))

private theorem threeCoordinateEntryProgram_exact (F : Matrix (Fin 2) (Fin 3) P.K)
    (cap i : ℕ) (within : i ≤ cap) :
    (threeCoordinateEntryProgram P M v F).run (cap, i) =
      let output := F *ᵥ (M ^ i *ᵥ v)
      (i, output 0, output 1) := by
  simp only [threeCoordinateEntryProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, boundedBinaryToUnary_run_of_le _ _ within]
  change (i,
    (threeOrbitReadProgram P (F 0)).run ((threeCoordinateOrbitProgram P M v).run (List.replicate i ())),
    (threeOrbitReadProgram P (F 1)).run ((threeCoordinateOrbitProgram P M v).run (List.replicate i ()))) = _
  rw [threeCoordinateOrbitProgram_exact]
  simp only [List.length_replicate, threeOrbitReadProgram_exact]
  rfl

def threeCoordinateColumnProgram (F : Matrix (Fin 2) (Fin 3) P.K) :
    Program ℕ (GuoWilliamsFinisherSlopeRows P) unaryNatBitEncoding
      (listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P)) :=
  (retainedWordRow (threeCoordinateEntryProgram P M v F)).comp
    ((Program.identity unaryNatBitEncoding).fanout unaryRange)

private theorem threeCoordinateColumnProgram_exact (F : Matrix (Fin 2) (Fin 3) P.K) (width : ℕ) :
    (threeCoordinateColumnProgram P M v F).run width =
      guoWilliamsFinisherColumnRows P F (fun i : Fin width => M ^ i.val *ᵥ v) := by
  change (retainedWordRow (threeCoordinateEntryProgram P M v F)).run
    (width, unaryRange.run width) = _
  rw [unaryRange_run, retainedWordRow_run]
  unfold guoWilliamsFinisherColumnRows
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro i _
  exact threeCoordinateEntryProgram_exact P M v F width i.val i.isLt.le

/-- The program printing the finisher columns of a three-coordinate orbit. -/
def guoWilliamsThreeCoordinateStarterBatchProgram (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K) :
    Program ℕ (GuoWilliamsFinisherSlopeBatch P) unaryNatBitEncoding
      (guoWilliamsFinisherSlopeBatchEncoding P) := by
  let count := unaryToBinary.comp successorUnary
  let row (label : Fin 3) := (threeCoordinateColumnProgram P M v (finisher label)).comp
    guoWilliamsStarterBatchWidthProgram
  exact count.fanout ((row 0).fanout ((row 1).fanout (row 2)))

/-- The three-coordinate starter batch program returns `n + 1` together with, for each of the three
    finisher labels, the finisher column rows of the vectors `M ^ i *ᵥ v` over the batch. -/
theorem guoWilliamsThreeCoordinateStarterBatchProgram_exact
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K) (n : ℕ) :
    let row (label : Fin 3) := guoWilliamsFinisherColumnRows P (finisher label)
      (fun i : Fin (guoWilliamsStarterBatchWidth n) => M ^ i.val *ᵥ v)
    (guoWilliamsThreeCoordinateStarterBatchProgram P M v finisher).run n = (n + 1, row 0, row 1, row 2) := by
  simp [guoWilliamsThreeCoordinateStarterBatchProgram, threeCoordinateColumnProgram_exact]

end

end SymPlGH.Bridge
