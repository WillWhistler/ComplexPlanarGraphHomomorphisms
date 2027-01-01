module

public import SymPlGH.Problem.BlackFace.BlackFaceRawPatchSize
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Costed raw product comb of a face

One physically present control supplies one binary product coupon.
The strand is the initial state and the trace is one final glue.
The framed controls pay for a cubic cap at every raw prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev BlackFaceRawPatchProgram.Raw := RawShapeCode.bitEncoding
open BlackFaceRawPatchProgram
abbrev BlackFaceRawPatchProgram.Controls := listBitEncoding unitBitEncoding

variable {K : Type} {d : ℕ}

def faceCombStep (product : (Fin 3 → Domain d) → K) :
    Program (RawShapeCode × Unit) RawShapeCode (prodBitEncoding Raw unitBitEncoding) Raw :=
  (rawFaceCombJoinProgram (RawShapeCode.ofShapeCode (corolla d 3 product).shape) 2).comp
    (projectFirst Raw unitBitEncoding)

abbrev rawStrand (K : Type) (d : ℕ) := RawShapeCode.ofShapeCode (strand K d).shape

private theorem faceCombStep_stateAfter (product : (Fin 3 → Domain d) → K) (steps : List Unit) :
    stateAfter (faceCombStep product).run (rawStrand K d) steps =
      RawShapeCode.ofShapeCode (blackFaceOpenHostPatch product steps.length).shape := by
  induction steps using List.reverseRecOn with
  | nil => rfl
  | append_singleton steps entry prior =>
    simp only [stateAfter,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (faceCombStep product).run (stateAfter (faceCombStep product).run (rawStrand K d) steps,entry) = _
    rw [prior,List.length_append,List.length_singleton]
    exact (blackFaceOpenHostPatch_raw_succ product steps.length).symm

/-- Costed open comb printer with one supplied product control per join. -/
def blackFaceRawOpenPatchProgram (product : (Fin 3 → Domain d) → K) : Program (List Unit) RawShapeCode Controls Raw := by
  let initial := rawStrand K d
  let cap := physicalMonomialBudget Controls 1000000 3
  let start := cap.fanout (constant Controls Raw initial)
  let fold := cappedThreadFold Raw unitBitEncoding (faceCombStep product) initial
  exact (projectSecond unaryNatBitEncoding Raw).comp (fold.comp (start.fanout (Program.identity Controls)))

/-- The fold emits the literal numbered open comb at the supplied length. -/
theorem blackFaceRawOpenPatchProgram_exact (product : (Fin 3 → Domain d) → K) (steps : List Unit) :
    (blackFaceRawOpenPatchProgram product).run steps =
      RawShapeCode.ofShapeCode (blackFaceOpenHostPatch product steps.length).shape := by
  let initial := rawStrand K d
  let cap := (physicalMonomialBudget Controls 1000000 3).run steps
  have within : ∀ consumed remaining : List Unit, steps = consumed ++ remaining →
      Raw.size (stateAfter (faceCombStep product).run initial consumed) ≤ cap := by
    intro consumed remaining split
    have printed : steps.length ≤ Controls.size steps := length_le_listBitEncodingSize unitBitEncoding steps
    have length := congrArg List.length split
    rw [List.length_append] at length
    have bounded : consumed.length ≤ Controls.size steps := by omega
    rw [faceCombStep_stateAfter]
    calc
      _ ≤ 1000000 * (consumed.length+1)^3 := blackFaceOpenHostPatch_bitSize product consumed.length
      _ ≤ cap := by
        rw [show cap = 1000000 * (Controls.size steps+1)^3 from physicalMonomialBudget_run _ _ _ _]
        gcongr
  change ((cappedThreadFold Raw unitBitEncoding (faceCombStep product) initial).run ((cap,initial),steps)).2 = _
  rw [cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ within]
  exact faceCombStep_stateAfter product steps

/-- Cap the costed comb with a single trace coupon. -/
def blackFaceRawClosedPatchProgram (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K) :
    Program (List Unit) RawShapeCode Controls Raw :=
  (rawFaceCombJoinProgram (RawShapeCode.ofShapeCode (corolla d 1 trace).shape) 0).comp
    (blackFaceRawOpenPatchProgram product)

/-- The output is exactly the raw shape of the patch evaluated by the
matrix-unit trace theorem. -/
theorem blackFaceRawClosedPatchProgram_exact (product : (Fin 3 → Domain d) → K)
    (trace : (Fin 1 → Domain d) → K) (steps : List Unit) :
    (blackFaceRawClosedPatchProgram product trace).run steps =
      RawShapeCode.ofShapeCode (blackFaceClosedHostPatch product trace steps.length).shape := by
  rw [blackFaceRawClosedPatchProgram,Program.comp_run,blackFaceRawOpenPatchProgram_exact]
  exact (blackFaceClosedHostPatch_raw_trace product trace steps.length).symm

end SymPlGH.Record
