module

public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Selection among programs on a fixed finite key type

The key selects a program for the variable-length payload.
The finite comparison and each candidate are paid structured programs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

noncomputable section

variable {Key Input Output : Type} [Fintype Key] [DecidableEq Key]

def selectProgramList (keys : BitEncoding Key) (input : BitEncoding Input)
    (output : BitEncoding Output) (client : Key → Program Input Output input output)
    (fallback : Output) : List Key → Program (Key × Input) Output (prodBitEncoding keys input) output
  | [] => constant (prodBitEncoding keys input) output fallback
  | branch :: rest =>
      let selected := (ofFiniteDomain keys boolBitEncoding fun key => decide (key = branch)).comp
        (projectFirst keys input)
      let first := (client branch).comp (projectSecond keys input)
      (selectByBool output).comp (selected.fanout
        (first.fanout (selectProgramList keys input output client fallback rest)))

private theorem selectProgramList_run (keys : BitEncoding Key) (input : BitEncoding Input)
    (output : BitEncoding Output) (client : Key → Program Input Output input output)
    (fallback : Output) (branches : List Key) (key : Key) (payload : Input) (live : key ∈ branches) :
    (selectProgramList keys input output client fallback branches).run (key,payload) =
      (client key).run payload := by
  induction branches with
  | nil => simp at live
  | cons first rest ih =>
    by_cases same : key = first
    · subst first
      simp [selectProgramList]
    · simp [selectProgramList, same, ih ((List.mem_cons.mp live).resolve_left same)]

/-- Carry out the program identified by the supplied finite key.
The fixed candidate list contributes a constant number of calls in
the polynomial bound. -/
def selectFiniteProgram (keys : BitEncoding Key) (input : BitEncoding Input)
    (output : BitEncoding Output) (client : Key → Program Input Output input output)
    (fallback : Output) : Program (Key × Input) Output (prodBitEncoding keys input) output :=
  selectProgramList keys input output client fallback (Finset.univ : Finset Key).toList

/-- The selection program runs the client program chosen by the key on the payload. -/
@[simp] theorem selectFiniteProgram_run (keys : BitEncoding Key) (input : BitEncoding Input)
    (output : BitEncoding Output) (client : Key → Program Input Output input output)
    (fallback : Output) (key : Key) (payload : Input) :
    (selectFiniteProgram keys input output client fallback).run (key,payload) =
      (client key).run payload :=
  selectProgramList_run keys input output client fallback _ key payload (by simp)

end
end SymPlGH.Complexity.Structured
