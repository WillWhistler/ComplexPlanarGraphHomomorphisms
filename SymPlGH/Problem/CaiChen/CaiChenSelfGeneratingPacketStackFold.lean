module

public import SymPlGH.Problem.CaiChen.CaiChenUniformDescentSourceCapGrowth
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid fold of one runtime packet-stack step

The step receives the checked CSP and the current packet stack at
runtime and prints the next stack. A single fixed step can therefore
be iterated to an input-dependent suffix depth. The source-paid
invariant below is attached to the step itself; no list of certified
descent entries is supplied as advice.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A fixed stack printer lifted to a one-marker step. The checked
CSP remains physically present and unchanged in the state word. -/
noncomputable def selfGeneratingPacketStackStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L))
      (originalMarginalPacketStackEncoding P L)) :
    Program
      ((CheckedRawCSP L × OriginalMarginalPacketStack P L) × Unit)
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (prodBitEncoding
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          (originalMarginalPacketStackEncoding P L))
        unitBitEncoding)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L)) := by
  let CSP := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let State := prodBitEncoding CSP Stack
  let state : Program _ _ (prodBitEncoding State unitBitEncoding)
      State := projectFirst State unitBitEncoding
  let input : Program _ (CheckedRawCSP L)
      (prodBitEncoding State unitBitEncoding) CSP :=
    (projectFirst CSP Stack).comp state
  let printed : Program _ (OriginalMarginalPacketStack P L)
      (prodBitEncoding State unitBitEncoding) Stack :=
    next.comp state
  exact input.fanout printed

/-- The self-generating stack step program computes one step. -/
@[simp] theorem selfGeneratingPacketStackStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L))
      (originalMarginalPacketStackEncoding P L))
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (marker : Unit) :
    (selfGeneratingPacketStackStepProgram P L next).run
      ((input, stack), marker) =
        (input, next.run (input, stack)) := by
  rfl

end SymPlGH.Problem.CaiChen
