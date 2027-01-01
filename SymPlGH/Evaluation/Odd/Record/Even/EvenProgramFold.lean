module

public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FixedUnaryPower
public import SymPlGH.Complexity.Structured.Basic
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant

/-!
# Threaded folds with a size cap paid by their input

See Section 14. The passes of the even evaluator
are threaded folds. Each is run with a unary cap `C · (s + 1) ^ e` computed from the encoded size `s` of its input
(`sizeCapProgram`), so it is a program on every input; on an input where every state of the ordinary fold fits the
cap, it is the ordinary fold (`boundedFold_run`). The bound is proved for the folds that occur, not for every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The unary cap `C · (s + 1) ^ e`, `s` the encoded size of the input. -/
def sizeCapProgram {I : Type} (enc : BitEncoding I) (C e : ℕ) : Program I ℕ enc unaryNatBitEncoding :=
  mulUnary.comp ((constant enc unaryNatBitEncoding C).fanout
    ((fixedUnaryPower e).comp (addUnary.comp ((physicalEncodingSizeUnary enc).fanout
      (constant enc unaryNatBitEncoding 1)))))

/-- The size cap program returns `C * (size x + 1) ^ e` at the input `x`. -/
@[simp] theorem sizeCapProgram_run {I : Type} (enc : BitEncoding I) (C e : ℕ) (x : I) :
    (sizeCapProgram enc C e).run x = C * (enc.size x + 1) ^ e := by
  simp [sizeCapProgram]

/-- **A threaded fold with the cap `C · (s + 1) ^ e`.** -/
def boundedFold {State Entry : Type} (SE : BitEncoding State) (EE : BitEncoding Entry)
    (client : Program (State × Entry) State (prodBitEncoding SE EE) SE) (reset : State) (C e : ℕ) :
    Program (State × List Entry) State (prodBitEncoding SE (listBitEncoding EE)) SE :=
  let prep : Program (State × List Entry) ((ℕ × State) × List Entry) (prodBitEncoding SE (listBitEncoding EE))
      (inputEncoding (cappedThreadStateEncoding SE) EE) :=
    ((sizeCapProgram (prodBitEncoding SE (listBitEncoding EE)) C e).fanout
      (projectFirst SE (listBitEncoding EE))).fanout (projectSecond SE (listBitEncoding EE))
  let last : Program (ℕ × State) State (cappedThreadStateEncoding SE) SE := projectSecond unaryNatBitEncoding SE
  last.comp ((cappedThreadFold SE EE client reset).comp prep)

/-- **Where every state of the fold fits the cap, the capped fold is the fold.** -/
theorem boundedFold_run {State Entry : Type} (SE : BitEncoding State) (EE : BitEncoding Entry)
    (client : Program (State × Entry) State (prodBitEncoding SE EE) SE) (reset : State) (C e : ℕ)
    (initial : State) (entries : List Entry)
    (hbound : ∀ consumed remaining, entries = consumed ++ remaining →
      SE.size (stateAfter client.run initial consumed) ≤
        C * ((prodBitEncoding SE (listBitEncoding EE)).size (initial, entries) + 1) ^ e) :
    (boundedFold SE EE client reset C e).run (initial, entries) =
      entries.foldl (fun s x => client.run (s, x)) initial := by
  have h := cappedThreadFold_run_of_prefixBound SE EE client reset initial
    (C * ((prodBitEncoding SE (listBitEncoding EE)).size (initial, entries) + 1) ^ e) entries hbound
  have e1 : (boundedFold SE EE client reset C e).run (initial, entries) =
      ((cappedThreadFold SE EE client reset).run
        (((sizeCapProgram (prodBitEncoding SE (listBitEncoding EE)) C e).run (initial, entries), initial),
          entries)).2 := rfl
  rw [e1, sizeCapProgram_run, h]
  rfl

end SymPlGH.Evaluation.Odd.Record.EvenProg
