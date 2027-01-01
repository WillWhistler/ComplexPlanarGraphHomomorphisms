module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootStates
public import SymPlGH.Evaluation.Odd.Record.LegRoot

/-!
# The cap order at the root read on blocks of code legs

See Section 15.
For code legs `CL` of the datum, a closed expression `e` has its labels on blocks of legs: the label at a
position is read on the block of legs of its kind (`termWidth`, `termBlocks`), and a tuple of legs either
decodes to one tuple of codes (the blocks are injective) or to none. The reduced operators of the cap order
at the root (`capMH`, the closing of `t L_h t*`) are read on tuples of legs through the decoding
(`onLegs`): at a decodable tuple their value at its codes, zero (or false) elsewhere (`capMB`,
`capPassB`, `capTreeSupportB`, `capK0B`). The fields (a) of the cap rule hold on legs (`isGram_capMB`,
`capMB_ne_zero_iff`, `capPassB_iff_trace`, `capPassB_congr`). The window of the cap node is the agreement
of the legs of the blocks of its labels (`capWindowB`), preserved by every operation acting coordinatewise
(`preserves_capWindowB`), and the kernel `Tr(M_a M_b)` is `capK0B` on the window (`trace_capMB_mul`). The
record read on legs is the block record of the record on tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- The number of legs of a closed expression. -/
abbrev legArity (e : Expr R.signature [] []) : ℕ := ∑ j, CL.termWidth e j

open Classical in
/-- **A function of the codes read on legs**: its value at the codes of a decodable tuple of legs, the
default elsewhere. -/
def onLegs {α : Type} (e : Expr R.signature [] []) (F : (Fin (Expr.arity e) → Fin d) → α) (dflt : α)
    (t : Fin (R.legArity laws CL e) → Fin q) : α :=
  if h : ∃ z, Decodes (CL.termWidth e) (CL.termBlocks code e) z t then F (Classical.choose h) else dflt

variable {R laws CL}

variable (R laws CL)

variable {R laws CL}

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
