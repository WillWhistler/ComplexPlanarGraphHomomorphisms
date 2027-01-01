module

public import SymPlGH.Problem.BlackFace.BlackFaceScheduleClient
public import SymPlGH.Problem.BlackFace.BlackFacePreservedTours
public import SymPlGH.Complexity.TM2.ThreadedListFold.Semantics
public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding
public import SymPlGH.Diagram.CodeLabelledEncodingSize
public import SymPlGH.Diagram.CodeEncoding
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.CodeRawBackedSize
public import SymPlGH.Complexity.Structured.FixedUnaryPower
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize

/-!
# Input-paid size cap for all addressed face prefixes

The exact flag budget controls every intermediate geometry.
Each payload is copied from the source or a fixed coupon, so the
original complete encoded size pays for all prefix states.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev U := unaryNatBitEncoding

variable {K : Type} [Zero K] {d : ℕ}
variable (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K)
variable (product_word traceWord : FaceHostWord)

end SymPlGH.Record
