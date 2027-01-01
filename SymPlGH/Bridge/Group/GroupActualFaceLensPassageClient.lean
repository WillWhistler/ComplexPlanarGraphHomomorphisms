module

public import SymPlGH.Bridge.Group.GroupActualFaceLensOneCablePrinter
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Source-paid face-lens passage client

The threaded state carries a complete varying-width actual gadget
and the unary width of the already processed cable prefix. One
marker invokes one selected physical passage and advances the
prefix by the fixed cable width.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Complete state encoding for a physical host and unary processed
prefix width. -/
noncomputable def faceLensPassageStateEncoding
    (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (PositiveBlockHostInput F d ((k+1)+1) × ℕ) :=
  prodBitEncoding
    (positiveBlockHostInputBitEncoding ((k+1)+1)
      signatureEncoding) unaryNatBitEncoding

end SymPlGH.Bridge
