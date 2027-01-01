module

public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageSourceCap
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# One source-paid printer for the actual charged-passage series

The complete initial gadget code and a unary passage count form the
sole input.  The machine computes a polynomial unary cap, frames the
passage markers, runs the capped actual-gate client, and returns the
complete gadget code.  Exactness requires an explicit structural
item budget for the initial raw-backed host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- A standard-TM2 printer for an input-selected number of physical
charged passages at an input-selected positive host width. -/
noncomputable def cyclicLeftPassageSourcePrinter
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ) (hk : 1 ≤ k)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveBlockHostInput F d ((k+1)+1) × ℕ)
      (PositiveBlockHostInput F d ((k+1)+1))
      (cyclicPassageSourceEncoding k signatureEncoding)
      (positiveBlockHostInputBitEncoding ((k+1)+1)
        signatureEncoding) := by
  let stateEncoding :=
    positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding
  let inputEncoding := cyclicPassageSourceEncoding k signatureEncoding
  let cap := cyclicPassageSourceCapProgram k R resources signatureEncoding
  let state := projectFirst stateEncoding unaryNatBitEncoding
  let steps := projectSecond stateEncoding unaryNatBitEncoding
  let markers := unaryMarkers.comp steps
  let packed := (cap.fanout state).fanout markers
  let folded := (cyclicLeftPassageCappedFold k R hk resources
    signatureEncoding).comp packed
  exact (projectSecond unaryNatBitEncoding stateEncoding).comp folded

end SymPlGH.Bridge
