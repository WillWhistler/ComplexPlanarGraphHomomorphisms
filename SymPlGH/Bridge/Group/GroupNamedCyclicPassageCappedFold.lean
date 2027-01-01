module

public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageStepPrinter
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Source-paid bounded iteration of actual charged passages

The step client has one fixed actual mirror gate and one varying-width
raw-backed host.  A physically encoded unary cap bounds every fold
state on all inputs.  When the displayed physical prefixes fit that
cap, the result is the exact iterated actual passage gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Apply one fixed named passage to the state carried by a framed
unit-marker list fold.  The width certificate is proof-erased. -/
noncomputable def cyclicLeftPassageClient
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (PositiveBlockHostInput F d ((k+1)+1) × Unit)
      (PositiveBlockHostInput F d ((k+1)+1))
      (prodBitEncoding
        (positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding)
        unitBitEncoding)
      (positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding) := by
  let stateEncoding :=
    positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding
  let host := projectFirst stateEncoding unitBitEncoding
  let step := (anyWidthCyclicLeftPassageStepPrinter k R resources
    signatureEncoding).comp host
  have hwidth : ∀ input : PositiveBlockHostInput F d ((k+1)+1) × Unit,
      ((k+1)+1)+1 ≤ (step.run input).1 := by
    intro input
    change ((k+1)+1)+1 ≤
      ((anyWidthCyclicLeftPassageStepPrinter k R resources
        signatureEncoding).run input.1).1
    rw [anyWidthCyclicLeftPassageStepPrinter_run_width]
    exact input.1.property
  exact step.certifyOutput hwidth

/-- One fixed actual positive cable supplies the reset object used
only if the encoded unary cap is exceeded. -/
def cyclicLeftPassageReset
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ) (hk : 1 ≤ k)
    (resources : ActualChargedPassageResources palette basis k R) :
    PositiveBlockHostInput F d ((k+1)+1) :=
  ⟨⟨(k+1)+(k+1), resources.coordinateCup.gadget⟩,
    by change ((k+1)+1)+1 ≤ (k+1)+(k+1); omega⟩

/-- Standard-TM2 bounded passage fold.  The cap and marker list are
physically present in the input; the reset branch makes runtime
polynomial even on malformed or undersized caps. -/
noncomputable def cyclicLeftPassageCappedFold
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ) (hk : 1 ≤ k)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((ℕ × PositiveBlockHostInput F d ((k+1)+1)) × List Unit)
      (ℕ × PositiveBlockHostInput F d ((k+1)+1))
      (inputEncoding
        (cappedThreadStateEncoding
          (positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding))
        unitBitEncoding)
      (cappedThreadStateEncoding
        (positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding)) :=
  cappedThreadFold
    (positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding)
    unitBitEncoding
    (cyclicLeftPassageClient k R resources signatureEncoding)
    (cyclicLeftPassageReset k R hk resources)

end SymPlGH.Bridge
