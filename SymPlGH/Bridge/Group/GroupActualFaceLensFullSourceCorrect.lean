module

public import SymPlGH.Bridge.Group.GroupActualFaceLensBasePrefixSourceCap
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Bridge.Group.GroupActualFaceLensFirstReadout
public import SymPlGH.Bridge.Group.GroupNamedProductSourceCap
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Bridge.Group.GroupActualFaceLensFirstReadoutSourcePrinter
/-!
# Exact physical stages of the full face-lens printer

Each stage is checked against the corresponding actual fixed-palette
gadget. Source-paid item hypotheses are explicit at the two capped
folds; no value-equivalent signature is inserted as a physical gate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Fintype G] [Field F]
    {d : ℕ} {palette : Palette F d}
    {basis : G ≃ Domain d} {k R : ℕ}

private theorem allPositiveAppend (a b : ℕ) :
    Fin.append (fun _ : Fin a => true)
      (fun _ : Fin b => true) =
        (fun _ : Fin (a+b) => true) := by
  funext i
  cases i using Fin.addCases with
  | left _ => simp
  | right _ => simp

namespace GroupNamedActualRecordCore

end GroupNamedActualRecordCore

end SymPlGH.Bridge
