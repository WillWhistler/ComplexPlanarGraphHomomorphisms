module

public import SymPlGH.Bridge.Group.GroupActualFaceLensFirstReadout
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductFoldTable
public import SymPlGH.Bridge.Group.GroupActualUnaryTailRecord
/-!
# Actual conjugation product and final face-charge readout

After the base cable and proper-prefix passages, two actual product
boxes merge the consecutive physical ports `y, c, z` into the ordered
product `z*c*y` in `G`. The actual left readout copies that charge to a
last neutral cable while retaining its physical tail. The table is a
finite sum with coefficient-one product and readout constraints.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {G F : Type} [Group G] [Field F] {d : ℕ}
    {palette : Palette F d} {basis : G ≃ Domain d} {k R : ℕ}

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
