module

public import SymPlGH.Statement.Relabel
public import SymPlGH.Bridge.Challenge.ChallengeOfficialPrintedFaceGaugeComponents

/-!
# Row order in a component decomposition

Connected components can be printed in a canonical order that differs
from the input vertex-row order. This module records the exact
row-permutation and edge-renaming relation needed by the component
value formula.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- Reordering complete vertex rows on either shore preserves the
Holant sum, because the row factors are multiplied commutatively. -/
theorem holant_rowPerm
    {K : Type} [CommSemiring K] {d e : ℕ}
    (palette : Palette K d)
    (firstLeft secondLeft firstRight secondRight : List (Row e))
    (hleft : firstLeft.Perm secondLeft)
    (hright : firstRight.Perm secondRight) :
    holant palette ⟨e, firstLeft, firstRight⟩ =
      holant palette ⟨e, secondLeft, secondRight⟩ := by
  unfold holant
  apply Finset.sum_congr rfl
  intro assignment _
  have hleftProd :=
    (hleft.map (rowValue palette.left assignment)).prod_eq
  have hrightProd :=
    (hright.map (rowValue palette.right assignment)).prod_eq
  rw [hleftProd, hrightProd]

end SymPlGH.Statement

namespace SymPlGH.Bridge

open SymPlGH.Statement

end SymPlGH.Bridge
