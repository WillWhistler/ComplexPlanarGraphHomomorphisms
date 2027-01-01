module

public import SymPlGH.Problem.Projected.ProjectedHostRootSubstitution

/-!
# Substitute the exact original COPY coefficients at the two contours

Each placed contour must read its original regular column in the
occupied chart. The surrounding product and strip maps remain
those of the resolved paid host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ)
  (strips : ℕ → ArchivedHostStrip (K := ℂ) (fun side => hostRegularVector (checkerboardRegularHost H side)))
  (fringe : ArchivedHostFringe → I → ℂ)

local notation "Saved" => LayeredHostProduct.value strips (Prod.fst ∘ Prod.snd : ArchivedHostFringe → Bool) fringe
local notation "Projected" => LayeredHostProduct.value strips ProjectedHostLeaf.shore

end SymPlGH.Record
