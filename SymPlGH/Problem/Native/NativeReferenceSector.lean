module

public import SymPlGH.Problem.Native.NativeReferenceTensorField

/-!
# The two regular sectors of a paid original passage

The supported regular projection can be read at either end of the
same original marked word. Its complementary off-diagonal blocks
vanish already in the original field table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {Source : Type*} (A : Source → NativeReferenceChart R emb)
local notation "Colour" => Fin l ⊕ Fin r
local notation "K" => P.field.K

end SymPlGH.TwoSorted
