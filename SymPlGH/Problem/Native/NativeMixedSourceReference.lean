module

public import SymPlGH.Core.MixedProbeSourceRailBraid
public import SymPlGH.Core.ProbeHalfBraidTransportUnique
public import SymPlGH.Problem.Native.NativeOneSourceRailBraid
public import SymPlGH.Problem.Native.NativeMixedSourceProbe

/-!
# The reference exchange in the original two source charts

The reference at the two cuts has the same normalized read. The
first source contributes the forward rail and the second contributes
its dual. Unitarity gives uniqueness after restriction to the letter.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I A B Y : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {aWord : Fin a → Bool} {bWord : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {Source : Type} {first last : Source}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "palette" => D.residuePalette
local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)

end SymPlGH.TwoSorted.FramedProductData
