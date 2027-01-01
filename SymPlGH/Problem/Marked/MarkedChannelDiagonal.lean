module

public import SymPlGH.Core.ChannelReadoutProjection
public import SymPlGH.Core.UniformPointCopyCompression
public import SymPlGH.Problem.NeutralCodeMapBank

/-!
# An ordinary channel's diagonal read by COPY

The same placed COPY acts at the two ends of the channel.
Its genuine adjoint closes the output pair. Changing the
matrix indexing to the readout convention just transposes the
already finite ray set.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {word : Fin a → Bool}
  {I : Type} [Fintype I]

local notation "Colour" => Fin l ⊕ Fin r
local notation "Copy" => (coordinatePairCopy : Matrix (I × I) I ℂ)
local notation "doubleWord" => Fin.append word word

end SymPlGH.TwoSorted.FramedProductData
