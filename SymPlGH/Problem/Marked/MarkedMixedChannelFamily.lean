module

public import SymPlGH.Problem.Marked.MarkedMixedChannelChoi

/-!
# Finite adjacent Grams for an ordered pair of native ordinary codes

Channel composition keeps matched typed cut words. Each
endomorphism uses the COPY and binary readouts of its own code.
The rotated mixed Gram uses the two original one-site marginals
to identify its projected source and target.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {S : Type} {Code : S → Type} [∀ s, Fintype (Code s)]
  (shore : S → Bool) (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)

local notation "site[" q "]" => (fun _ : Fin 1 => q)
local notation "double[" q "]" => MarkedRectangularOperator.neutralChannelWord q
local notation "ordered_pair[" q "," p "]" => MarkedRectangularOperator.mixedChannelWord q p
local notation "pairChart[" J "]" => bentCupInclusion J

variable
  (real : ∀ s pins j, star (chart s pins j) = chart s pins j)
  (unit : ∀ s, (chart s)ᴴ * chart s = 1)
  (copy : ∀ s, (coordinatePairCopy : Matrix (Code s × Code s) (Code s) ℂ) ∈
    D.neutralCodeMapBank site[shore s] double[shore s] (chart s) pairChart[chart s])
  (finite : ∀ s, (projectiveRay ℂ '' D.neutralCodeMapBank site[shore s] site[shore s] (chart s) (chart s)).Finite)
  (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1)

end SymPlGH.TwoSorted.FramedProductData
