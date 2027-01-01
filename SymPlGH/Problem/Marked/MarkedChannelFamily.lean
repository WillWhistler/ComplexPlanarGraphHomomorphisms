module

public import SymPlGH.Core.Finite.FiniteAnchoredChannels
public import SymPlGH.Core.AnchoredGramChannels
public import SymPlGH.Core.OnePortGramProjection
public import SymPlGH.Problem.NeutralCodeMapBank
public import SymPlGH.Problem.Marked.MarkedChannelDiagonal
public import SymPlGH.Problem.Marked.MarkedChannelRotation
public import SymPlGH.Problem.Marked.MarkedSupportedCup
/-!
# Finite adjacent Grams on one native ordinary code

Both readouts use the same neutral COPY and framed adjoints.
The real supported chart identifies the Choi operator with
the rotated cut. The two one-site projections give its
normalized anchors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) (side : Bool) {I : Type} [Fintype I]
  (chart : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)
  (real : ∀ x i, star (chart x i) = chart x i)
  (unit : chartᴴ * chart = 1)

local notation "siteWord[" key "]" => (fun _ : Fin 1 => key)
local notation "pairWord[" key "]" => MarkedRectangularOperator.neutralChannelWord key
local notation "paired[" key "]" => bentCupInclusion key

variable
  (copy : (coordinatePairCopy : Matrix (I × I) I ℂ) ∈ D.neutralCodeMapBank siteWord[side] pairWord[side] chart paired[chart])
  (finite : (projectiveRay ℂ '' D.neutralCodeMapBank siteWord[side] siteWord[side] chart chart).Finite)
  (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1)

end SymPlGH.TwoSorted.FramedProductData
