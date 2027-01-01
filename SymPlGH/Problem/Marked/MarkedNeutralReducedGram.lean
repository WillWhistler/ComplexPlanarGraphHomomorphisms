module

public import SymPlGH.Core.ChannelReadoutProjection
public import SymPlGH.Problem.Marked.MarkedNeutralTensorCut
public import SymPlGH.Problem.NeutralCodeMapBank

/-!
# Reduced Grams on a retained neutral interval

The cut of the tensor acts from the full discarded interval
to the retained interval. Sew its actual framed adjoint to
that same cut. Both retained legs keep their prescribed word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH
open scoped Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {retained : Fin a → Bool} {discard : Fin b → Bool}
  {X Y : Type} [Fintype X] [Fintype Y]

local notation "Colour" => Fin l ⊕ Fin r
local notation "read" => D.presentation.field.complexEmbedding

/-- A whole neutral tensor at an actual cut supplies the reduced
Gram on its retained code, with the discarded code unchanged
on the sewn interval. -/
theorem neutralReducedGram_mem
    (G : ResidueBoundaryGadget D.residuePalette (Fin.append retained discard)) (neutral : G.HasNeutralPorts)
    (leftChart : Matrix (Fin a → Colour) X ℂ) (rightChart : Matrix (Fin b → Colour) Y ℂ)
    (rightUnit : rightChartᴴ * rightChart = 1) (U : Matrix X Y ℂ) (scale : ℂ) (live : scale ≠ 0)
    (entry : (G.openNeutralTensor neutral).table.map read = scale • (leftChart * U * rightChartᴴ))
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    U * Uᴴ ∈ D.neutralCodeMapBank retained retained leftChart leftChart := by
  have actual : U ∈ D.neutralCodeMapBank (discard ∘ Fin.rev) retained rightChart leftChart :=
    ⟨G.openNeutralTensor neutral,scale,live,entry⟩
  obtain ⟨mirror,edges,left,right⟩ := D.exists_markedConjugatePlacement period positive periodic
  exact D.neutralCodeMapBank_series rightUnit
    (D.neutralCodeMapBank_adjoint mirror edges left right actual) actual

end SymPlGH.TwoSorted.FramedProductData
