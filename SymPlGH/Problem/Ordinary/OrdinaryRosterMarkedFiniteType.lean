module

public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead
public import SymPlGH.Problem.Marked.MarkedChannelFamily
public import SymPlGH.Problem.Marked.MarkedNeutralReducedGram
public import SymPlGH.Problem.Ordinary.OrdinaryRosterAssembly
public import SymPlGH.Core.Finite.FiniteUnitGramRays
/-!
# Whole-word finiteness from placed ordinary Gram reads

Both local Gram banks use the same ordinary coordinate chart.
The exact contraction certificate reads those banks in the
coefficient field of the fixed coupon roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical NumberField

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) (side : Bool) {C : Type} [Fintype C]
  (chart : Matrix (Fin 1 → Fin l ⊕ Fin r) C ℂ)

local notation "siteWord[" key "]" => (fun _ : Fin 1 => key)
local notation "pairWord[" key "]" => MarkedRectangularOperator.neutralChannelWord key
local notation "paired[" key "]" => bentCupInclusion key

/-- The trace-one single-port reads in the native neutral bank. -/
def normalizedNeutralSiteGrams : Set (Matrix C C ℂ) :=
  {G | G.trace = 1 ∧ G ∈ D.neutralCodeMapBank siteWord[side] siteWord[side] chart chart}

variable {K : Type} [Field K] [NumberField K]
  (embed : K →+* ℂ) (conjugate : K →+* K)

end SymPlGH.TwoSorted.FramedProductData
