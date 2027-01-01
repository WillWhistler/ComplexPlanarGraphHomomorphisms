module

public import SymPlGH.Core.OrdinarySupportedGramRead
public import SymPlGH.Problem.Marked.MarkedAdjacentGramFromCut
public import SymPlGH.Problem.Marked.MarkedNeutralReducedGram

/-!
# An exact adjacent cap read from its native cut

The coefficient array may store a fixed union of sorts. Its
support is restricted to the typed retained pair and the actual
discarded word. One placed chart equality supplies the three
normalized Gram reads used by the native channel argument.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH
open scoped Classical BigOperators

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {S : Type} {Code : S → Type} [∀ s, Fintype (Code s)]
  (shore : S → Bool) (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)
  {C A Z K : Type} [Fintype C] [Fintype A] [Fintype Z] [Field K]
  (embed : K →+* ℂ) (conjugate : K →+* K)

local notation "pairWord[" q "," p "]" => MarkedRectangularOperator.mixedChannelWord q p

/-- The ordered locations of a pair of code coordinates in the
exact two-port array. -/
def ordinaryCutPairCoordinates (coordinates : ∀ s, Code s ↪ C) (s t : S) : Code s × Code t ↪ (Fin 2 → C) where
  toFun p := ![coordinates s p.1,coordinates t p.2]
  inj' := by
    intro p q h
    exact Prod.ext ((coordinates s).injective (congrFun h 0)) ((coordinates t).injective (congrFun h 1))

/-- Gram membership follows from the exact support and a single
placed cut on the declared real charts. The discarded chart need
only be isometric on its restricted coordinate set. -/
theorem normalizedPlacedAdjacentCut_mem
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (real : ∀ s pins j, star (chart s pins j) = chart s pins j)
    (unit : ∀ s, (chart s)ᴴ * chart s = 1)
    (coordinates : ∀ s, Code s ↪ C) (s t : S)
    (discardCoordinates : Z ↪ A) (U : Matrix A (Fin 2 → C) K)
    (columnSupport : ∀ a p, p ∉ Set.range (ordinaryCutPairCoordinates coordinates s t) → U a p = 0)
    (rowSupport : ∀ a ∉ Set.range discardCoordinates, ∀ p, U a p = 0)
    {discard : Fin b → Bool}
    (G : ResidueBoundaryGadget D.residuePalette (Fin.append pairWord[shore s,shore t] discard))
    (neutral : G.HasNeutralPorts)
    (rightChart : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ) (rightUnit : rightChartᴴ * rightChart = 1)
    (scale : ℂ) (live : scale ≠ 0)
    (entry :
      let V := ((U.submatrix discardCoordinates (ordinaryCutPairCoordinates coordinates s t)).map embed)ᵀ
      (G.openNeutralTensor neutral).table.map D.presentation.field.complexEmbedding =
        scale • (adjacentCodeInclusion (chart s) (chart t) * V * rightChartᴴ))
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    normalizedOrdinaryReducedGram conjugate U ∈
      D.ordinaryTypedAdjacentGrams shore chart embed (fun s => coordinates s) := by
  let cols := ordinaryCutPairCoordinates coordinates s t
  let W := U.submatrix discardCoordinates id
  let V := ((U.submatrix discardCoordinates cols).map embed)ᵀ
  have restricted : normalizedOrdinaryReducedGram conjugate W = normalizedOrdinaryReducedGram conjugate U :=
    normalizedOrdinaryReducedGram_restrict_rows conjugate discardCoordinates U rowSupport
  have supported : ∀ a p, p ∉ Set.range cols → W a p = 0 :=
    fun a p outside => columnSupport (discardCoordinates a) p outside
  have read := supported_normalizedOrdinaryReducedGram conjugate embed compatible cols W supported
  dsimp only at read
  rw [restricted] at read
  have joint := D.neutralReducedGram_mem G neutral
    (adjacentCodeInclusion (chart s) (chart t)) rightChart rightUnit V scale live entry period positive periodic
  have normalized := D.traceNormalize_neutralAdjacentGram_mem shore chart real unit period positive periodic s t V joint
  refine Set.mem_iUnion_of_mem ((s,t) : S × S) ⟨read.1,?_⟩
  change ordinaryGramRead embed cols (normalizedOrdinaryReducedGram conjugate U) ∈
    insert 0 (D.normalizedNeutralMixedAdjacentGrams shore chart s t)
  rw [show ordinaryGramRead embed cols (normalizedOrdinaryReducedGram conjugate U) =
    ordinaryTraceNormalize (V * Vᴴ) from read.2]
  exact normalized

end SymPlGH.TwoSorted.FramedProductData
