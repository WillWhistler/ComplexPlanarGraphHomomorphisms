module

public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.BinaryLastJoinKernel
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep
public import SymPlGH.Bridge.Group.GroupRightProductFanTernaryActual
public import SymPlGH.Bridge.Palette.PalettePositiveTailMerge

/-!
# Actual merge of the two rightmost physical group ports

An actual mixed `--+` multiplication box joins the final two
positive ports of an actual host. The gluing order reverses those two
inputs: the box reads the rightmost host label first. The finite-sum
law and item bound keep this order explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {G F : Type} [Group G] [Field F] {d : ℕ}

theorem GroupActualPhysicalProductStep.productBoxWord_eq_opposite :
    productBoxWord = oppositeParallelWord 2 1 := by
  funext i
  fin_cases i <;> simp [productBoxWord, oppositeParallelWord]
open GroupActualPhysicalProductStep

/-- Join the last two positive host ports to an actual mixed group
product box, leaving one positive product output. -/
def actualRightmostPhysicalProductStep (a : ℕ) (ha : 0 < a)
    (palette : Palette F d)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (a+2) => true))
    (box : PaletteFormalBoundary palette productBoxWord) :
    PaletteFormalBoundary palette
      (fun _ : Fin (a+1) => true) :=
  applyLastPositiveBlockOperator a 2 1 ha palette host
    (box.relabelColour productBoxWord_eq_opposite)

/-- The exact physical merge is a two-label sum with the product
table read in the correct reverse gluing order. -/
theorem actualRightmostPhysicalProductStep_sumValue
    (a : ℕ) (ha : 0 < a) (palette : Palette F d)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (a+2) => true))
    (box : PaletteFormalBoundary palette productBoxWord)
    (hostPrefix : Fin a → Domain d) (output : Domain d) :
    (actualRightmostPhysicalProductStep a ha palette host box).sourceValue
        (Fin.append hostPrefix ![output]) =
      ∑ middle : Fin 2 → Domain d,
        host.sourceValue
            (Fin.append hostPrefix (middle ∘ Fin.revPerm)) *
          box.sourceValue (Fin.append middle ![output]) := by
  unfold actualRightmostPhysicalProductStep
  rw [applyLastPositiveBlockOperator_sum_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour]

end SymPlGH.Bridge
