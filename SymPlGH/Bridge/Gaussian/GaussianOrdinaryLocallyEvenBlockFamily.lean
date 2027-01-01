module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEven
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryEvenAuxiliaryPrincipalOrder
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryFilteredEvenBlockFamily

/-!
# Exact even vertex blocks without coefficient support

Local parity alone constructs the ordered family of actual sparse
vertex blocks. Its numeric mode word covers every principal row,
because local evenness excludes the padded auxiliary dummy. This
interface includes even-parity chart entries whose Pfaffian is zero.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian

variable {P : Presentation 2}

/-- The official numeric even blocks for any locally even Boolean
assignment, including assignments with zero chart coefficients. -/
noncomputable def ordinaryLocallyEvenBlockFamily
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    List (EvenSkewBlock P.K) :=
  ordinaryFilteredEvenBlockFamilyOfEven tables signing input
    assignment (ordinaryLocallyEven_filteredBlocks
      tables input assignment heven)

/-- There is exactly one even block for every official public
vertex, including a zero-length occupied block. -/
theorem ordinaryLocallyEvenBlockFamily_length
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    (ordinaryLocallyEvenBlockFamily tables signing input
      assignment heven).length =
        input.val.left.length + input.val.right.length := by
  unfold ordinaryLocallyEvenBlockFamily
    ordinaryFilteredEvenBlockFamilyOfEven
  simp [ordinaryFilteredPlacedModeBlocks_length]

/-- The locally even family covers the exact complementary principal
matrix dimension. The proof uses its canonical word and the
coefficient-free even-auxiliary order theorem. -/
theorem ordinaryLocallyEvenBlockFamily_dimension
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    2 * evenBlockFamilyPairs
      (ordinaryLocallyEvenBlockFamily tables signing
        input assignment heven) =
      (ordinaryPrincipalLocalSupport tables input mask).card := by
  let blocks := ordinaryLocallyEvenBlockFamily tables signing
    input assignment heven
  have hword := ordinaryFilteredEvenBlockFamilyOfEven_word
    tables signing input assignment
      (ordinaryLocallyEven_filteredBlocks
        tables input assignment heven)
  have hlength := congrArg List.length hword
  simp only [List.length_ofFn, List.length_map] at hlength
  have haux := ordinaryLocallyEven_auxiliaryCount_even
    tables input assignment heven
  have hcard := ordinaryEvenAuxiliaryCompiledModeWord_card
    tables input.val input.property.1 assignment haux
      mask hoccupation
  change 2 * evenBlockFamilyPairs blocks = _
  exact hlength.trans hcard

end SymPlGH.Bridge.Gaussian
