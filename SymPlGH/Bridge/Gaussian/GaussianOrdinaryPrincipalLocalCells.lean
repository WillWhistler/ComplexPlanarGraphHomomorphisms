module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlacedBlockModeWord

/-!
# Principal cells of the actual ordinary sparse compiler

The partial-cup expansion restricts the local sparse matrix to the
complement of a physical edge mask. These lemmas carry the proved
vertex-cell and cross-vertex-zero rules through that exact increasing
principal order. The hypotheses identify a principal position with a
selected vertex position; constructing those identifications for each
supported term is the next comparison step.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

/-- Numeric principal modes left after removing a selected physical
wire mask, with every auxiliary mode retained. -/
noncomputable def ordinaryPrincipalLocalSupport
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (mask : Finset (Fin input.val.edgeCount)) :
    Finset (Fin (2 * (input.val.edgeCount +
      ordinaryAuxiliaryPairCount tables input.val))) :=
  canonicalFockModesOutsideMask
    (physicalMaskEmbedding
      (auxiliaryPairs :=
        ordinaryAuxiliaryPairCount tables input.val) mask)

/-- The exact complementary principal matrix of the *local* record
slot in the signed public sparse packet. -/
noncomputable def ordinaryPrincipalLocalMatrix
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (mask : Finset (Fin input.val.edgeCount)) :
    Matrix
      (Fin (ordinaryPrincipalLocalSupport tables input mask).card)
      (Fin (ordinaryPrincipalLocalSupport tables input mask).card)
      P.K :=
  occupiedQuadratic
    (sparseQuadraticMatrix
      (input.val.edgeCount +
        ordinaryAuxiliaryPairCount tables input.val)
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1)
    (ordinaryPrincipalLocalSupport tables input mask)

/-- Every principal entry reads the same two numeric cells in the
official local sparse-record packet. -/
theorem ordinaryPrincipalLocalMatrix_apply
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (mask : Finset (Fin input.val.edgeCount))
    (i j : Fin (ordinaryPrincipalLocalSupport
      tables input mask).card) :
    ordinaryPrincipalLocalMatrix tables signing input mask i j =
      numericSkewCell
        (((ordinaryPrincipalLocalSupport tables input mask).orderEmbOfFin
          rfl i).val,
         ((ordinaryPrincipalLocalSupport tables input mask).orderEmbOfFin
          rfl j).val)
        ((planeInputOrdinarySignedSparseDataProgram
          tables signing).run input).2.1 := rfl

end SymPlGH.Bridge.Gaussian
