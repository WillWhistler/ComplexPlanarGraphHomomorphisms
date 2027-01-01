module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryChartScalarProduct
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalEvenBlockEntry
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCorrectedSignAlignment
public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySignedPfaffianExpansion

/-!
# Physical-mask expansion with the corrected ordinary signing

The public corrected sign bits print one exact oriented wire record
per edge. The partial-cup Pfaffian expansion applies to this actual
costed packet with all auxiliary modes retained in each local minor.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

private theorem correctedSignedWireWeight_listBit
    {K : Type} [CommRing K]
    (bits : List Bool) (index : ℕ)
    (hindex : index < bits.length) :
    (if bits[index] then (-1 : K) else 1) =
      ordinarySignedWireWeight (K := K)
        (boolFlipBit (bits[index]?.getD false)) := by
  rw [List.getElem?_eq_getElem hindex, Option.getD_some]
  simp only [ordinarySignedWireWeight,
    zmod2FlipBool_boolFlipBit]

private theorem canonicalWireEdges_bitWeight
    {K : Type} [CommRing K] {e : ℕ}
    (bits : List Bool) (hlen : bits.length = e) :
    canonicalWireEdges bits.length
      (fun edge => if bits[edge.val] then (-1 : K) else 1) =
    canonicalWireEdges e
      (fun edge => ordinarySignedWireWeight (K := K)
        (boolFlipBit (bits[edge.val]?.getD false))) := by
  cases hlen
  unfold canonicalWireEdges
  apply List.ofFn_inj.mpr
  funext edge
  refine Prod.ext rfl ?_
  exact correctedSignedWireWeight_listBit
    bits edge.val edge.isLt

/-- The corrected costed signing has the exact canonical physical
wire coefficients used by the termwise phase identity. -/
theorem ordinaryPlanarCorrectedWireSigning_canonicalRecords
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (ordinaryPlanarCorrectedWireSigning tables).records.run input =
      canonicalWireEdges input.val.edgeCount
        (fun edge => ordinarySignedWireWeight (K := P.K)
          (ordinaryListVector input.val
            ((planeInputOrdinaryCorrectedMaskProgram tables).run
              input) edge)) := by
  let bits :=
    (planeInputOrdinaryCorrectedMaskProgram tables).run input
  have hlength :=
    planeInputOrdinaryCorrectedMaskProgram_length tables input
  rw [ordinaryPlanarCorrectedWireSigning_records_run]
  simpa only [ordinaryListVector] using
    (canonicalWireEdges_bitWeight (K := P.K)
      bits hlength)

/-- Exact corrected signed-matrix expansion over public physical
masks. Each term is the actual complementary principal local matrix
weighted by the corrected selected-wire product. -/
theorem planeInputOrdinaryCorrectedPfaffian_maskExpansion
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    let aux := ordinaryAuxiliaryPairCount tables input.val
    let m := input.val.edgeCount + aux
    let localRecords :=
      ((planeInputOrdinarySparseDataProgram tables).run input).2.1
    let matrix := sparseQuadraticMatrix m localRecords
    let weight : Fin input.val.edgeCount → P.K :=
      fun edge => ordinarySignedWireWeight
        (ordinaryListVector input.val
          ((planeInputOrdinaryCorrectedMaskProgram tables).run
            input) edge)
    pfaffian (sparseQuadraticMatrix m
      (localRecords ++
        (ordinaryPlanarCorrectedWireSigning tables).records.run
          input)) =
      ∑ mask : Finset (Fin input.val.edgeCount),
        (∏ edge ∈ mask, weight edge) *
          pfaffian (occupiedQuadratic matrix
            (canonicalFockModesOutsideMask
              (physicalMaskEmbedding
                (auxiliaryPairs := aux) mask))) := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  dsimp only
  let aux := ordinaryAuxiliaryPairCount tables input.val
  let m := input.val.edgeCount + aux
  let localRecords :=
    ((planeInputOrdinarySparseDataProgram tables).run input).2.1
  let matrix := sparseQuadraticMatrix m localRecords
  let weight : Fin input.val.edgeCount → P.K :=
    fun edge => ordinarySignedWireWeight
      (ordinaryListVector input.val
        ((planeInputOrdinaryCorrectedMaskProgram tables).run input)
        edge)
  have hoff : EdgeListOffDiagonal localRecords :=
    planeInputOrdinarySparseDataProgram_localOffDiagonal
      tables input
  have hskew : ∀ i j, matrix j i = -matrix i j :=
    sparseQuadraticMatrix_skew m localRecords hoff
  have hwire := ordinaryPlanarCorrectedWireSigning_canonicalRecords
    tables input
  change pfaffian
      (sparseQuadraticMatrix m
        (localRecords ++
          (ordinaryPlanarCorrectedWireSigning tables).records.run
            input)) =
      ∑ mask : Finset (Fin input.val.edgeCount),
        (∏ edge ∈ mask, weight edge) *
          pfaffian (occupiedQuadratic matrix
            (canonicalFockModesOutsideMask
              (physicalMaskEmbedding
                (auxiliaryPairs := aux) mask)))
  rw [sparseQuadraticMatrix_append, hwire]
  change pfaffian (matrix +
      sparseQuadraticMatrix m
        (canonicalWireEdges input.val.edgeCount weight)) = _
  rw [sparseQuadraticMatrix_canonicalWireEdges_partial]
  exact pfaffian_add_partialCanonicalWire_eq_physicalMaskSum
    matrix hskew weight

end SymPlGH.Bridge.Gaussian
