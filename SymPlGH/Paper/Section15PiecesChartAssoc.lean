module

public import SymPlGH.Paper.Section15PiecesChartPairClosed
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProduct
public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers

/-!
# Associativity of the product on the chart pair

The product on the whole pair of doubled wires is associative by the faithful opening
of the raw product of a braided host. The inclusion of the two grade-zero factors
intertwines that product with the compressed product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

section Carriers

variable {d} (c : FineCut d)

private theorem chart_pair_carrier_assoc :
    (c.cPairMulRaw ▷ (c.cHost ⊗ c.cHost)) ≫ c.cPairMulRaw =
      (α_ (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost)).hom ≫
        ((c.cHost ⊗ c.cHost) ◁ c.cPairMulRaw) ≫ c.cPairMulRaw := by
  have h₁ := (c.opens_pairMulRaw.whiskerRight (c.strands.hostObj ⊗ c.strands.hostObj)).comp
    c.opens_pairMulRaw
  have h₂ := (Opens.associator (c.strands.hostObj ⊗ c.strands.hostObj)
    (c.strands.hostObj ⊗ c.strands.hostObj) (c.strands.hostObj ⊗ c.strands.hostObj)).comp
      ((c.opens_pairMulRaw.whiskerLeft (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_pairMulRaw)
  have hh := Opens.eq c.r_pos h₁ h₂ c.crossings.pairMulRaw_assoc
  exact hh

private theorem chart_pair_matrix_assoc :
    PassedCarrier.mat c.cPairMulRaw * multiplyFirstPair (PassedCarrier.mat c.cPairMulRaw) =
      PassedCarrier.mat c.cPairMulRaw * ((1 : Matrix (c.cHost ⊗ c.cHost).Y (c.cHost ⊗ c.cHost).Y ℂ) ⊗ₖ
        PassedCarrier.mat c.cPairMulRaw) := by
  have h : PassedCarrier.mat c.cPairMulRaw *
        (PassedCarrier.mat c.cPairMulRaw ⊗ₖ (1 : Matrix (c.cHost ⊗ c.cHost).Y (c.cHost ⊗ c.cHost).Y ℂ)) =
      PassedCarrier.mat c.cPairMulRaw * ((1 : Matrix (c.cHost ⊗ c.cHost).Y (c.cHost ⊗ c.cHost).Y ℂ) ⊗ₖ
        PassedCarrier.mat c.cPairMulRaw) * Coord.permMatrix (Equiv.prodAssoc _ _ _) :=
    congrArg PassedCarrier.mat (chart_pair_carrier_assoc c)
  rw [multiplyFirstPair, submatrix_id_eq_mul_permMatrix, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
    Coord.permMatrix_mul_symm, Matrix.mul_one]

end Carriers

/-- The uncompressed product of pairs is associative on the whole wire. -/
theorem chart_pairsMul_assoc :
    pairsMul d true * multiplyFirstPair (pairsMul d true) =
      pairsMul d true * ((1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ) ⊗ₖ
        pairsMul d true) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  rw [pairsMul_eq_cPairMulRaw c]
  exact assoc_submatrix _ (pairCoords d) (chart_pair_matrix_assoc c)

/-- Associativity on the two grade-zero factors, read through any isometry onto their range. -/
theorem chart_pairsMul₀_assoc {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (stringWire d (pairWord true)) K ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    pairsMul₀ d true ι * multiplyFirstPair (pairsMul₀ d true ι) =
      pairsMul₀ d true ι * ((1 : Matrix K K ℂ) ⊗ₖ pairsMul₀ d true ι) := by
  have key (x y : K → ℂ) :
      ι *ᵥ (pairsMul₀ d true ι *ᵥ tv x y) = pairsMul d true *ᵥ tv (ι *ᵥ x) (ι *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, ← chart_pairsMul_iota d hι hp, ← Matrix.mulVec_mulVec, loop_kron_mulVec_tv]
  refine assoc_of_tv _ fun u v w => iso_mulVec_inj hι ?_
  rw [key, key, key, key, assoc_vec (chart_pairsMul_assoc d)]

end SymPlGH.Paper.Section15Steps
