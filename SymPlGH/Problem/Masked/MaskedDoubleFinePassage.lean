module

public import SymPlGH.Problem.Masked.MaskedFineCycleBlocks
public import SymPlGH.Core.TwoProbeChartCompression

/-!
# The four-cycle restricted to both original fine shores

The one-shore reads are opposite orientations of the same plane
cycle. Both occupied fine charts therefore give one restriction,
with the COPY and unit laws on both of its strands.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} {D : MaskedHadamardClassNumbering Hᵀ T}

abbrev fineChart {V : Finset (Fin q)} {K : Matrix (Fin q) (Fin q) ℂ}
    (A : MaskedHadamardClassNumbering K V) : Matrix (Fin q) V ℂ :=
  (hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / V.card) × V) V ℂ).submatrix A.row id

private theorem fineChart_isometry {V : Finset (Fin q)} {K : Matrix (Fin q) (Fin q) ℂ}
    (A : MaskedHadamardClassNumbering K V) : (fineChart A)ᴴ * fineChart A = 1 := by
  let _ : Nonempty (Fin (Fintype.card (Fin q) / V.card)) := ⟨A.referenceClass⟩
  change ((hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / V.card) × V) V ℂ).submatrix
    A.row (Equiv.refl _))ᴴ * (hadamardClassIncidence.submatrix A.row (Equiv.refl _)) = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    hadamardClassIncidence_isometry, Matrix.submatrix_one_equiv]

private theorem originalFourCycle_swap :
    secondProbeExchange (checkerboardSourceCrossing Hᵀ)ᵀ = (checkerboardSourceCrossing H)ᵀ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.transpose_apply, checkerboardSourceCrossing, checkerboardEncoderPhase_apply,
    Matrix.of_apply, star_mul, star_star]
  ring

/-- The double fine compression in the original order of the
fine coordinates. -/
def doubleFineFourCycle (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering Hᵀ T) :
    Matrix (T × S) (S × T) ℂ :=
  (fineChart D ⊗ₖ fineChart C)ᴴ * ((checkerboardSourceCrossing H)ᵀ * (fineChart C ⊗ₖ fineChart D))

private theorem keptRange_of_slide {U V W : Type} [Fintype U] [DecidableEq U] [Fintype V] [Fintype W]
    (A : Matrix V W ℂ) (P : Matrix (V × U) (U × V) ℂ) (Q : Matrix (W × U) (U × W) ℂ)
    (slide : P * ((1 : Matrix U U ℂ) ⊗ₖ A) = (A ⊗ₖ (1 : Matrix U U ℂ)) * Q) :
    ∀ a b (v : W → ℂ), ∃ w : W → ℂ, passageBlock P a b *ᵥ (A *ᵥ v) = A *ᵥ w := by
  intro a b v
  refine ⟨passageBlock Q a b *ᵥ v,?_⟩
  rw [Matrix.mulVec_mulVec, (matrixCarrierNaturality_iff_block Q P A).mp slide a b, ← Matrix.mulVec_mulVec]

/-- Both sequences of the one-shore compressions give the same
double fine crossing and supply both resolutions of its blocks. -/
theorem doubleFineFourCycle_blocks (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : Matrix.IsHadamard H) :
    let W := doubleFineFourCycle C D
    W = restrictProbePassage (fineChart D) F.fineFourCycle ∧
    CheckerboardBlockProjections W ∧ CheckerboardBlockProjections (secondProbeExchange W) := by
  intro W
  let JL := fineChart C
  let JR := fineChart D
  let I := (1 : Matrix (Fin q) (Fin q) ℂ)
  let L := F.fineFourCycle
  let R := secondProbeExchange G.fineFourCycle
  let E := (checkerboardSourceCrossing H)ᵀ
  have fromL : E * (JL ⊗ₖ I) = (I ⊗ₖ JL) * L := F.fineFourCycle_slide hadamard
  have fromR : E * (I ⊗ₖ JR) = (JR ⊗ₖ I) * R := by
    have slide := secondProbeExchange_carrierSlide JR (checkerboardSourceCrossing Hᵀ)ᵀ
      G.fineFourCycle (G.fineFourCycle_slide hadamard.transpose)
    rw [originalFourCycle_swap] at slide
    exact slide
  obtain ⟨lRead,rRead,lSlide,rSlide⟩ := two_probe_chart_compression JL JR
    (fineChart_isometry C) (fineChart_isometry D) E L R fromL fromR
  change W = restrictProbePassage JR L at lRead
  change W = secondProbeExchange (restrictProbePassage JL (secondProbeExchange R)) at rRead
  have rightSlide : G.fineFourCycle * ((1 : Matrix T T ℂ) ⊗ₖ JL) =
      (JL ⊗ₖ (1 : Matrix T T ℂ)) * secondProbeExchange W :=
    secondProbeExchange_carrierSlide JL R W rSlide
  refine ⟨lRead,?_ ,?_⟩
  · rw [lRead]
    exact F.fineFourCycle_blocks.restrictProbe JR (fineChart_isometry D) (keptRange_of_slide JR L W lSlide)
  · rw [rRead]
    exact G.fineFourCycle_blocks.restrictProbe JL (fineChart_isometry C)
      (keptRange_of_slide JL G.fineFourCycle (secondProbeExchange W) rightSlide)

end SymPlGH.TwoSorted
