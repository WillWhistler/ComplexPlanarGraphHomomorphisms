module

public import SymPlGH.Paper.Section15CentreInPairsStrings

@[expose] public section

/-!
# Lemmas 15.66, 15.67: the centre inside the pairs of loops, read through the inclusions

For isometries `ι_Z` onto the centre and `ι_J` onto the pairs of loops, the two insertions of the centre,
`ι_J^* ℓ ι_Z` (`z ↦ z ⊗ 𝟙`) and `ι_J^* ρ ι_Z` (`z ↦ 𝟙 ⊗ z`), carry the compressed product of the centre to the
compressed product of pairs and the unit to the unit; the product of the two insertions is the inclusion of
`Z ⊗ Z` in `J`, whose pairing with the unit of `J` is the product of the pairings with the unit of `Z`; and the
left insertion satisfies the Frobenius premise `ℓ₀^* v₀ (ℓ₀ ⊗ 1) = m₀ (1 ⊗ ℓ₀^*)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

variable (b : Bool) {Xz Xj : Type} [Fintype Xz] [DecidableEq Xz] [Fintype Xj] [DecidableEq Xj]
  (ιZ : Matrix (stringWire d (loopWord b)) Xz ℂ) (ιJ : Matrix (stringWire d (pairWord b)) Xj ℂ)

/-- **The left insertion of the centre in the pairs of loops**, `z ↦ ι_J^* (ι_Z z ⊗ 𝟙)`. -/
def centreLeft₀ : Matrix Xj Xz ℂ := ιJᴴ * pairLeftIns d b * ιZ

/-- **The right insertion of the centre in the pairs of loops**, `z ↦ ι_J^* (𝟙 ⊗ ι_Z z)`. -/
def centreRight₀ : Matrix Xj Xz ℂ := ιJᴴ * pairRightIns d b * ιZ

/-- **The inclusion of `Z ⊗ Z` in the pairs of loops**, `z ⊗ z' ↦ ι_J^* (ι_Z z ⊗ ι_Z z')`. -/
def centrePair₀ : Matrix Xj (Xz × Xz) ℂ := ιJᴴ * pairSplitIns d b * (ιZ ⊗ₖ ιZ)

variable {d b ιZ ιJ}
variable (hZ : ιZᴴ * ιZ = 1) (hZp : ιZ * ιZᴴ = centreProj d b) (hJ : ιJᴴ * ιJ = 1)
  (hJp : ιJ * ιJᴴ = pairLoopsProj d b)

include hZ hZp hJp in
theorem incl_centreLeft₀ : ιJ * centreLeft₀ d b ιZ ιJ = pairLeftIns d b * ιZ := by
  have hZι := centre_mul_iso hZ hZp
  calc ιJ * centreLeft₀ d b ιZ ιJ = pairLoopsProj d b * pairLeftIns d b * (centreProj d b * ιZ) := by
        rw [hZι, centreLeft₀]; simp only [← Matrix.mul_assoc]; rw [hJp]
    _ = pairLeftIns d b * (centreProj d b * ιZ) := by
        rw [← Matrix.mul_assoc, pairLoopsProj_pairLeftIns, Matrix.mul_assoc]
    _ = pairLeftIns d b * ιZ := by rw [hZι]

include hZ hZp hJp in
theorem incl_centreRight₀ : ιJ * centreRight₀ d b ιZ ιJ = pairRightIns d b * ιZ := by
  have hZι := centre_mul_iso hZ hZp
  calc ιJ * centreRight₀ d b ιZ ιJ = pairLoopsProj d b * pairRightIns d b * (centreProj d b * ιZ) := by
        rw [hZι, centreRight₀]; simp only [← Matrix.mul_assoc]; rw [hJp]
    _ = pairRightIns d b * (centreProj d b * ιZ) := by
        rw [← Matrix.mul_assoc, pairLoopsProj_pairRightIns, Matrix.mul_assoc]
    _ = pairRightIns d b * ιZ := by rw [hZι]

include hZ hZp hJp in
/-- **The left insertion is multiplicative**: `v₀ (ℓ₀ ⊗ ℓ₀) = ℓ₀ m₀`. -/
theorem centreLeft₀_mul :
    pairsMul₀ d b ιJ * (centreLeft₀ d b ιZ ιJ ⊗ₖ centreLeft₀ d b ιZ ιJ) =
      centreLeft₀ d b ιZ ιJ * centreMul₀ d b ιZ := by
  have hZι := centre_mul_iso hZ hZp
  have hk : (centreProj d b ⊗ₖ centreProj d b) * (ιZ ⊗ₖ ιZ) = ιZ ⊗ₖ ιZ := by
    rw [← Matrix.mul_kronecker_mul, hZι]
  calc pairsMul₀ d b ιJ * (centreLeft₀ d b ιZ ιJ ⊗ₖ centreLeft₀ d b ιZ ιJ)
      = ιJᴴ * pairsMul d b * ((ιJ * centreLeft₀ d b ιZ ιJ) ⊗ₖ (ιJ * centreLeft₀ d b ιZ ιJ)) := by
        rw [pairsMul₀, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = ιJᴴ * (pairsMul d b * ((pairLeftIns d b * centreProj d b) ⊗ₖ (pairLeftIns d b * centreProj d b))) *
          (ιZ ⊗ₖ ιZ) := by
        rw [incl_centreLeft₀ hZ hZp hJp]
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hZι]
    _ = ιJᴴ * pairLeftIns d b * (loopMul d b * (ιZ ⊗ₖ ιZ)) := by
        rw [pairsMul_pairLeftIns]
        simp only [Matrix.mul_assoc]
        rw [hk]
    _ = centreLeft₀ d b ιZ ιJ * centreMul₀ d b ιZ := by
        rw [centreMul₀_intertwine hZ hZp, centreLeft₀]; simp only [Matrix.mul_assoc]

include hZ hZp hJp in
/-- **The right insertion is multiplicative**: `v₀ (ρ₀ ⊗ ρ₀) = ρ₀ m₀`. -/
theorem centreRight₀_mul :
    pairsMul₀ d b ιJ * (centreRight₀ d b ιZ ιJ ⊗ₖ centreRight₀ d b ιZ ιJ) =
      centreRight₀ d b ιZ ιJ * centreMul₀ d b ιZ := by
  calc pairsMul₀ d b ιJ * (centreRight₀ d b ιZ ιJ ⊗ₖ centreRight₀ d b ιZ ιJ)
      = ιJᴴ * pairsMul d b * ((ιJ * centreRight₀ d b ιZ ιJ) ⊗ₖ (ιJ * centreRight₀ d b ιZ ιJ)) := by
        rw [pairsMul₀, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = ιJᴴ * (pairsMul d b * (pairRightIns d b ⊗ₖ pairRightIns d b)) * (ιZ ⊗ₖ ιZ) := by
        rw [incl_centreRight₀ hZ hZp hJp, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = ιJᴴ * pairRightIns d b * (loopMul d b * (ιZ ⊗ₖ ιZ)) := by
        rw [pairsMul_pairRightIns]; simp only [Matrix.mul_assoc]
    _ = centreRight₀ d b ιZ ιJ * centreMul₀ d b ιZ := by
        rw [centreMul₀_intertwine hZ hZp, centreRight₀]; simp only [Matrix.mul_assoc]

include hZ hZp hJp in
/-- **The product of the two insertions is the inclusion of `Z ⊗ Z`**: `v₀ (ℓ₀ ⊗ ρ₀) = ι₀`. -/
theorem centreLeft₀_mul_right :
    pairsMul₀ d b ιJ * (centreLeft₀ d b ιZ ιJ ⊗ₖ centreRight₀ d b ιZ ιJ) = centrePair₀ d b ιZ ιJ := by
  calc pairsMul₀ d b ιJ * (centreLeft₀ d b ιZ ιJ ⊗ₖ centreRight₀ d b ιZ ιJ)
      = ιJᴴ * pairsMul d b * ((ιJ * centreLeft₀ d b ιZ ιJ) ⊗ₖ (ιJ * centreRight₀ d b ιZ ιJ)) := by
        rw [pairsMul₀, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = ιJᴴ * (pairsMul d b * (pairLeftIns d b ⊗ₖ pairRightIns d b)) * (ιZ ⊗ₖ ιZ) := by
        rw [incl_centreLeft₀ hZ hZp hJp, incl_centreRight₀ hZ hZp hJp, Matrix.mul_kronecker_mul]
        simp only [Matrix.mul_assoc]
    _ = centrePair₀ d b ιZ ιJ := by rw [pairsMul_pairLeftIns_pairRightIns, centrePair₀]

include hZ hZp in
/-- **The left insertion carries the unit to the unit**: `ℓ₀ (ι_Z^* 𝟙) = ι_J^* 𝟙`. -/
theorem centreLeft₀_unit : centreLeft₀ d b ιZ ιJ * centreUnit₀ d b ιZ = pairsUnit₀ d b ιJ := by
  have h1 : centreProj d b * loopOnes d b = loopOnes d b := by
    ext z ⟨⟩
    have := congrFun (centreProj_spec d b).2.2.2.2 z
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h2 : pairLeftIns d b * loopOnes d b = pairOnes d b := by
    ext r ⟨⟩
    have := congrFun (pairLeftIns_ones d b) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rw [centreLeft₀, centreUnit₀, pairsUnit₀, Matrix.mul_assoc, ← Matrix.mul_assoc ιZ, hZp, h1, Matrix.mul_assoc, h2]

include hZ hZp in
/-- **The right insertion carries the unit to the unit**: `ρ₀ (ι_Z^* 𝟙) = ι_J^* 𝟙`. -/
theorem centreRight₀_unit : centreRight₀ d b ιZ ιJ * centreUnit₀ d b ιZ = pairsUnit₀ d b ιJ := by
  have h1 : centreProj d b * loopOnes d b = loopOnes d b := by
    ext z ⟨⟩
    have := congrFun (centreProj_spec d b).2.2.2.2 z
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h2 : pairRightIns d b * loopOnes d b = pairOnes d b := by
    ext r ⟨⟩
    have := congrFun (pairRightIns_ones d b) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rw [centreRight₀, centreUnit₀, pairsUnit₀, Matrix.mul_assoc, ← Matrix.mul_assoc ιZ, hZp, h1, Matrix.mul_assoc, h2]

include hJp in
/-- **The pairing of the inclusion of `Z ⊗ Z` with the unit of `J`** is the product of the pairings with the unit
of `Z`: `(ι_J^* 𝟙)^* ι₀ = (ι_Z^* 𝟙)^* ⊗ (ι_Z^* 𝟙)^*`. -/
theorem pairsUnit₀_centrePair₀ :
    (pairsUnit₀ d b ιJ)ᴴ * centrePair₀ d b ιZ ιJ =
      ((centreUnit₀ d b ιZ)ᴴ ⊗ₖ (centreUnit₀ d b ιZ)ᴴ).submatrix (fun _ => ((), ())) id := by
  have hE : (pairOnes d b)ᴴ * pairLoopsProj d b = (pairOnes d b)ᴴ := by
    have h1 : pairLoopsProj d b * pairOnes d b = pairOnes d b := by
      ext r ⟨⟩
      have := congrFun (pairLoopsProj_spec d b).2.2.2.2 r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, (pairLoopsProj_spec d b).1] at this
  rw [pairsUnit₀, centrePair₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (pairOnes d b)ᴴ ιJ, hJp, hE]
  ext ⟨⟩ ⟨a, c⟩
  simp only [centreUnit₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.submatrix_apply,
    id, Matrix.kroneckerMap_apply, pairSplitIns, star_one, one_mul, Fintype.sum_prod_type, zero_mul]
  have hc : ∀ p, (∑ x₂, if pairSplit d b x₂ = p then (1 : ℂ) else 0) = 1 := fun p => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hc, one_mul, star_sum, star_mul', star_star, star_one, mul_one, Finset.sum_mul_sum]

/-- The pairs of loops lie below the pairs of the loop projections: `(Λ ⊗ Λ) E_J = E_J`. -/
theorem loopPairProj_pairLoopsProj : loopPairProj d b * pairLoopsProj d b = pairLoopsProj d b := by
  rw [pairLoopsProj, ← Matrix.mul_assoc, loopPairProj_comm, Matrix.mul_assoc, (loopPairProj_isOrth d b).idempotent]

/-- The first letter of a pair of loops, read against `𝟙` on the second, is a loop: `Λ ℓ^* (Λ ⊗ Λ) = ℓ^* (Λ ⊗ Λ)`. -/
theorem loopProj_pairLeftIns_adj :
    loopProj d b * (pairLeftIns d b)ᴴ * loopPairProj d b = (pairLeftIns d b)ᴴ * loopPairProj d b := by
  have hP := (loopProj_spec d b).2.2.2.1
  refine loop_matrix_ext_mulVec fun p => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [pairPV_single d b p, loopPairProj_pairPV, pairLeftIns_adj_pairPV, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    hP.idempotent]

include hZ hZp hJ hJp in
/-- **The Frobenius premise for the left insertion**: `ℓ₀^* v₀ (ℓ₀ ⊗ 1) = m₀ (1 ⊗ ℓ₀^*)`. -/
theorem centreLeft₀_frob :
    (centreLeft₀ d b ιZ ιJ)ᴴ * pairsMul₀ d b ιJ * (centreLeft₀ d b ιZ ιJ ⊗ₖ (1 : Matrix Xj Xj ℂ)) =
      centreMul₀ d b ιZ * ((1 : Matrix Xz Xz ℂ) ⊗ₖ (centreLeft₀ d b ιZ ιJ)ᴴ) := by
  have hZι := centre_mul_iso hZ hZp
  have hZιh : ιZᴴ * centreProj d b = ιZᴴ := by
    have := congrArg Matrix.conjTranspose hZι
    rwa [Matrix.conjTranspose_mul, (centreProj_spec d b).1] at this
  have hI := incl_centreLeft₀ hZ hZp hJp
  have hEι : pairLoopsProj d b * ιJ = ιJ := by rw [← hJp, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hJΛ : loopPairProj d b * ιJ = ιJ := by
    conv_lhs => rw [← hEι]
    rw [← Matrix.mul_assoc, loopPairProj_pairLoopsProj, hEι]
  have hEl : pairLoopsProj d b * (pairLeftIns d b * ιZ) = pairLeftIns d b * ιZ := by
    rw [← hJp, Matrix.mul_assoc, ← Matrix.mul_assoc ιJᴴ]; exact hI
  have hElh : (pairLeftIns d b * ιZ)ᴴ * pairLoopsProj d b = (pairLeftIns d b * ιZ)ᴴ := by
    have := congrArg Matrix.conjTranspose hEl
    rwa [Matrix.conjTranspose_mul, (pairLoopsProj_spec d b).1] at this
  have hLh : (centreLeft₀ d b ιZ ιJ)ᴴ * ιJᴴ = (pairLeftIns d b * ιZ)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hI]
  have hw : loopProj d b * ((pairLeftIns d b)ᴴ * ιJ) = (pairLeftIns d b)ᴴ * ιJ := by
    rw [← hJΛ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, loopProj_pairLeftIns_adj, Matrix.mul_assoc]
  calc (centreLeft₀ d b ιZ ιJ)ᴴ * pairsMul₀ d b ιJ * (centreLeft₀ d b ιZ ιJ ⊗ₖ (1 : Matrix Xj Xj ℂ))
      = ((centreLeft₀ d b ιZ ιJ)ᴴ * ιJᴴ) * pairsMul d b * ((ιJ * centreLeft₀ d b ιZ ιJ) ⊗ₖ ιJ) := by
        rw [pairsMul₀]; simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = (pairLeftIns d b * ιZ)ᴴ * pairsMul d b *
          ((pairLeftIns d b * centreProj d b * ιZ) ⊗ₖ (loopPairProj d b * ιJ)) := by
        rw [hLh, hI, hJΛ, Matrix.mul_assoc (pairLeftIns d b), hZι]
    _ = ιZᴴ * ((pairLeftIns d b)ᴴ * pairsMul d b * ((pairLeftIns d b * centreProj d b) ⊗ₖ loopPairProj d b)) *
          (ιZ ⊗ₖ ιJ) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = ιZᴴ * loopMul d b * ((centreProj d b * ιZ) ⊗ₖ ((pairLeftIns d b)ᴴ * loopPairProj d b * ιJ)) := by
        rw [pairLeftIns_adj_pairsMul, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = ιZᴴ * centreProj d b * loopMul d b *
          ((centreProj d b ⊗ₖ loopProj d b) * (ιZ ⊗ₖ ((pairLeftIns d b)ᴴ * ιJ))) := by
        rw [hZιh, ← Matrix.mul_kronecker_mul, hZι, hw, Matrix.mul_assoc (pairLeftIns d b)ᴴ, hJΛ]
    _ = ιZᴴ * (loopMul d b * (centreProj d b ⊗ₖ centreProj d b)) * (ιZ ⊗ₖ ((pairLeftIns d b)ᴴ * ιJ)) := by
        rw [← centre_mul_loop]; simp only [Matrix.mul_assoc]
    _ = centreMul₀ d b ιZ * ((1 : Matrix Xz Xz ℂ) ⊗ₖ (centreLeft₀ d b ιZ ιJ)ᴴ) := by
        rw [← hZp]
        simp only [centreMul₀, centreLeft₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hZ]

end SymPlGH.Paper.Section15Steps
