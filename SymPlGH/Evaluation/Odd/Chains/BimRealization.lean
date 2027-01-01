module

public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Decision.Spaces.Pair.IsoRealization

/-!
# The bimodules over the reference realized by matrices

See Section 43: words in bimodules over the reference are realized on their own
coordinates, each map by its matrix; the tensorators are the adjoints of the chosen isometric
coordinates of the balanced products, coisometries whose initial projections are the balancing
projections, and the unitors are the two actions (`bimTypedRealization`, `bimRealization`,
`exists_bimRealization`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- The permutation matrix of an equivalence is the reindexed identity. -/
theorem bim_ofEquiv_eq_submatrix {a b : Type*} [Fintype a] [DecidableEq a] [DecidableEq b]
    (e : b ≃ a) : ofEquiv e = (1 : Matrix a a ℂ).submatrix id e := by
  ext y x
  simp [Matrix.one_apply]

section Steps

variable {a b c d1 d2 d3 d4 : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d1]
  [Fintype d3] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d1]

/-- Matrix step for the associator of realized words: the comparison of the two bracketings through
    the embeddings is the reassociation. -/
theorem bim_assoc_real_step (E1 : Matrix (a × b) d1 ℂ) (E2 : Matrix (d1 × c) d2 ℂ)
    (E3 : Matrix (b × c) d3 ℂ) (E4 : Matrix (a × d3) d4 ℂ) :
    (((1 : Matrix a a ℂ) ⊗ₖ (((1 : Matrix b b ℂ) ⊗ₖ (1 : Matrix c c ℂ)) * E3)) * E4)ᴴ *
        ofEquiv (Equiv.prodAssoc a b c) *
        (((((1 : Matrix a a ℂ) ⊗ₖ (1 : Matrix b b ℂ)) * E1) ⊗ₖ (1 : Matrix c c ℂ)) * E2) =
      E4ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ E3ᴴ) *
        (1 : Matrix (a × (b × c)) (a × (b × c)) ℂ).submatrix id (Equiv.prodAssoc a b c) *
        (E1ᴴᴴ ⊗ₖ (1 : Matrix c c ℂ)) * E2ᴴᴴ := by
  simp only [one_kronecker_one, Matrix.one_mul, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose, bim_ofEquiv_eq_submatrix, Matrix.mul_assoc]

end Steps

variable {L : Type} (V : L → BimCat F)

end BimCat

end SymPlGH.Evaluation.Odd.Chains
