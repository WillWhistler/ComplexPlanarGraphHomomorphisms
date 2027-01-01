module

public import SymPlGH.Evaluation.Ordinary.ClassPinch

/-!
# Channels of Kraus families

Lemma 17.8 (the returns of a passage through the pinching). The
channel of a Kraus family `K` (`krausChannel`) has the entries `Σ_z K_z(i, j) conj K_z(i', j')`
(`krausChannel_apply`). Products of channels are channels of the products of the Kraus families
(`krausChannel_mul`), and the trace dual of a channel is the channel of the adjoint family
(`krausChannel_conjTranspose`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix ChannelProjection
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Kraus matrix of a family: `adjacentKraus (krausMat K) z = K z`. -/
def krausMat {Z : Type} (K : Z → Matrix I I ℂ) : Matrix (I × I) Z ℂ := fun p z => K z p.2 p.1

/-- **The channel of a Kraus family**, `X ↦ Σ_z K_z X K_z*`. -/
def krausChannel {Z : Type} [Fintype Z] (K : Z → Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  normalizedGramChannel (krausMat K) 1

/-- The adjacent Kraus family of the Kraus matrix of `K` is `K`. -/
theorem krausMat_adjacent {Z : Type} (K : Z → Matrix I I ℂ) (z : Z) :
    adjacentKraus (krausMat K) z = K z := by
  ext i j
  rfl

/-- The entries of the Kraus channel as sums of products of Kraus entries and their conjugates. -/
theorem krausChannel_apply {Z : Type} [Fintype Z] (K : Z → Matrix I I ℂ) (i i' j j' : I) :
    krausChannel K (i, i') (j, j') = ∑ z, K z i j * star (K z i' j') := by
  simp [krausChannel, normalizedGramChannel, adjacentChoiOperator, Matrix.mul_apply,
    Matrix.conjTranspose_apply, krausMat]

/-- The Kraus channel acts on entry vectors as `X ↦ ∑ K X Kᴴ`. -/
theorem krausChannel_mulVec {Z : Type} [Fintype Z] (K : Z → Matrix I I ℂ) (X : Matrix I I ℂ) :
    krausChannel K *ᵥ entries X = entries (∑ z, K z * X * (K z)ᴴ) := by
  rw [krausChannel, normalizedGramChannel_kraus]
  simp only [Nat.cast_one, inv_one, one_smul, krausMat_adjacent, Matrix.mul_assoc]

/-- Every vector on pairs is the entry vector of a matrix. -/
theorem entries_surj (v : I × I → ℂ) : v = entries (Matrix.of fun i j => v (i, j)) := rfl

/-- **Products of channels** are channels of the products of the Kraus families. -/
theorem krausChannel_mul {Z₁ Z₂ : Type} [Fintype Z₁] [Fintype Z₂] (K₂ : Z₂ → Matrix I I ℂ)
    (K₁ : Z₁ → Matrix I I ℂ) :
    krausChannel K₂ * krausChannel K₁ = krausChannel (fun p : Z₂ × Z₁ => K₂ p.1 * K₁ p.2) := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [entries_surj v, ← Matrix.mulVec_mulVec, krausChannel_mulVec, krausChannel_mulVec,
    krausChannel_mulVec]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **The trace dual of a channel** is the channel of the adjoint family. -/
theorem krausChannel_conjTranspose {Z : Type} [Fintype Z] (K : Z → Matrix I I ℂ) :
    (krausChannel K)ᴴ = krausChannel (fun z => (K z)ᴴ) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  rw [Matrix.conjTranspose_apply, krausChannel_apply, krausChannel_apply, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [star_mul', star_star, Matrix.conjTranspose_apply]

end SymPlGH.Evaluation.Ordinary
