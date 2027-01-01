module

public import SymPlGH.Core.RectangularCornerPadding
public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates

/-!
# The normalized product of two current carriers

In the orthonormal atom coordinates, the product retains exactly
the pairs matched by the atom permutation of the second current.
The canonical vacua occupy the fixed atom.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition

variable {G : Type} [DecidableEq G]

/-- The component index of the second current determines the first. -/
private def currentProductPair (p : Equiv.Perm G) : G ↪ G × G :=
  ⟨fun h => (p h, h), fun _ _ e => congrArg Prod.snd e⟩

private theorem permutedAtomProduct_eq_transpose (p : Equiv.Perm G) :
    permutedAtomProduct p = (cornerRegisterEmbedding (currentProductPair p)).transpose := by
  ext i ⟨g, h⟩
  change (if g = p h ∧ i = h then (1 : ℂ) else 0) = if (g, h) = (p i, i) then 1 else 0
  by_cases same : i = h
  · subst i
    simp
  · have other : (g, h) ≠ (p i, i) := fun eq => same (congrArg Prod.snd eq).symm
    simp [same, other]

private theorem permutedAtomProduct_adjoint (p : Equiv.Perm G) :
    (permutedAtomProduct p)ᴴ = cornerRegisterEmbedding (currentProductPair p) := by
  ext i j
  simp only [permutedAtomProduct_eq_transpose, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    cornerRegisterEmbedding, Matrix.of_apply]
  split <;> simp

/-- The permuted atom product is a coisometry. -/
theorem permutedAtomProduct_coisometry [Fintype G] (p : Equiv.Perm G) :
    permutedAtomProduct p * (permutedAtomProduct p)ᴴ = 1 := by
  rw [permutedAtomProduct_adjoint, permutedAtomProduct_eq_transpose, cornerRegisterEmbedding_transpose_mul]

/-- The adjoint sends the fixed atom to the two original fixed atoms. -/
theorem permutedAtomProduct_adjoint_vacuum [Fintype G] (p : Equiv.Perm G) (z : G)
    (fixed : p z = z) :
    (permutedAtomProduct p)ᴴ *ᵥ Pi.single z 1 = Pi.single (z, z) 1 := by
  rw [permutedAtomProduct_adjoint, Matrix.mulVec_single_one]
  funext i
  change (if i = (p z, z) then (1 : ℂ) else 0) =
    (Pi.single (z, z) (1 : ℂ) : G × G → ℂ) i
  simp [fixed, Pi.single_apply]

/-- The product sends that pair of vacua to the vacuum of the product. -/
theorem permutedAtomProduct_vacuum [Fintype G] (p : Equiv.Perm G) (z : G)
    (fixed : p z = z) :
    permutedAtomProduct p *ᵥ Pi.single (z, z) 1 = Pi.single z 1 := by
  rw [← permutedAtomProduct_adjoint_vacuum p z fixed, Matrix.mulVec_mulVec,
    permutedAtomProduct_coisometry, Matrix.one_mulVec]

section Atoms

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual matrices forming the coordinates of a current basis. -/
def normalizedCurrentAtom (P : G → Matrix I I ℂ) (W : Matrix I I ℂ) (s : ℂ) (g : G) :
    Matrix I I ℂ :=
  s⁻¹ • (W * P g)

/-- Matrix multiplication in the common atom code has the indicated
coordinate matrix, including the common normalization scalar. -/
theorem normalizedCurrentAtom_mul
    (P : G → Matrix I I ℂ) (orthogonal : ∀ g h, P g * P h = if g = h then P g else 0)
    (V W : Matrix I I ℂ) (p : Equiv.Perm G)
    (unitary : Wᴴ * W = 1) (permutes : ∀ h, W * P h * Wᴴ = P (p h))
    (s : ℂ) (nonzero : s ≠ 0) (g h : G) :
    s • (normalizedCurrentAtom P V s g * normalizedCurrentAtom P W s h) =
      if g = p h then normalizedCurrentAtom P (V * W) s h else 0 := by
  have transport : P (p h) * W = W * P h := by
    rw [← permutes h, Matrix.mul_assoc (W * P h), unitary, Matrix.mul_one]
  have product : (V * P g) * (W * P h) =
      if g = p h then (V * W) * P h else 0 := by
    calc
      _ = V * (P g * P (p h)) * W := by rw [← transport, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = _ := by
        rw [orthogonal]
        by_cases matched : g = p h
        · subst g
          simp only [ite_true, Matrix.mul_assoc V, transport]
        · simp only [ite_eq_right matched, Matrix.mul_zero, Matrix.zero_mul]
  unfold normalizedCurrentAtom
  have normalize : s * s⁻¹ * s⁻¹ = s⁻¹ := by rw [mul_inv_cancel₀ nonzero, one_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, normalize, product]
  split <;> simp

end Atoms
end SymPlGH.TwoSorted
