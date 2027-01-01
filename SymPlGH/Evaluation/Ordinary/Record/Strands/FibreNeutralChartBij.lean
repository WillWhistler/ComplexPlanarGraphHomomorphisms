module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreUnitImpl
public import SymPlGH.Evaluation.Ordinary.NeutralFrame
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairNeutralUnits

/-!
# The matrix-unit vectors of the neutral fibre are a basis

See Lemma 17.16.

The graded blocks of a finite `*`-superalgebra are the ranges of isometries `V_l` with `Σ_l V_l V_l† = 1`, so the
dimension is the sum of the dimensions of the blocks (`EvenBlocks.N_eq_sum_k`). Matrix-unit vectors whose diagonal
ones of a block sum to the image of a nonzero block unit are nonzero (`VecUnits.ne_zero`), hence independent
(`unitChart_injective`); when the blocks, numbered by `Blk`, all have the dimension `B²`, they are as many as the
dimension of the fibre, so the chart `X ↦ Σ X_{ipq} x_{ipq}` of the matrix-unit vectors of the neutral fibre is a
bijection at every label (`exists_neutralVecUnits_bij`, on the fibre over the pairs `pair_exists_neutralVecUnits_bij`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix

/-- **The dimension of a finite `*`-superalgebra is the sum of the dimensions of its graded blocks.** -/
theorem EvenBlocks.N_eq_sum_k {A : FinSuperStarAlgebra} (Z : A.EvenBlocks) : A.N = ∑ l, Z.k l := by
  have h1 : (1 : Matrix (Fin A.N) (Fin A.N) ℂ) = ∑ l, Z.V l * (Z.V l)ᴴ := by
    rw [← leftMat_u, ← Z.sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => (Z.range l).symm
  have h2 := congrArg Matrix.trace h1
  rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum] at h2
  have h3 : ∀ l, (Z.V l * (Z.V l)ᴴ).trace = (Z.k l : ℂ) := fun l => by
    rw [Matrix.trace_mul_comm, Z.iso l, Matrix.trace_one, Fintype.card_fin]
  simp only [h3] at h2
  exact_mod_cast h2

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Ordinary.TypedRecord (BlockAlg)
open scoped Matrix Kronecker BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N : Word L} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- The vector product with zero on the left is zero. -/
theorem vecProd_zero_left (m : R.Fam (.tensor N N) N) {a b c : Lab} (v : R.Idx N b c → ℂ) :
    R.vecProd m (0 : R.Idx N a b → ℂ) v = 0 := by
  have h : relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k c) b (0 : R.Idx N a b → ℂ) v = 0 := by
    funext p; simp [relTensorVec]
  simp only [vecProd, h, mulVec_zero]

/-- The vector product with zero on the right is zero. -/
theorem vecProd_zero_right (m : R.Fam (.tensor N N) N) {a b c : Lab} (u : R.Idx N a b → ℂ) :
    R.vecProd m u (0 : R.Idx N b c → ℂ) = 0 := by
  have h : relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k c) b u (0 : R.Idx N b c → ℂ) = 0 := by
    funext p; simp [relTensorVec]
  simp only [vecProd, h, mulVec_zero]

variable {x : Blk → Fin B → Fin B → ∀ a : Lab, R.Idx N a a → ℂ} {μ : F.homSpan (.tensor N N) N}
  {η : F.homSpan .empty N} (hx : VecUnits (R.mulFam μ) (R.cupVec μ η) (R.unitVec η) x)

include hx in
/-- **Matrix-unit vectors are nonzero** when the diagonal ones of every block have a nonzero sum. -/
theorem vecUnits_ne_zero (a : Lab) (hz : ∀ i, ∑ p, x i p p a ≠ 0) (i : Blk) (p q : Fin B) : x i p q a ≠ 0 := by
  have hd : ∀ p, x i p p a ≠ 0 := by
    intro p hp
    refine hz i (Finset.sum_eq_zero fun r _ => ?_)
    have e1 := hx.mul a i r p i p p
    have e2 := hx.mul a i r p i p r
    rw [ite_eq_left ⟨rfl, rfl⟩] at e1
    simp only [true_and, ite_true] at e2
    rw [← e1, hp, vecProd_zero_right, vecProd_zero_left] at e2
    exact e2.symm
  intro h0
  have e := hx.mul a i p q i q p
  simp only [true_and, ite_true] at e
  rw [h0, vecProd_zero_left] at e
  exact hd p e.symm

include hx in
/-- **The chart of nonzero matrix-unit vectors is injective.** -/
theorem unitChart_injective (a : Lab) (hne : ∀ i p q, x i p q a ≠ 0) : Function.Injective (R.unitChart x a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  funext i
  ext p q
  have hs : (Pi.single i (Matrix.single p p 1) * X * Pi.single i (Matrix.single q q 1) : BlockAlg Blk B) =
      X i p q • Pi.single i (Matrix.single p q 1) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.mul_apply, Pi.single_eq_same, Pi.smul_apply, Matrix.single_mul_mul_single, one_mul, mul_one,
        Matrix.smul_single, smul_eq_mul]
    · simp [hj]
  have h := congrArg (R.unitChart x a) hs
  rw [R.unitChart_mul hx, R.unitChart_mul hx, hX, vecProd_zero_right, vecProd_zero_left, _root_.map_smul,
    R.unitChart_single] at h
  rcases smul_eq_zero.mp h.symm with h2 | h2
  · exact h2
  · exact absurd h2 (hne i p q)

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hfrob : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
  (hstar : ∀ (a : Lab) (x : R.Idx N a a → ℂ), ∃ x', (R.leftMulMat μ x a)ᴴ = R.leftMulMat μ x' a)
  (hgr : ∀ (a : Lab) (x : R.Idx N a a → ℂ),
    gradingOp (par N a a) * R.leftMulMat μ x a * gradingOp (par N a a) =
      R.leftMulMat μ (gradingOp (par N a a) *ᵥ x) a)

end RegularFibre

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)
  {N : Word L} {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N}
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hfrob : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
