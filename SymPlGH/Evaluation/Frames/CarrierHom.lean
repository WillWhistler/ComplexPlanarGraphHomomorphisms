module

public import SymPlGH.Evaluation.Frames.CarrierTensor
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Maps of carriers natural for the codes (Lemma 13.19)

See Lemmas 13.19 and 15.16.

A matrix `M : Y ← X` between two carriers of a code family is natural (`Carrier.Hom P Q M`) when it
intertwines every block of every code passage, `B^Q_(a b) M = M B^P_(a b)`, the blockwise form of
`(1 ⊗ M) c_P = c_Q (M ⊗ 1)` (`matrixCarrierNaturality_iff_block`). Natural maps are closed under
identity, composition, sums, scalars and adjoints (the blocks of a carrier are Hermitian), under the
tensor product of carriers (`Hom.kron`: the blocks of a tensor carrier are
`Σ_h B^P_(h b) ⊗ B^Q_(a h)`), and the associator of the tensor product is natural (`Hom.assoc`). A
subspace kept by the blocks includes naturally (`Hom.restrict`); a natural map with a two-sided
scalar inverse has a natural inverse (`Hom.inverse`); the range of a natural isometry is kept by the
blocks of the target, and the restricted blocks are those of the source (`Hom.keeps`,
`Hom.restrict_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {X Y Z W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **A map of carriers natural for the codes**: it intertwines every block of every code
passage. -/
def Hom (P : F.Carrier X) (Q : F.Carrier Y) (M : Matrix Y X ℂ) : Prop :=
  ∀ s a b, passageBlock (Q.pass s) a b * M = M * passageBlock (P.pass s) a b

/-- The associator of the tensor product of carriers. -/
def assocMat (X Y Z : Type) [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    Matrix ((X × Y) × Z) (X × (Y × Z)) ℂ :=
  Matrix.of fun a b => if a.1.1 = b.1 ∧ a.1.2 = b.2.1 ∧ a.2 = b.2.2 then 1 else 0

/-- Right multiplication by the associator matrix reindexes the column `(x, (y, z))` as `((x, y),
    z)`. -/
theorem mul_assocMat_apply {V : Type} [Fintype V] (B : Matrix V ((X × Y) × Z) ℂ) (v : V) (x : X)
    (y : Y) (z : Z) : (B * assocMat X Y Z) v (x, (y, z)) = B v ((x, y), z) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · simp [assocMat]
  · rintro ⟨⟨x', y'⟩, z'⟩ _ h
    simp only [assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      exact absurd rfl h
    · rw [mul_zero]
  · simp

/-- Left multiplication by the associator matrix reindexes the row `((x, y), z)` as `(x, (y, z))`. -/
theorem assocMat_mul_apply {V : Type} [Fintype V] (B : Matrix (X × (Y × Z)) V ℂ) (x : X) (y : Y)
    (z : Z) (v : V) : (assocMat X Y Z * B) ((x, y), z) v = B (x, (y, z)) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, (y, z))]
  · simp [assocMat]
  · rintro ⟨x', ⟨y', z'⟩⟩ _ h
    simp only [assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      exact absurd rfl h
    · rw [zero_mul]
  · simp

namespace Hom

variable {P : F.Carrier X} {Q : F.Carrier Y} {R : F.Carrier Z} {S : F.Carrier W}

/-- The identity matrix is a map of carriers from any carrier to itself. -/
theorem id (P : F.Carrier X) : Hom P P 1 := fun _ _ _ => by rw [Matrix.mul_one, Matrix.one_mul]

/-- Maps of carriers compose: if `M` maps `P` to `Q` and `N` maps `Q` to `R`, then `N * M` maps `P`
    to `R`. -/
theorem comp {M : Matrix Y X ℂ} {N : Matrix Z Y ℂ} (h₁ : Hom P Q M) (h₂ : Hom Q R N) :
    Hom P R (N * M) := fun s a b => by
  rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

/-- A scalar multiple of a map of carriers is a map of carriers. -/
theorem smul {M : Matrix Y X ℂ} (c : ℂ) (h : Hom P Q M) : Hom P Q (c • M) := fun s a b => by
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

/-- The sum of two maps of carriers between the same carriers is a map of carriers. -/
theorem add {M N : Matrix Y X ℂ} (h₁ : Hom P Q M) (h₂ : Hom P Q N) : Hom P Q (M + N) :=
  fun s a b => by rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂]

/-- **The adjoint of a natural map is natural**, the blocks being Hermitian. -/
theorem adjoint {M : Matrix Y X ℂ} (h : Hom P Q M) : Hom Q P Mᴴ := fun s a b => by
  have e := congrArg conjTranspose (h s a b)
  rw [conjTranspose_mul, conjTranspose_mul, ((Q.magic s).hermitian a b).eq,
    ((P.magic s).hermitian a b).eq] at e
  exact e.symm

/-- **The tensor product of natural maps is natural.** -/
theorem kron {P' : F.Carrier Z} {Q' : F.Carrier W} {M : Matrix Z X ℂ} {N : Matrix W Y ℂ}
    (h₁ : Hom P P' M) (h₂ : Hom Q Q' N) : Hom (P.tensor Q) (P'.tensor Q') (M ⊗ₖ N) :=
  fun s a b => by
    simp only [tensor_pass, passageBlock_successiveCarrierPassage]
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₂]

/-- **The associator of the tensor product of carriers is natural.** -/
theorem assoc (P : F.Carrier X) (Q : F.Carrier Y) (R : F.Carrier Z) :
    Hom (P.tensor (Q.tensor R)) ((P.tensor Q).tensor R) (assocMat X Y Z) := fun s a b => by
  ext ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  rw [mul_assocMat_apply, assocMat_mul_apply]
  simp only [tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **A subspace kept by the blocks includes naturally.** -/
theorem restrict (P : F.Carrier X) (J : Matrix X Z ℂ) (iso : Jᴴ * J = 1)
    (inv : ∀ s a b, passageBlock (P.pass s) a b * J = J * (Jᴴ * passageBlock (P.pass s) a b * J)) :
    Hom (P.restrict J iso inv) P J := fun s a b => by
  rw [restrict_pass, passageBlock_restrictPass]
  exact inv s a b

/-- **A blockwise intertwiner with a two-sided scalar inverse has an intertwining inverse.** -/
theorem blocks_inverse {U : Type} {p : Matrix (X × U) (U × X) ℂ} {q : Matrix (Y × U) (U × Y) ℂ}
    {M : Matrix Y X ℂ} (h : ∀ a b, passageBlock q a b * M = M * passageBlock p a b)
    (M' : Matrix X Y ℂ) (c : ℂ) (hc : c ≠ 0) (left : M' * M = c • 1) (right : M * M' = c • 1)
    (a b : U) : passageBlock p a b * M' = M' * passageBlock q a b := by
  have e : M' * (passageBlock q a b * M) * M' = M' * (M * passageBlock p a b) * M' := by
    rw [h]
  have lhs : M' * (passageBlock q a b * M) * M' = c • (M' * passageBlock q a b) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, right, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul]
  have rhs : M' * (M * passageBlock p a b) * M' = c • (passageBlock p a b * M') := by
    rw [← Matrix.mul_assoc, left, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [lhs, rhs] at e
  exact (smul_right_injective _ hc e).symm

/-- **A natural map with a two-sided scalar inverse has a natural inverse.** -/
theorem inverse {M : Matrix Y X ℂ} (h : Hom P Q M) (M' : Matrix X Y ℂ) (c : ℂ) (hc : c ≠ 0)
    (left : M' * M = c • 1) (right : M * M' = c • 1) : Hom Q P M' := fun s a b => by
  have e : M' * (passageBlock (Q.pass s) a b * M) * M' = M' * (M * passageBlock (P.pass s) a b) * M' := by
    rw [h]
  have lhs : M' * (passageBlock (Q.pass s) a b * M) * M' = c • (M' * passageBlock (Q.pass s) a b) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, right, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul]
  have rhs : M' * (M * passageBlock (P.pass s) a b) * M' = c • (passageBlock (P.pass s) a b * M') := by
    rw [← Matrix.mul_assoc, left, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [lhs, rhs] at e
  exact (smul_right_injective _ hc e).symm

/-- **The range of a natural isometry is kept by the blocks of the target.** -/
theorem keeps {M : Matrix Y X ℂ} (h : Hom P Q M) (iso : Mᴴ * M = 1) (s : σ) (a b : F.X s) :
    passageBlock (Q.pass s) a b * M = M * (Mᴴ * passageBlock (Q.pass s) a b * M) := by
  rw [Matrix.mul_assoc Mᴴ, h, ← Matrix.mul_assoc Mᴴ, iso, Matrix.one_mul]

end Hom

/-- **A passage-level naturality square for every code gives a natural map.** -/
theorem hom_of_pass {P : F.Carrier X} {Q : F.Carrier Y} {M : Matrix Y X ℂ}
    (h : ∀ s, Q.pass s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * P.pass s) : Hom P Q M := fun s =>
  (matrixCarrierNaturality_iff_block _ _ M).mp (h s)

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
