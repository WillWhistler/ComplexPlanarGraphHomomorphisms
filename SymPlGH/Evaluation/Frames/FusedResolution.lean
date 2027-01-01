module

public import SymPlGH.Evaluation.Frames.FusedCompleteness
public import SymPlGH.Core.Physical.PhysicalRegularProductSupport
public import SymPlGH.Core.RegularProductMatchingSupport
public import SymPlGH.Core.Physical.PhysicalCableCopyRelabel
public import SymPlGH.Core.Physical.PhysicalCableCopyRange
public import SymPlGH.Core.Physical.PhysicalRegularSlotCopies

/-!
# The resolution of the outer bimodule on the sector of the fused frame (Lemma 13.27)

See Lemma 13.27. On the fused frame of `n + 2` slots (`CodeFamily.fusedMul`, the adjoint
of the grouped cable COPY `D` of the one-code library by `frameMul_eq_physicalCableCopy`)
let `Q` be the regular projection, `Λ` the projection on the sector of sorts `sort`, `E = Λ Q`, and
`ρ_g` the coherent exchange of the slot permutation `g`.

* `fD_regular`, `fD_sector`, `fD_exchange`: `D` intertwines `Q`, `Λ` (on either factor) and the
  exchanges: the projections are central for the frame product and the exchanges are algebra
  automorphisms.
* `fusedExchange_unit`: the exchanges fix the unit of the frame.
* `fused_resolution_complete`: `∑_g (1 ⊗ ρ_g)^* D E D^* (1 ⊗ ρ_g) (E ⊗ E) = E ⊗ E`, the identity
  `∑_g π_g^* π_g = I` before compression. It is read on the doubled cable from
  `doubled_complete`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The grouped cable COPY of the fused code on `n + 2` slots. -/
abbrev fD (n : ℕ) : Matrix ((Fin (n + 2) → F.Pt) × (Fin (n + 2) → F.Pt)) (Fin (n + 2) → F.Pt) ℂ :=
  physicalCableCopy (n := n) F.fR F.fR_square F.fR_braid

/-- The fused frame product on `n + 2` slots is the adjoint of the resolution map `fD n`. -/
theorem fusedMul_eq_fD (n : ℕ) : F.fusedMul (n + 2) = (F.fD n)ᴴ :=
  F.fused.frameMul_eq_physicalCableCopy n

/-- The resolution map `fD n` is an isometry. -/
theorem fD_iso (n : ℕ) : (F.fD n)ᴴ * F.fD n = 1 :=
  physicalCableCopy_adjoint_mul F.fR F.fR_square F.fR_braid F.fR_adjoint

/-- The resolution map intertwines the regular projection. -/
theorem fD_regular (n : ℕ) : (F.fQ n ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
    F.fD n = F.fD n * F.fQ n :=
  physicalCableCopy_regularSupport F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural

/-- The resolution map intertwines `1 ⊗ₖ Q` with the regular projection `Q`. -/
theorem fD_regular' (n : ℕ) : ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fQ n) *
    F.fD n = F.fD n * F.fQ n :=
  (physicalCableCopy_regularSupport_agree F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural).symm.trans (F.fD_regular n)

/-- The resolution map intertwines the doubled slot exchange with the slot exchange. -/
theorem fD_exchange (n : ℕ) (π : Perm (Fin (n + 2))) :
    (F.fρ n π ⊗ₖ F.fρ n π) * F.fD n = F.fD n * F.fρ n π :=
  physicalCableCopy_relabel F.fR F.fR_square F.fR_braid F.fR_natural π

/-- A nonzero entry of the resolution map connects tuples of the same sorts. -/
theorem fD_apply_ne_zero (n : ℕ) {x y z : Fin (n + 2) → F.Pt} (h : F.fD n (x, y) z ≠ 0) :
    (∀ i, (x i).1 = (z i).1) ∧ (∀ i, (y i).1 = (z i).1) := by
  apply F.fused_frameMul_ne_zero z x y
  rw [fusedMul_eq_fD, conjTranspose_apply]
  intro h'
  exact h (by simpa using h')

/-- The resolution map intertwines the sort projection of every sort word. -/
theorem fD_sector (n : ℕ) (sort : Fin (n + 2) → σ) :
    (F.sortProjection sort ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * F.fD n =
      F.fD n * F.sortProjection sort := by
  ext ⟨x, y⟩ z
  simp only [Matrix.mul_apply, kronecker_apply, sortProjection, diagonal_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : F.fD n (x, y) z = 0
  · simp [h]
  · have hs := F.fD_apply_ne_zero n h
    have e : (∀ i, (x i).1 = sort i) ↔ (∀ i, (z i).1 = sort i) := by
      constructor
      · intro hx i; rw [← hs.1 i, hx]
      · intro hz i; rw [hs.1 i, hz]
    simp only [e]

/-- The resolution map intertwines `1 ⊗ₖ` the sort projection with the sort projection. -/
theorem fD_sector' (n : ℕ) (sort : Fin (n + 2) → σ) :
    ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.sortProjection sort) * F.fD n =
      F.fD n * F.sortProjection sort := by
  ext ⟨x, y⟩ z
  simp only [Matrix.mul_apply, kronecker_apply, sortProjection, diagonal_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : F.fD n (x, y) z = 0
  · simp [h]
  · have hs := F.fD_apply_ne_zero n h
    have e : (∀ i, (y i).1 = sort i) ↔ (∀ i, (z i).1 = sort i) := by
      constructor
      · intro hy i; rw [← hs.2 i, hy]
      · intro hz i; rw [hs.2 i, hz]
    simp only [e]
    split_ifs <;> simp

/-- The adjoint of the slot exchange of `π` is the slot exchange of `π⁻¹`. -/
theorem fusedExchange_adjoint (n : ℕ) (π : Perm (Fin (n + 2))) : (F.fρ n π)ᴴ = F.fρ n π⁻¹ :=
  physicalExchangeRepresentation_conjTranspose F.fR F.fR_square F.fR_braid F.fR_adjoint π

/-- Each slot exchange of the fused frame is unitary. -/
theorem fusedExchange_unitary (n : ℕ) (π : Perm (Fin (n + 2))) : F.fρ n π * (F.fρ n π)ᴴ = 1 := by
  rw [fusedExchange_adjoint, ← map_mul, mul_inv_cancel, map_one]

/-- The fused frame product commutes with the exchanges: `m (ρ ⊗ ρ) = ρ m`. -/
theorem fusedMul_exchange (n : ℕ) (π : Perm (Fin (n + 2))) :
    F.fusedMul (n + 2) * (F.fρ n π ⊗ₖ F.fρ n π) = F.fρ n π * F.fusedMul (n + 2) := by
  have h := congrArg conjTranspose (F.fD_exchange n π⁻¹)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, fusedExchange_adjoint,
    inv_inv] at h
  rw [fusedMul_eq_fD]
  exact h

/-- The tensor product of two vectors. -/
def vecTensor {V W : Type} (u : V → ℂ) (v : W → ℂ) : V × W → ℂ := fun p => u p.1 * v p.2

/-- A Kronecker product applied to a tensor of vectors is the tensor of the images. -/
theorem kronecker_mulVec_vecTensor {V W : Type} [Fintype V] [Fintype W] (A : Matrix V V ℂ)
    (B : Matrix W W ℂ) (u : V → ℂ) (v : W → ℂ) :
    (A ⊗ₖ B) *ᵥ vecTensor u v = vecTensor (A *ᵥ u) (B *ᵥ v) := by
  funext p
  simp only [mulVec, dotProduct, vecTensor, kroneckerMap_apply, Fintype.sum_prod_type, sum_mul,
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-- Summing the fused frame product over the left input gives the indicator of `z = y`. -/
theorem fusedMul_sum_left (N : ℕ) (z y : Fin N → F.Pt) :
    ∑ x, F.fusedMul N z (x, y) = if z = y then 1 else 0 :=
  F.fused.frame_unit_mul (fun _ : Fin N => ()) z y

/-- Summing the fused frame product over the right input gives the indicator of `z = x`. -/
theorem fusedMul_sum_right (N : ℕ) (z x : Fin N → F.Pt) :
    ∑ y, F.fusedMul N z (x, y) = if z = x then 1 else 0 :=
  F.fused.frame_mul_unit (fun _ : Fin N => ()) z x

/-- The all-ones vector is a left unit for the fused frame product. -/
theorem fusedMul_left_unit (N : ℕ) (v : (Fin N → F.Pt) → ℂ) :
    F.fusedMul N *ᵥ vecTensor (fun _ => 1) v = v := by
  funext z
  simp only [mulVec, dotProduct, vecTensor, one_mul, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← sum_mul, fusedMul_sum_left, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]

/-- The all-ones vector is a right unit for the fused frame product. -/
theorem fusedMul_right_unit (N : ℕ) (v : (Fin N → F.Pt) → ℂ) :
    F.fusedMul N *ᵥ vecTensor v (fun _ => 1) = v := by
  funext z
  simp only [mulVec, dotProduct, vecTensor, mul_one, Fintype.sum_prod_type]
  simp only [mul_comm _ (v _), ← mul_sum, fusedMul_sum_right, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

/-- **The exchanges fix the unit of the frame.** -/
theorem fusedExchange_unit (n : ℕ) (π : Perm (Fin (n + 2))) :
    F.fρ n π *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  set one : (Fin (n + 2) → F.Pt) → ℂ := fun _ => 1
  set a := F.fρ n π *ᵥ one
  set b := F.fρ n π⁻¹ *ᵥ one
  have hb : F.fρ n π *ᵥ b = one := by
    simp only [b, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  calc a = F.fusedMul (n + 2) *ᵥ vecTensor one a := (F.fusedMul_left_unit _ a).symm
    _ = F.fusedMul (n + 2) *ᵥ ((F.fρ n π ⊗ₖ F.fρ n π) *ᵥ vecTensor b one) := by
        rw [kronecker_mulVec_vecTensor, hb]
    _ = F.fρ n π *ᵥ (F.fusedMul (n + 2) *ᵥ vecTensor b one) := by
        rw [mulVec_mulVec, fusedMul_exchange, ← mulVec_mulVec]
    _ = one := by rw [fusedMul_right_unit, hb]

/-- The sort projections commute with the algebra of pair tests. -/
theorem eqAlg_sortProjection (m : ℕ) (x : F.eqAlg m) (w : Fin (m + 2) → σ) :
    (x : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) * F.sortProjection w =
      F.sortProjection w * x := by
  have le : F.eqAlg m ≤ Subalgebra.centralizer ℂ {F.sortProjection w} := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact (F.fTest_sortProjection m i j w).symm
  have mem := le x.property
  rw [Subalgebra.mem_centralizer_iff] at mem
  exact (mem _ rfl).symm

/-- Conjugating a product of tests by a coherent exchange relabels the tests. -/
theorem conj_val_prod_tests (m : ℕ) (π : Perm (Fin (m + 2))) {ι : Type} (s : Finset ι)
    (a b : ι → Fin (m + 2)) :
    letI := F.eqRing m
    conjugateByPermutation (F.fρ m) π
        ((∏ i ∈ s, F.eqE m (a i) (b i) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) =
      ((∏ i ∈ s, F.eqE m (π (a i)) (π (b i)) : F.eqAlg m) :
        Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) := by
  let _ := F.eqRing m
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    change conjugateByPermutation (F.fρ m) π 1 = 1
    rw [conjugateByPermutation, mul_one, ← map_mul, mul_inv_cancel, map_one]
  | insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp, coe_mul_eqAlg, coe_mul_eqAlg, conjugateByPermutation_mul, ih]
    congr 1
    exact physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix π _ _

section Complete

variable {n : ℕ}

/-- The two-block coordinates of the doubled cable. -/
abbrev dbl (n : ℕ) : (Fin (n + 2) → F.Pt) × (Fin (n + 2) → F.Pt) ≃ (Fin ((n + 2) + (n + 2)) → F.Pt) :=
  Fin.appendEquiv (n + 2) (n + 2)

/-- The range projection of the resolution map is the regular projection tensored with the
    identity. -/
theorem fD_range :
    let _ := F.eqRing ((n + 2) + n)
    F.fD n * (F.fD n)ᴴ =
      ((∏ i : Fin (n + 2), F.eqE ((n + 2) + n) (Fin.castAdd (n + 2) i) (Fin.natAdd (n + 2) i) :
        F.eqAlg ((n + 2) + n)) : Matrix (Fin (((n + 2) + n) + 2) → F.Pt)
          (Fin (((n + 2) + n) + 2) → F.Pt) ℂ).submatrix (F.dbl n) (F.dbl n) :=
  physicalCableCopy_range F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural

/-- `1 ⊗ₖ fρ n π` is the slot exchange of `π` acting on the last `n + 2` of `2n + 2` slots,
    reindexed. -/
theorem one_kronecker_exchange (π : Perm (Fin (n + 2))) :
    ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) =
      (F.fρ ((n + 2) + n) (Perm.viaEmbeddingHom (Fin.natAddEmb (n + 2)) π)).submatrix
        (F.dbl n) (F.dbl n) := by
  have cons : PreservesConsecutivePorts (Fin.natAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2))) := by
    intro i; simp; omega
  rw [physicalExchangeRepresentation_viaEmbedding _ _ _ _ cons, localizeMatrix_natAdd_submatrix_append]

/-- The regular projection tensored with the identity is a reindexed regular projection on the
    doubled slots. -/
theorem regular_kronecker_one :
    let _ := F.eqRing ((n + 2) + n)
    (F.fQ n ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      ((distinctOf (F.eqE ((n + 2) + n)) (fun a : Fin (n + 2) => Fin.castAdd (n + 2) a) :
        F.eqAlg ((n + 2) + n)) : Matrix (Fin (((n + 2) + n) + 2) → F.Pt)
          (Fin (((n + 2) + n) + 2) → F.Pt) ℂ).submatrix (F.dbl n) (F.dbl n) := by
  intro _
  have cons : PreservesConsecutivePorts (Fin.castAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2))) := by
    intro i; simp
  have h := F.val_prod_localize (m := n) (M := (n + 2) + n) (Fin.castAddEmb (n + 2)) cons
    (univ.filter fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2)
  have hQ : F.fQ n = (letI := F.eqRing n
      ((∏ p ∈ univ.filter (fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2),
        (1 - F.eqE n p.1 p.2) : F.eqAlg n) : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) := by
    have hfilt : (physicalDistinctTupleProjection (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint
        F.fR_fix F.fR_natural : F.eqAlg n) = (letI := F.eqRing n
          ∏ p ∈ univ.filter (fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2),
            (1 - F.eqE n p.1 p.2)) := by
      unfold physicalDistinctTupleProjection distinctTupleProjection
      ext p
      simp
    exact congrArg Subtype.val hfilt
  rw [← localizeMatrix_castAdd_submatrix_append, hQ, ← h]
  rfl

/-- The identity tensored with the regular projection is a reindexed regular projection on the
    doubled slots. -/
theorem one_kronecker_regular :
    let _ := F.eqRing ((n + 2) + n)
    ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fQ n) =
      ((distinctOf (F.eqE ((n + 2) + n)) (fun a : Fin (n + 2) => Fin.natAdd (n + 2) a) :
        F.eqAlg ((n + 2) + n)) : Matrix (Fin (((n + 2) + n) + 2) → F.Pt)
          (Fin (((n + 2) + n) + 2) → F.Pt) ℂ).submatrix (F.dbl n) (F.dbl n) := by
  intro _
  have cons : PreservesConsecutivePorts (Fin.natAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2))) := by
    intro i; simp; omega
  have h := F.val_prod_localize (m := n) (M := (n + 2) + n) (Fin.natAddEmb (n + 2)) cons
    (univ.filter fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2)
  have hQ : F.fQ n = (letI := F.eqRing n
      ((∏ p ∈ univ.filter (fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2),
        (1 - F.eqE n p.1 p.2) : F.eqAlg n) : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) := by
    have hfilt : (physicalDistinctTupleProjection (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint
        F.fR_fix F.fR_natural : F.eqAlg n) = (letI := F.eqRing n
          ∏ p ∈ univ.filter (fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2),
            (1 - F.eqE n p.1 p.2)) := by
      unfold physicalDistinctTupleProjection distinctTupleProjection
      ext p
      simp
    exact congrArg Subtype.val hfilt
  rw [← localizeMatrix_natAdd_submatrix_append, hQ, ← h]
  rfl

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The tensor square of a sort projection is the reindexed sort projection of the doubled sort
    word. -/
theorem sort_kronecker_sort (sort : Fin (n + 2) → σ) :
    F.sortProjection sort ⊗ₖ F.sortProjection sort =
      (F.sortProjection (Fin.append sort sort : Fin ((n + 2) + (n + 2)) → σ)).submatrix
        (F.dbl n) (F.dbl n) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [kronecker_apply, sortProjection, diagonal_apply, submatrix_apply, dbl,
    Fin.appendEquiv_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have e : (∀ i, (Fin.append x y i).1 = Fin.append sort sort i) ↔
      (∀ i, (x i).1 = sort i) ∧ ∀ i, (y i).1 = sort i := by
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := h (Fin.castAdd _ i); rwa [Fin.append_left, Fin.append_left] at this
      · have := h (Fin.natAdd _ i); rwa [Fin.append_right, Fin.append_right] at this
    · rintro ⟨hx, hy⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.append_left]; exact hx j
      · rw [Fin.append_right, Fin.append_right]; exact hy j
  have inj : (Fin.append x y = Fin.append x' y') ↔ (x = x' ∧ y = y') := by
    constructor
    · intro h
      have := (Fin.appendEquiv (n + 2) (n + 2)).injective (a₁ := (x, y)) (a₂ := (x', y')) h
      exact Prod.mk.inj this
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [e]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp only [hx, hy, ite_true, ite_false, and_true, and_false, mul_zero, zero_mul, ite_mul, one_mul] <;> split_ifs <;> simp_all

/-- Reindexing commutes with finite sums of matrices. -/
theorem submatrix_sum_equiv {α β : Type} {ι : Type} (t : Finset ι) (e : α ≃ β)
    (M : ι → Matrix β β ℂ) :
    (∑ i ∈ t, M i).submatrix e e = ∑ i ∈ t, (M i).submatrix e e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; rfl

/-- **The resolution before compression is the product of the pair tests** (Lemma 13.27: in the code
coordinates `π_g(δ_u ⊗ δ_v) = [v = u ∘ g]δ_u`, and the product over all slots is the single projection for the
specified permutation): conjugated by the coherent exchange of `π` on the second frame, `D Dᴴ` is the product over
the slots `i` of the pair tests between slot `π i` of the first frame and slot `i` of the second, on the doubled
cable. -/
theorem fused_resolution_tests (π : Perm (Fin (n + 2))) :
    ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π⁻¹) * (F.fD n * (F.fD n)ᴴ) *
        ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) =
      (letI := F.eqRing ((n + 2) + n)
      ((∏ i, F.eqE ((n + 2) + n) (Fin.castAdd (n + 2) (π i)) (Fin.natAdd (n + 2) i) : F.eqAlg ((n + 2) + n)) :
        Matrix (Fin (((n + 2) + n) + 2) → F.Pt) (Fin (((n + 2) + n) + 2) → F.Pt) ℂ).submatrix
          (F.dbl n) (F.dbl n)) := by
  let _ := F.eqRing ((n + 2) + n)
  classical
  set D := F.fD n with hD
  set ca : Fin (n + 2) → Fin (((n + 2) + n) + 2) := fun a => Fin.castAdd (n + 2) a
  set na : Fin (n + 2) → Fin (((n + 2) + n) + 2) := fun a => Fin.natAdd (n + 2) a
  rw [F.one_kronecker_exchange, F.one_kronecker_exchange, F.fD_range,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  have conj := F.conj_val_prod_tests ((n + 2) + n)
    (Perm.viaEmbeddingHom (Fin.natAddEmb (n + 2)) π⁻¹) univ ca na
  rw [conjugateByPermutation, ← map_inv, inv_inv] at conj
  rw [conj]
  congr 1
  have fix : ∀ i, (Perm.viaEmbeddingHom (Fin.natAddEmb (n + 2)) π⁻¹) (ca i) = ca i := by
    intro i
    rw [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp [ca] at this
    omega
  have mv : ∀ i, (Perm.viaEmbeddingHom (Fin.natAddEmb (n + 2)) π⁻¹) (na i) = na (π⁻¹ i) := by
    intro i
    rw [Perm.viaEmbeddingHom_apply]
    exact Perm.viaEmbedding_apply _ (Fin.natAddEmb (n + 2)) i
  simp only [fix, mv]
  exact (Fintype.prod_equiv π _ _ (fun i => by simp [na, ca])).symm

/-- **`∑_g π_g^* π_g = I` before compression** (Lemma 13.27): on the regular sector of the fused
frame, `∑_g (1 ⊗ ρ_g)^* D E D^* (1 ⊗ ρ_g) (E ⊗ E) = E ⊗ E` with `E = Λ Q`. -/
theorem fused_resolution_complete (full : Fintype.card F.Pt = n + 2) (sort : Fin (n + 2) → σ) :
    ∑ g : SlotPerm (slotCount sort),
        ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n (slotPerm sort g))ᴴ *
          (F.fD n * (F.sortProjection sort * F.fQ n) * (F.fD n)ᴴ) *
          ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n (slotPerm sort g)) *
          ((F.sortProjection sort * F.fQ n) ⊗ₖ (F.sortProjection sort * F.fQ n)) =
      (F.sortProjection sort * F.fQ n) ⊗ₖ (F.sortProjection sort * F.fQ n) := by
  let _ := F.eqRing ((n + 2) + n)
  classical
  set Λ := F.sortProjection sort with hΛ
  set Q := F.fQ n with hQ
  set D := F.fD n with hD
  set E := Λ * Q with hE
  have hΛQ : Q * Λ = Λ * Q := F.fusedRegular_sortProjection n sort
  have Qadj : Qᴴ = Q := F.fused.regularProjection_adjoint () n
  have Qidem : Q * Q = Q := F.fused.regularProjection_idem () n
  have Λadj : Λᴴ = Λ := F.sortProjection_adjoint sort
  have Λidem : Λ * Λ = Λ := F.sortProjection_idem sort
  have Eadj : Eᴴ = E := by rw [hE, conjTranspose_mul, Qadj, Λadj, hΛQ]
  have Eidem : E * E = E := by
    rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hΛQ, Matrix.mul_assoc, Qidem,
      ← Matrix.mul_assoc, Λidem]
  have hDE : D * E * Dᴴ = (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * (D * Dᴴ) := by
    have : D * E = (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * D := by
      rw [hE, ← Matrix.mul_assoc, ← F.fD_sector n sort, Matrix.mul_assoc, ← F.fD_regular n,
        ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    rw [this, Matrix.mul_assoc]
  have hDE' : D * E * Dᴴ = (D * Dᴴ) * (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) := by
    calc D * E * Dᴴ = (D * E * Dᴴ)ᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Eadj,
            Matrix.mul_assoc]
      _ = ((E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * (D * Dᴴ))ᴴ := by rw [hDE]
      _ = _ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
            conjTranspose_kronecker, Eadj, conjTranspose_one]
  have term : ∀ π : Perm (Fin (n + 2)),
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π)ᴴ * (D * E * Dᴴ) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) * (E ⊗ₖ E) =
        ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π⁻¹) * (D * Dᴴ) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) * (E ⊗ₖ E) := by
    intro π
    have c : (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) = ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) * (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one]
    have ee : (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * (E ⊗ₖ E) = E ⊗ₖ E := by
      rw [← mul_kronecker_mul, Eidem, Matrix.one_mul]
    have xbc : (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * (((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) * (E ⊗ₖ E)) = ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) * (E ⊗ₖ E) := by
      rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, ee]
    rw [hDE', conjTranspose_kronecker, conjTranspose_one, fusedExchange_adjoint]
    simp only [Matrix.mul_assoc]
    rw [xbc]
  simp only [term]
  -- move to the doubled cable
  set ca : Fin (n + 2) → Fin (((n + 2) + n) + 2) := fun a => Fin.castAdd (n + 2) a
  set na : Fin (n + 2) → Fin (((n + 2) + n) + 2) := fun a => Fin.natAdd (n + 2) a
  set Λ2 := F.sortProjection (Fin.append sort sort : Fin ((n + 2) + (n + 2)) → σ)
  set P1 := distinctOf (F.eqE ((n + 2) + n)) ca
  set P2 := distinctOf (F.eqE ((n + 2) + n)) na
  have hEE : E ⊗ₖ E = ((((P1 * P2 : F.eqAlg ((n + 2) + n)) : Matrix (Fin (((n + 2) + n) + 2) → F.Pt)
      (Fin (((n + 2) + n) + 2) → F.Pt) ℂ) * Λ2)).submatrix (F.dbl n) (F.dbl n) := by
    have h1 : E ⊗ₖ E = (Λ ⊗ₖ Λ) * ((Q ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ Q)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul]
    rw [h1, F.sort_kronecker_sort sort, F.regular_kronecker_one, F.one_kronecker_regular,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, coe_mul_eqAlg,
      ← Matrix.mul_assoc, ← F.eqAlg_sortProjection, Matrix.mul_assoc, ← F.eqAlg_sortProjection,
      ← Matrix.mul_assoc]
  have hX : ∀ π : Perm (Fin (n + 2)),
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π⁻¹) * (D * Dᴴ) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fρ n π) =
        ((∏ i, F.eqE ((n + 2) + n) (ca (π i)) (na i) : F.eqAlg ((n + 2) + n)) :
          Matrix (Fin (((n + 2) + n) + 2) → F.Pt) (Fin (((n + 2) + n) + 2) → F.Pt) ℂ).submatrix
            (F.dbl n) (F.dbl n) := fun π => F.fused_resolution_tests π
  simp only [hX, hEE, Matrix.submatrix_mul_equiv]
  rw [← submatrix_sum_equiv]
  congr 1
  simp only [← Matrix.mul_assoc, ← coe_mul_eqAlg]
  have hc : ∀ g : SlotPerm (slotCount sort),
      ((∏ i, F.eqE ((n + 2) + n) (ca (slotPerm sort g i)) (na i)) * (P1 * P2) : F.eqAlg ((n + 2) + n)) =
        P1 * P2 * ∏ i, F.eqE ((n + 2) + n) (ca (slotPerm sort g i)) (na i) := fun g => mul_comm _ _
  simp only [hc]
  exact F.doubled_complete full sort

end Complete

end CodeFamily

end SymPlGH.Evaluation.Frames
