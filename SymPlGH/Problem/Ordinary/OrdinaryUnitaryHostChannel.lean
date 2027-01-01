module

public import SymPlGH.Core.KrausIdentityExpectation

/-!
# The normalized channel of a unitary left host

The ancillary matrix entries are the Kraus operators. Full
unitarity supplies the identity anchors and a transparent
ancillary vector puts the identity in their span.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix Classical

variable {C Z : Type} [Fintype C] [Fintype Z] [DecidableEq C]

/-- The block of a unitary on the host and an ancillary word. -/
def unitaryHostKraus (T : Matrix (C × Z) (C × Z) ℂ) : Matrix (C × C) (Z × Z) ℂ :=
  Matrix.of fun p z => T (p.2,z.1) (p.1,z.2)

/-- The host channel formed by closing the ancillary input and
output against the conjugate unitary, with normalized trace. -/
def unitaryHostChannel (T : Matrix (C × Z) (C × Z) ℂ) : Matrix (C × C) (C × C) ℂ :=
  normalizedGramChannel (unitaryHostKraus T) (Fintype.card Z)

omit [Fintype C] [Fintype Z] [DecidableEq C] in
/-- The Kraus operators of the unitary host channel are blocks of the unitary. -/
theorem unitaryHostKraus_adjacent (T : Matrix (C × Z) (C × Z) ℂ) (a b : Z) (i j : C) :
    adjacentKraus (unitaryHostKraus T) (a,b) i j = T (i,a) (j,b) := rfl

omit [Fintype C] [DecidableEq C] in
/-- The adjoint channel uses the ancillary legs of the adjoint
unitary, with their roles exchanged in the finite sum. -/
theorem unitaryHostChannel_adjoint (T : Matrix (C × Z) (C × Z) ℂ) :
    (unitaryHostChannel T)ᴴ = unitaryHostChannel Tᴴ := by
  unfold unitaryHostChannel
  rw [normalizedGramChannel_adjoint]
  ext ⟨i,i'⟩ ⟨j,j'⟩
  change ((Fintype.card Z : ℂ)⁻¹ * ∑ z : Z × Z,
    star (T (j,z.1) (i,z.2)) * star (star (T (j',z.1) (i',z.2)))) =
    (Fintype.card Z : ℂ)⁻¹ * ∑ z : Z × Z, star (T (j,z.2) (i,z.1)) * star (star (T (j',z.2) (i',z.1)))
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv (Equiv.prodComm Z Z) _ _ (fun _ => rfl)

section UnitaryAnchors

variable [DecidableEq Z]

private theorem unitaryHostKraus_covariance (T : Matrix (C × Z) (C × Z) ℂ)
    (h : T * Tᴴ = 1) :
    (∑ z : Z × Z, adjacentKraus (unitaryHostKraus T) z *
      (adjacentKraus (unitaryHostKraus T) z)ᴴ) = (Fintype.card Z : ℂ) • (1 : Matrix C C ℂ) := by
  ext i j
  have row (a : Z) : (∑ b : Z, (adjacentKraus (unitaryHostKraus T) (a,b) *
      (adjacentKraus (unitaryHostKraus T) (a,b))ᴴ) i j) = (1 : Matrix C C ℂ) i j := by
    calc
      _ = (T * Tᴴ) (i,a) (j,a) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryHostKraus_adjacent,
          Fintype.sum_prod_type]
        exact Finset.sum_comm
      _ = _ := by
        rw [h]
        simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, row, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]

variable [Nonempty Z]

/-- The host channel and its adjoint fix the identity. -/
theorem unitaryHostChannel_identities (T : Matrix (C × Z) (C × Z) ℂ)
    (source : Tᴴ * T = 1) (target : T * Tᴴ = 1) :
    unitaryHostChannel T *ᵥ entries (1 : Matrix C C ℂ) = entries 1 ∧
      (unitaryHostChannel T)ᴴ *ᵥ entries (1 : Matrix C C ℂ) = entries 1 := by
  refine ⟨normalizedGramChannel_identity _ Fintype.card_pos (unitaryHostKraus_covariance T target), ?_⟩
  rw [unitaryHostChannel_adjoint]
  apply normalizedGramChannel_identity _ Fintype.card_pos
  apply unitaryHostKraus_covariance
  rw [Matrix.conjTranspose_conjTranspose, source]

end UnitaryAnchors

variable [Nonempty Z]

omit [DecidableEq C] in
/-- If the first site's uniform line is transparent through the
ancilla, the exact host channel fixes its rank-one matrix. -/
theorem unitaryHostChannel_uniform (T : Matrix (C × Z) (C × Z) ℂ)
    (transparent : ∀ w : Z → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2) :
    unitaryHostChannel T *ᵥ (fun _ => 1) = fun _ => 1 := by
  classical
  let eta : C → ℂ := fun _ => 1
  let values (z : Z × Z) : ℂ := if z.1 = z.2 then 1 else 0
  have line (z : Z × Z) : adjacentKraus (unitaryHostKraus T) z *ᵥ eta = values z • eta := by
    rcases z with ⟨a,b⟩
    funext i
    have h := congrFun (transparent (Pi.single b 1)) (i,a)
    have entry : (∑ j : C, ∑ v : Z, T (i,a) (j,v) * (Pi.single b 1 : Z → ℂ) v) =
        (Pi.single b 1 : Z → ℂ) a := by
      rwa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
    simpa [Matrix.mulVec, dotProduct, unitaryHostKraus_adjacent, eta, values, Pi.single_apply, mul_ite]
      using entry
  have norm : (∑ z : Z × Z, values z * star (values z)) = (Fintype.card Z : ℂ) := by
    rw [Fintype.sum_prod_type]
    have row (a : Z) : ∑ b : Z, values (a,b) * star (values (a,b)) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp [values]
      · intro b _ different
        simp [values, Ne.symm different]
      · simp
    calc
      _ = ∑ _ : Z, (1 : ℂ) := Finset.sum_congr rfl (fun a _ => row a)
      _ = _ := by simp
  have entry : entries (Matrix.vecMulVec eta (star eta)) = fun _ => 1 := by
    funext p
    change (1 : ℂ) * star 1 = 1
    rw [star_one, mul_one]
  simpa only [unitaryHostChannel, entry] using
    normalizedGramChannel_eigenline _ Fintype.card_pos eta values line norm

omit [Nonempty Z] in
/-- A nonzero transparent ancillary state supplies a scalar
combination of the same Kraus coefficients equal to the identity. -/
theorem unitaryHostChannel_identity_mem_krausSpan (T : Matrix (C × Z) (C × Z) ℂ)
    (xi : Z → ℂ) (live : xi ≠ 0)
    (transparent : ∀ v : C → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2) :
    (1 : Matrix C C ℂ) ∈ Submodule.span ℂ (Set.range (adjacentKraus (unitaryHostKraus T))) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, xi a ≠ 0 := by
    by_contra! zero
    exact live (funext zero)
  let W := Submodule.span ℂ (Set.range (adjacentKraus (unitaryHostKraus T)))
  have read : (∑ b : Z, xi b • adjacentKraus (unitaryHostKraus T) (a,b)) =
      xi a • (1 : Matrix C C ℂ) := by
    ext i j
    have h := congrFun (transparent (Pi.single j 1)) (i,a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply,
      ite_mul, one_mul, zero_mul] at h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unitaryHostKraus_adjacent, Matrix.one_apply]
    by_cases same : i = j
    · subst j
      simpa [eq_comm, mul_comm] using h
    · simpa [same, eq_comm, mul_comm] using h
  have span : (∑ b : Z, xi b • adjacentKraus (unitaryHostKraus T) (a,b)) ∈ W :=
    W.sum_mem (fun b _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self (a,b))))
  rw [read] at span
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using W.smul_mem (xi a)⁻¹ span

end SymPlGH
