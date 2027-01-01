module

public import SymPlGH.Core.ChannelPartialIsometry
public import SymPlGH.Core.Finite.FiniteAnchoredChannelReturns
public import SymPlGH.Core.CopyExchangeProjection
public import SymPlGH.Core.KrausColumnProjection
public import SymPlGH.Core.OnePortGramProjection

/-!
# Constant diagonals of a cofacial coefficient span

The Gram and its sandwich by the coordinate COPY projection have
finite power rays. The diagonal projection then preserves the span.
Matrices in that span with a common uniform eigenline have constant
diagonals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open SymPlGH Matrix
open scoped Matrix Classical ComplexOrder

variable {A Z : Type*} [Fintype A] [DecidableEq A] [Fintype Z]

/-- Vectorization in physical input-output order fixes the diagonal
coordinates and annihilates the off-diagonal coordinates. -/
theorem copyProjection_mulVec (x : A × A → ℂ) (p : A × A) :
    ((coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ) *ᵥ x) p =
      if p.1 = p.2 then x p else 0 := by
  rcases p with ⟨i,j⟩
  rw [← Matrix.mulVec_mulVec]
  by_cases h : i = j
  · subst j
    simp [coordinateCopy, Matrix.mulVec, dotProduct]
  · have off (k : A) : ¬ (i = k ∧ j = k) := fun eq => h (eq.1.trans eq.2.symm)
    simp [coordinateCopy, Matrix.mulVec, dotProduct, h, off]

private theorem copyProjection_idempotent :
    IsIdempotentElem (coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ) := by
  let D := coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ
  change D * D = D
  apply Matrix.mulVec_injective
  funext x p
  rw [← Matrix.mulVec_mulVec]
  change (D *ᵥ (D *ᵥ x)) p = (D *ᵥ x) p
  rw [copyProjection_mulVec]
  by_cases h : p.1 = p.2 <;> simp [copyProjection_mulVec, h, D]

/-- Finite type forces the cofacial coefficient span to be closed
under diagonal extraction. The identity vector and the common
uniform eigenline are tested in the original coordinate order. -/
theorem cofacialCoefficient_diagonal_constant [Nonempty A]
    (C : Matrix (A × A) Z ℂ)
    (identity : ∃ v, C *ᵥ v = fun p => if p.1 = p.2 then 1 else 0)
    (rows : ∀ k i j, (∑ a, C (a,i) k) = ∑ a, C (a,j) k)
    (finiteGram : (Set.range fun n : ℕ => projectiveRay ℂ ((C * Cᴴ) ^ (n + 1))).Finite)
    (finiteCopy : let G := C * Cᴴ
      let D := coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ
      (Set.range fun n : ℕ => projectiveRay ℂ ((G * D * G) ^ (n + 1))).Finite)
    (k : Z) (i j : A) :
    C (i,i) k = C (j,j) k := by
  let G := C * Cᴴ
  let δ := coordinateCopy (C := A)
  let D := δ * δᴴ
  let e : A × A → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have eLive : e ≠ 0 := by
    obtain ⟨a⟩ := ‹Nonempty A›
    intro zero
    have killed := congrFun zero (a,a)
    simp [e] at killed
  have gLive : G ≠ 0 := by
    intro zero
    have cZero := Matrix.self_mul_conjTranspose_eq_zero.mp zero
    obtain ⟨v, represent⟩ := identity
    rw [cZero, Matrix.zero_mulVec] at represent
    exact eLive represent.symm
  obtain ⟨μ, μPos, P, pHerm, pProj, _, read⟩ :=
    exists_projector_of_finite_psd_powerRays G (Matrix.posSemidef_self_mul_conjTranspose C) gLive finiteGram
  have μLive : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr μPos.ne'
  have span := fixed_of_factorGram_iff_mulVec C P pProj (μ : ℂ) μLive read
  have pFixed : P *ᵥ e = e := (span e).mpr (by
    obtain ⟨v, hv⟩ := identity
    exact ⟨v, hv.symm⟩)
  have dFixed : D *ᵥ e = e := by
    funext p
    rw [copyProjection_mulVec]
    by_cases same : p.1 = p.2 <;> simp [e, same]
  have dHerm : D.IsHermitian := by
    change (δ * δᴴ)ᴴ = δ * δᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have dProj : IsIdempotentElem D := copyProjection_idempotent
  have sandwich : G * D * G = ((μ : ℂ) * (μ : ℂ)) • (P * D * P) := by
    rw [read, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have finite : (Set.range fun n : ℕ => projectiveRay ℂ ((P * D * P) ^ (n + 1))).Finite := by
    apply finiteCopy.subset
    rintro _ ⟨n,rfl⟩
    use n
    change projectiveRay ℂ ((G * D * G) ^ (n + 1)) = projectiveRay ℂ ((P * D * P) ^ (n + 1))
    rw [sandwich, smul_pow, projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ (mul_ne_zero μLive μLive))]
  have psd : (P * D * P).PosSemidef := by
    have readP : P * D * P = (D * P)ᴴ * (D * P) := by
      simp only [Matrix.conjTranspose_mul, pHerm.eq, dHerm.eq]
      calc
        _ = P * (D * D) * P := by rw [dProj.eq]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [readP]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have fixed : (P * D * P) *ᵥ e = e := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pFixed, dFixed, pFixed]
  have commute := (commute_of_idempotentSandwich D P dHerm pHerm dProj pProj
    (psd_idempotent_of_finite_fixed_powerRays _ psd e eLive fixed finite)).eq
  let v := C.col k
  have vFixed : P *ᵥ v = v := (span v).mpr
    ⟨Pi.single k 1, by rw [Matrix.mulVec_single]; simp [v]⟩
  have dvFixed : P *ᵥ (D *ᵥ v) = D *ᵥ v := by
    rw [Matrix.mulVec_mulVec, ← commute, ← Matrix.mulVec_mulVec, vFixed]
  obtain ⟨w, representation⟩ := (span _).mp dvFixed
  have diag (a : A) : (∑ i, (D *ᵥ v) (i,a)) = v (a,a) := by
    simp only [D, δ, copyProjection_mulVec]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ off
      simp [off]
    · simp
  have equal : (∑ a, (C *ᵥ w) (a,i)) = ∑ a, (C *ᵥ w) (a,j) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a k => C (a,j) k * w k)]
    simp only [← Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * w k) (rows k i j)
  change v (i,i) = v (j,j)
  rw [← diag i, ← diag j, representation]
  exact equal

/-- A unitary residual with all diagonal entries one is the
identity in the original ordered product coordinates. -/
theorem eq_one_of_isometry_of_diagonal_one (U : Matrix A A ℂ)
    (iso : Uᴴ * U = 1) (diag : ∀ a, U a a = 1) : U = 1 := by
  let E := U - 1
  have norm : Eᴴ * E = 1 - U - Uᴴ + 1 := by
    simp only [E, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, iso, Matrix.one_mul, Matrix.mul_one]
    abel
  have zero : (Eᴴ * E).trace = 0 := by
    rw [norm, Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    simp [Matrix.diag_apply, diag]
  have psd := Matrix.posSemidef_conjTranspose_mul_self E
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp (psd.trace_eq_zero_iff.mp zero))

end SymPlGH.CopyPartition
