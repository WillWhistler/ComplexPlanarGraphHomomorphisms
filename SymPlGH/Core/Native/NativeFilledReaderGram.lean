module

public import SymPlGH.Core.Native.NativeFilledReaderAnchors

/-!
# Normalize the filled reader on its original host

The nonzero state determines the mass of the original placed
Gram. Its normalized version has both identity and uniform
anchors, including after reflection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix

variable {I Y : Type} [Fintype I] [Fintype Y]

/-- The filled Kraus coefficients in the adjacent Choi order. -/
def filledReaderFactor (pass : Matrix (Y × I) (I × Y) ℂ) (state : Y → ℂ) :
    Matrix (I × I) Y ℂ :=
  fun p u => filledReaderKraus pass state u p.2 p.1

omit [Fintype I] in
private theorem filledReaderFactor_smul (pass : Matrix (Y × I) (I × Y) ℂ)
    (c : ℂ) (ψ : Y → ℂ) :
    filledReaderFactor pass (c • ψ) = c • filledReaderFactor pass ψ := by
  ext ⟨x,z⟩ u
  change (passageBlock pass z x *ᵥ (c • ψ)) u = c * (passageBlock pass z x *ᵥ ψ) u
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

omit [Fintype I] in
private theorem stateMass_read (ψ : Y → ℂ) :
    star ψ ⬝ᵥ ψ = (∑ u, Complex.normSq (ψ u) : ℝ) := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self.symm

omit [Fintype I] in
private theorem exists_stateNormalization (ψ : Y → ℂ) (live : ψ ≠ 0) :
    ∃ c : ℂ, star c * c = (star ψ ⬝ᵥ ψ)⁻¹ ∧ star (c • ψ) ⬝ᵥ (c • ψ) = 1 := by
  let mass := ∑ u : Y, Complex.normSq (ψ u)
  have liveMass : 0 < mass := by
    apply Finset.sum_pos'
    · intro u _
      exact Complex.normSq_nonneg _
    · obtain ⟨u,h⟩ : ∃ u, ψ u ≠ 0 := by
        by_contra! none
        exact live (funext none)
      exact ⟨u,Finset.mem_univ u,Complex.normSq_pos.mpr h⟩
  let s : ℂ := Real.sqrt mass
  let c := s⁻¹
  have coeff : star c * c = (star ψ ⬝ᵥ ψ)⁻¹ := by
    change star (s⁻¹) * s⁻¹ = _
    rw [star_inv₀, show star s = s from Complex.conj_ofReal _,← _root_.mul_inv_rev,stateMass_read,
      ← Complex.ofReal_mul,Real.mul_self_sqrt liveMass.le]
  refine ⟨c,coeff,?_⟩
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_smul,smul_eq_mul,coeff]
  apply inv_mul_cancel₀
  rw [stateMass_read]
  exact Complex.ofReal_ne_zero.mpr liveMass.ne'

variable [DecidableEq I] [DecidableEq Y]
variable {pass : Matrix (Y × I) (I × Y) ℂ}

/-- Each of the two normalized channels fixes the identity and
the Gram of the uniform vector. -/
theorem filledReaderGram_anchors (blocks : CheckerboardBlockProjections pass)
    (ψ : Y → ℂ) (norm : star ψ ⬝ᵥ ψ = 1) :
    let T := normalizedGramChannel (filledReaderFactor pass ψ) 1
    T *ᵥ entries (1 : Matrix I I ℂ) = entries 1 ∧
    Tᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 ∧
    T *ᵥ (fun _ => 1) = (fun _ => 1) ∧
    Tᴴ *ᵥ (fun _ => 1) = (fun _ => 1) := by
  intro T
  let F := filledReaderFactor pass ψ
  let η : I → ℂ := 1
  have unitGram : entries (Matrix.vecMulVec η (star η)) = (fun _ => 1) := by
    funext ⟨x,y⟩
    simp [Matrix.vecMulVec,entries,η]
  have norm' : (∑ u : Y, ψ u * star (ψ u)) = (1 : ℕ) := by
    simpa only [Nat.cast_one, dotProduct, Pi.star_apply,mul_comm] using norm
  have cov := filledReaderKraus_covariance blocks ψ
  rw [norm] at cov
  have kraus (u : Y) : adjacentKraus F u = filledReaderKraus pass ψ u := rfl
  refine ⟨normalizedGramChannel_identity F Nat.zero_lt_one (by simpa only [Nat.cast_one,kraus] using cov.2),
    normalizedGramChannel_adjoint_identity F Nat.zero_lt_one
      (by simpa only [Nat.cast_one,kraus] using cov.1),?_,?_⟩
  · have read := normalizedGramChannel_eigenline F Nat.zero_lt_one η ψ
      (fun u => (filledReaderKraus_uniform blocks ψ u).1) norm'
    rwa [unitGram] at read
  · change (normalizedGramChannel F 1)ᴴ *ᵥ _ = _
    rw [normalizedGramChannel_adjoint]
    have read := normalizedGramChannel_eigenline (adjointAdjacentFactor F) Nat.zero_lt_one
      η (star ψ)
      (fun u => (filledReaderKraus_uniform blocks ψ u).2)
      (by simpa only [Nat.cast_one,dotProduct,Pi.star_apply,star_star] using norm)
    rwa [unitGram] at read

omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
/-- Dividing the original Gram by the squared norm is precisely
the unit-mass channel of a normalized copy of the same state. -/
theorem exists_filledReaderGramNormalization (ψ : Y → ℂ) (live : ψ ≠ 0) :
    let F := filledReaderFactor pass ψ
    ∃ c : ℂ, star (c • ψ) ⬝ᵥ (c • ψ) = 1 ∧
      (star ψ ⬝ᵥ ψ)⁻¹ • adjacentChoiOperator (F * Fᴴ) =
        normalizedGramChannel (filledReaderFactor pass (c • ψ)) 1 := by
  intro F
  obtain ⟨c,mass,norm⟩ := exists_stateNormalization ψ live
  refine ⟨c,norm,?_⟩
  unfold normalizedGramChannel
  rw [filledReaderFactor_smul,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_comm c, mass,Nat.cast_one,inv_one,one_smul]
  rfl

end SymPlGH.CopyPartition
