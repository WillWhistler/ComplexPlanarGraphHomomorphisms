module

public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# A unitary preserving the fixed algebra permutes the code atoms

A unitary carrying the full fixed algebra onto itself preserves
its commutant. In the multiplicity-one case this commutant is
spanned by the code atoms. An idempotent of one atom's rank has
exactly one occupied coordinate when their ranks agree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SplitExpectationModel

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I : Type} [Fintype I] [DecidableEq I]
  {T : Matrix (I×I) (I×I) ℂ} (D : SplitExpectationModel I T)

local notation "P" => D.codeAtom
local notation "d" => D.size
local notation "m" => D.multiplicity

private theorem atom_nonzero (a : Fin D.blockCount) : P a ≠ 0 := by
  intro zero
  have h := D.codeAtom_rank a
  rw [zero,Matrix.rank_zero] at h
  exact (Nat.mul_pos (D.size_pos a) (D.multiplicity_pos a)).ne' h.symm

/-- Distinct nonzero orthogonal atoms have distinct matrices. -/
theorem codeAtom_injective : Function.Injective P := by
  intro a b equal
  by_contra off
  have on := D.codeAtom_mul a a
  rw [ite_eq_left rfl,congrArg (P a * ·) equal,D.codeAtom_mul,ite_eq_right off] at on
  exact D.atom_nonzero a on.symm

private theorem sum_mul_atom (c : Fin D.blockCount → ℂ) (a : Fin D.blockCount) :
    (∑ b, c b • P b) * P a = c a • P a := by
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul,D.codeAtom_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ off
    simp [off]
  · simp

/-- A one-atom-sized idempotent in an equal-rank atomic code is
one of the actual atoms. -/
theorem exists_eq_codeAtom_of_idempotentTrace
    (rankValue : ℕ) (positive : 0 < rankValue)
    (uniform : ∀ a, (P a).trace = (rankValue : ℂ))
    (X : Matrix I I ℂ) (projector : IsIdempotentElem X) (trace : X.trace = (rankValue : ℂ))
    (c : Fin D.blockCount → ℂ) (read : X = ∑ b, c b • P b) : ∃ a, X = P a := by
  have retained (a : Fin D.blockCount) : X * P a = c a • P a := by
    rw [read,D.sum_mul_atom]
  have binary (a : Fin D.blockCount) : c a = 0 ∨ c a = 1 := by
    have proof := congrArg (· * P a) projector.eq
    rw [Matrix.mul_assoc,retained,Matrix.mul_smul,retained,smul_smul] at proof
    have zero : (c a * c a - c a) • P a = 0 := by rw [sub_smul,proof,sub_self]
    have algebra := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right (D.atom_nonzero a))
    have zeroProduct : c a * (c a - 1) = 0 := by rw [mul_sub,mul_one,algebra,sub_self]
    exact (mul_eq_zero.mp zeroProduct).imp id sub_eq_zero.mp
  let occupied := Finset.univ.filter fun a => c a = 1
  have sum : X = ∑ a ∈ occupied, P a := by
    rw [read,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    rcases binary a with z | o
    · simp [z]
    · simp [o]
  have scale : (occupied.card : ℂ) * (rankValue : ℂ) = (rankValue : ℂ) := by
    have total := (congrArg Matrix.trace sum).symm.trans trace
    simpa only [Matrix.trace_sum,uniform,Finset.sum_const,nsmul_eq_mul] using total
  have card : occupied.card = 1 := by
    have live : (rankValue : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
    have h := mul_right_cancel₀ live (scale.trans (one_mul (rankValue : ℂ)).symm)
    exact_mod_cast h
  obtain ⟨a,h⟩ := Finset.card_eq_one.mp card
  exact ⟨a,by simpa only [h,Finset.sum_singleton] using sum⟩

/-- A unitary normalizing the fixed algebra permutes the equal-rank
atoms of its multiplicity-one commutant. -/
theorem exists_atomPermutation_of_fixedPreimages
    (one : ∀ a, m a = 1) (width : ℕ) (positive : 0 < width)
    (uniform : ∀ a, d a = width)
    (V : Matrix I I ℂ) (vi : Vᴴ*V=1)
    (surjects : ∀ X : Matrix I I ℂ, T *ᵥ entries X = entries X →
      ∃ Y : Matrix I I ℂ, T *ᵥ entries Y = entries Y ∧ X = V*Y*Vᴴ) :
    ∃ σ : Equiv.Perm (Fin D.blockCount), ∀ a, V * P a * Vᴴ = P (σ a) := by
  have atAtom (a : Fin D.blockCount) : ∃ b, V * P a * Vᴴ = P b := by
    let X := V * P a * Vᴴ
    have fixed : D.commutantChannel *ᵥ entries X = entries X := by
      apply D.commutantChannel_fixes_of_commutes
      intro Y kept
      obtain ⟨Y₀,kept₀,read⟩ := surjects Y kept
      have slide := (D.codeAtom_commutes_of_expectationFixed Y₀ kept₀ a).eq
      change Y * X = X * Y
      rw [read]
      calc
        _ = V * (Y₀ * (Vᴴ*V) * P a) * Vᴴ := by simp only [X,Matrix.mul_assoc]
        _ = V * (P a * (Vᴴ*V) * Y₀) * Vᴴ := by rw [vi,Matrix.mul_one,Matrix.mul_one,slide]
        _ = _ := by simp only [X,Matrix.mul_assoc]
    obtain ⟨c,read⟩ := D.coefficients_of_code_fixed one X fixed
    have idem : IsIdempotentElem X := by
      change X * X = X
      calc
        _ = V * (P a * (Vᴴ*V) * P a) * Vᴴ := by simp only [X,Matrix.mul_assoc]
        _ = _ := by rw [vi,Matrix.mul_one,D.codeAtom_mul,ite_eq_left rfl]
    have atomTrace (a : Fin D.blockCount) : (P a).trace = (width : ℂ) := by
      rw [D.codeAtom_trace,one,uniform,mul_one]
    have trace : X.trace = (width : ℂ) := by
      change (V * P a * Vᴴ).trace = _
      rw [Matrix.trace_mul_comm _ Vᴴ,← Matrix.mul_assoc Vᴴ V,vi,Matrix.one_mul,atomTrace]
    exact D.exists_eq_codeAtom_of_idempotentTrace width positive atomTrace X idem trace c read
  choose σ read using atAtom
  have injective : Function.Injective σ := by
    intro a b same
    apply D.codeAtom_injective
    have h := congrArg (fun K : Matrix I I ℂ => Vᴴ*K*V)
      ((read a).trans (same ▸ (read b).symm))
    simpa only [unitary_inner_cancel V vi] using h
  exact ⟨Equiv.ofBijective σ ⟨injective,Finite.injective_iff_surjective.mp injective⟩,read⟩

end SymPlGH.SplitExpectationModel
