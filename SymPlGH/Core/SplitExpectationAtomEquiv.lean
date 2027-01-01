module

public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The atoms of a multiplicity-one code depend only on the expectation

Two complete families of nonzero orthogonal idempotents, each in the linear span of the other, agree up to
a bijection of their labels (`exists_equiv_of_mutualSpan`). The atoms of a split model commute with the
fixed algebra of the expectation, and in multiplicity one every matrix commuting with that algebra is a
combination of the atoms. Hence two multiplicity-one split models of the same expectation have the same
atoms (`SplitExpectationModel.exists_codeAtom_equiv`) and the same commutant channel
(`SplitExpectationModel.commutantChannel_eq_of_one`).
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

section Families

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq I] [Fintype ι] in
/-- A nonzero member of a family of orthogonal idempotents is not equal to any other member. -/
theorem eq_of_orthogonal_eq (P : ι → Matrix I I ℂ) (hP : ∀ a b, P a * P b = if a = b then P a else 0)
    (nP : ∀ a, P a ≠ 0) {a b : ι} (h : P a = P b) : a = b := by
  by_contra ne
  have e := hP a b
  rw [ite_eq_right ne, ← h, hP a a, ite_eq_left rfl] at e
  exact nP a e

end Families

namespace SplitExpectationModel

variable {T : Matrix (I × I) (I × I) ℂ}

/-- Every code atom is nonzero. -/
theorem codeAtom_ne_zero (D : SplitExpectationModel I T) (a : Fin D.blockCount) : D.codeAtom a ≠ 0 := by
  intro h
  have t := D.codeAtom_trace a
  rw [h, Matrix.trace_zero] at t
  exact (Nat.cast_ne_zero.mpr (Nat.mul_pos (D.size_pos a) (D.multiplicity_pos a)).ne') t.symm

/-- A combination of the atoms commutes with the fixed algebra of the expectation. -/
theorem commutes_of_coefficients (D : SplitExpectationModel I T) (c : Fin D.blockCount → ℂ)
    (Y : Matrix I I ℂ) (fixed : T *ᵥ entries Y = entries Y) : Commute Y (∑ a, c a • D.codeAtom a) :=
  Commute.sum_right _ _ _ fun a _ => (D.codeAtom_commutes_of_expectationFixed Y fixed a).smul_right (c a)

/-- In multiplicity one the commutant channel fixes exactly the matrices commuting with the fixed algebra
of the expectation. -/
theorem commutantChannel_fixed_iff_commutes (D : SplitExpectationModel I T) (one : ∀ a, D.multiplicity a = 1)
    (X : Matrix I I ℂ) : D.commutantChannel *ᵥ entries X = entries X ↔
      ∀ Y : Matrix I I ℂ, T *ᵥ entries Y = entries Y → Commute Y X := by
  constructor
  · intro fixed Y hY
    obtain ⟨c, rfl⟩ := D.coefficients_of_code_fixed one X fixed
    exact D.commutes_of_coefficients c Y hY
  · exact D.commutantChannel_fixes_of_commutes X

end SplitExpectationModel

end SymPlGH

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

section AtomsOfTheExpectation

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **A minimal idempotent of the span is an atom**: in a complete family `P` of orthogonal idempotents, a
nonzero member `Q k` of an orthogonal family whose members span the `P`s, itself in the span of the `P`s,
equals one of the `P`s. -/
theorem exists_eq_of_mutualSpan (P : ι → Matrix I I ℂ) (Q : κ → Matrix I I ℂ)
    (hP : ∀ a b, P a * P b = if a = b then P a else 0) (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0)
    (sP : ∑ a, P a = 1) (k : κ) (nQ : Q k ≠ 0) (QP : ∃ c : ι → ℂ, Q k = ∑ a, c a • P a)
    (PQ : ∀ a, ∃ e : κ → ℂ, P a = ∑ j, e j • Q j) : ∃ a, Q k = P a := by
  obtain ⟨c, hc⟩ := QP
  have right : ∀ b, Q k * P b = c b • P b := by
    intro b
    rw [hc, Finset.sum_mul]
    simp only [smul_mul_assoc, hP, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have left : ∀ b, ∃ e : ℂ, Q k * P b = e • Q k := by
    intro b
    obtain ⟨e, he⟩ := PQ b
    refine ⟨e k, ?_⟩
    rw [he, Finset.mul_sum]
    simp only [mul_smul_comm, hQ, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have live : ∃ b, Q k * P b ≠ 0 := by
    by_contra h
    push Not at h
    apply nQ
    calc Q k = Q k * ∑ a, P a := by rw [sP, Matrix.mul_one]
      _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun b _ => h b
  obtain ⟨b, hb⟩ := live
  obtain ⟨e, he⟩ := left b
  have eLive : e ≠ 0 := by
    rintro rfl
    rw [zero_smul] at he
    exact hb he
  have pLive : P b ≠ 0 := by
    rintro h0
    rw [h0, Matrix.mul_zero] at hb
    exact hb rfl
  have scaled : Q k = (e⁻¹ * c b) • P b := by
    rw [mul_smul, ← right b, he, smul_smul, inv_mul_cancel₀ eLive, one_smul]
  have idem : Q k * Q k = Q k := by rw [hQ k k, ite_eq_left rfl]
  rw [scaled, smul_mul_smul_comm, hP b b, ite_eq_left rfl] at idem
  have hl : (e⁻¹ * c b) * (e⁻¹ * c b) = e⁻¹ * c b := by
    have z : ((e⁻¹ * c b) * (e⁻¹ * c b) - e⁻¹ * c b) • P b = 0 := by rw [sub_smul, idem, sub_self]
    rcases smul_eq_zero.mp z with z | z
    · exact sub_eq_zero.mp z
    · exact absurd z pLive
  have l1 : e⁻¹ * c b = 1 := by
    have lLive : e⁻¹ * c b ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at scaled
      exact nQ scaled
    exact mul_left_cancel₀ lLive (by rw [hl, mul_one])
  exact ⟨b, by rw [scaled, l1, one_smul]⟩

/-- **Two complete families of nonzero orthogonal idempotents, each in the span of the other, agree**: up
to a bijection of their labels. -/
theorem exists_equiv_of_mutualSpan (P : ι → Matrix I I ℂ) (Q : κ → Matrix I I ℂ)
    (hP : ∀ a b, P a * P b = if a = b then P a else 0) (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0)
    (sP : ∑ a, P a = 1) (sQ : ∑ k, Q k = 1) (nP : ∀ a, P a ≠ 0) (nQ : ∀ k, Q k ≠ 0)
    (QP : ∀ k, ∃ c : ι → ℂ, Q k = ∑ a, c a • P a) (PQ : ∀ a, ∃ e : κ → ℂ, P a = ∑ j, e j • Q j) :
    ∃ σ : κ ≃ ι, ∀ k, Q k = P (σ k) := by
  choose f hf using fun k => exists_eq_of_mutualSpan P Q hP hQ sP k (nQ k) (QP k) PQ
  choose g hg using fun a => exists_eq_of_mutualSpan Q P hQ hP sQ a (nP a) (PQ a) QP
  refine ⟨⟨f, g, fun k => ?_, fun a => ?_⟩, hf⟩
  · exact eq_of_orthogonal_eq Q hQ nQ ((hg (f k)).symm.trans (hf k).symm)
  · exact eq_of_orthogonal_eq P hP nP ((hf (g a)).symm.trans (hg a).symm)


namespace SplitExpectationModel

variable {T : Matrix (I × I) (I × I) ℂ}

/-- In multiplicity one, a matrix commuting with the fixed algebra of the expectation is a combination of
the atoms. -/
theorem exists_coefficients_of_commutes (D : SplitExpectationModel I T) (one : ∀ a, D.multiplicity a = 1)
    (X : Matrix I I ℂ) (commutes : ∀ Y : Matrix I I ℂ, T *ᵥ entries Y = entries Y → Commute Y X) :
    ∃ c : Fin D.blockCount → ℂ, X = ∑ a, c a • D.codeAtom a :=
  D.coefficients_of_code_fixed one X (D.commutantChannel_fixes_of_commutes X commutes)

/-- **The atoms of a multiplicity-one code depend only on the expectation**: two multiplicity-one split
models of the same expectation have the same atoms, up to a bijection of their labels. -/
theorem exists_codeAtom_equiv (D D' : SplitExpectationModel I T) (one : ∀ a, D.multiplicity a = 1)
    (one' : ∀ a, D'.multiplicity a = 1) :
    ∃ σ : Fin D'.blockCount ≃ Fin D.blockCount, ∀ a, D'.codeAtom a = D.codeAtom (σ a) :=
  exists_equiv_of_mutualSpan D.codeAtom D'.codeAtom D.codeAtom_mul D'.codeAtom_mul D.codeAtom_sum
    D'.codeAtom_sum D.codeAtom_ne_zero D'.codeAtom_ne_zero
    (fun a => D.exists_coefficients_of_commutes one _ fun Y fixed =>
      D'.codeAtom_commutes_of_expectationFixed Y fixed a)
    (fun a => D'.exists_coefficients_of_commutes one' _ fun Y fixed =>
      D.codeAtom_commutes_of_expectationFixed Y fixed a)


end SplitExpectationModel

end AtomsOfTheExpectation

end SymPlGH
