module

public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredUnitary
public import SymPlGH.Problem.Ordinary.OrdinaryUniformCodeModel
public import SymPlGH.Core.KrausChannelFixedPoints

/-!
# Actual anchored host coefficients preserve the common atom algebra

The common expectation fixes a subalgebra of every placed
anchored expectation. The Kraus coefficients of the latter
therefore lie in the commutant spanned by the same physical
atoms. This also applies to the transposed atom coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.PlacedUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {L : OrderedTensorLibrary C K} {embed : K →+* ℂ} (D : PlacedUniformCodeModel L embed)

local notation "Pair" => C × C
local notation "Atom" => Fin D.split.blockCount
local notation "E" => D.expectation

private theorem expectation_real : (E).map (starRingEnd ℂ) = E := by
  ext i j
  calc
    _ = Eᴴ j i := rfl
    _ = Eᵀ i j := congrArg (fun M : Matrix Pair Pair ℂ => M j i) D.member.2.1.eq
    _ = _ := congrFun (congrFun D.transpose i) j

/-- Transposing the entries of a common atom stays in the
same physical code algebra. -/
theorem codeAtom_transpose_fixed (a : Atom) :
    D.split.commutantChannel *ᵥ entries (D.split.codeAtom a)ᵀ = entries (D.split.codeAtom a)ᵀ := by
  apply D.split.commutantChannel_fixes_of_commutes
  intro Y fixed
  have conjugate : E *ᵥ entries (Y.map (starRingEnd ℂ)) = entries (Y.map (starRingEnd ℂ)) := by
    funext p
    have h := congrArg (starRingEnd ℂ) (congrFun fixed p)
    rw [RingHom.map_mulVec, D.expectation_real] at h
    exact h
  have original := D.split.codeAtom_commutes_of_expectationFixed _ conjugate a
  have conjugated := congrArg (fun X : Matrix C C ℂ => X.map (starRingEnd ℂ)) original.eq
  have twice : (Y.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Y := by
    ext i j
    exact star_star _
  have transposed : (D.split.codeAtom a).map (starRingEnd ℂ) = (D.split.codeAtom a)ᵀ := by
    ext i j
    exact congrArg (fun M : Matrix C C ℂ => M j i) (D.split.codeAtom_hermitian a).eq
  rw [Matrix.map_mul, Matrix.map_mul, twice, transposed] at conjugated
  exact conjugated

private theorem expectationKraus_eq_atom_sum
    {F : Matrix Pair Pair ℂ} (member : F ∈ PlacedAnchoredChannel.expectationFamily L embed)
    {Z : Type} [Fintype Z] (U : Matrix Pair Z ℂ) {mass : ℕ}
    (positive : 0 < mass) (factor : F = normalizedGramChannel U mass) (z : Z) :
    ∃ c : Atom → ℂ, adjacentKraus U z = ∑ a, c a • D.split.codeAtom a := by
  apply D.split.coefficients_of_code_fixed D.oneMultiplicity
  apply D.split.commutantChannel_fixes_of_commutes
  intro Y fixed
  have h : F *ᵥ entries Y = entries Y := by
    calc
      _ = F *ᵥ (E *ᵥ entries Y) := by rw [fixed]
      _ = _ := by rw [Matrix.mulVec_mulVec, (D.common F member).2, fixed]
  have forward := member.1.identity
  have backward := member.1.traceIdentity
  rw [factor] at h forward backward
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities U positive forward backward Y).mp h z).1

variable {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]

omit [Nonempty Z] [DecidableEq C] in
/-- A host action commutes with the full operator if it
commutes with every ancillary coefficient matrix. -/
theorem unitaryTensor_commutes_of_coefficients
    (T : Matrix (C × Z) (C × Z) ℂ) (X : Matrix C C ℂ)
    (commutes : ∀ z : Z × Z, Commute (adjacentKraus (unitaryHostKraus T) z) X) :
    Commute T (X ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have h := congrFun (congrFun (commutes (a,b)).eq i) j
  simp only [Matrix.mul_apply, unitaryHostKraus_adjacent] at h
  change (T * (X ⊗ₖ (1 : Matrix Z Z ℂ))) (i,a) (j,b) =
    ((X ⊗ₖ (1 : Matrix Z Z ℂ)) * T) (i,a) (j,b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    ite_mul, mul_ite, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact h

/-- Every coefficient of an anchored unitary commutes with the
common code algebra on its original first host site. -/
theorem commute_unitaryHost (T : Matrix (C × Z) (C × Z) ℂ)
    (member : unitaryHostChannel T ∈ PlacedAnchoredChannel.expectationFamily L embed)
    (X : Matrix C C ℂ) (fixed : D.split.commutantChannel *ᵥ entries X = entries X) :
    Commute T (X ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  apply unitaryTensor_commutes_of_coefficients
  intro z
  obtain ⟨c, read⟩ := D.expectationKraus_eq_atom_sum member (unitaryHostKraus T)
    Fintype.card_pos rfl z
  obtain ⟨f, hf⟩ := D.split.coefficients_of_code_fixed D.oneMultiplicity X fixed
  rw [read, hf]
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  intro b _
  change (c a • D.split.codeAtom a) * (f b • D.split.codeAtom b) =
    (f b • D.split.codeAtom b) * (c a • D.split.codeAtom a)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, D.split.codeAtom_mul]
  by_cases same : a = b
  · subst b
    simp [mul_comm]
  · simp [same, Ne.symm same]

end SymPlGH.PlacedUniformCodeModel

namespace SymPlGH.OrdinaryUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {tables : Set (Matrix C C K)} {embed : K →+* ℂ} (D : OrdinaryUniformCodeModel tables embed)

/-- The commutant channel fixes transposed code atoms. -/
theorem codeAtom_transpose_fixed (a : Fin D.split.blockCount) :
    D.split.commutantChannel *ᵥ entries (D.split.codeAtom a)ᵀ = entries (D.split.codeAtom a)ᵀ :=
  PlacedUniformCodeModel.codeAtom_transpose_fixed D a

variable {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- The operator commutes with the unitary host. -/
theorem commute_unitaryHost (T : Matrix (C × Z) (C × Z) ℂ)
    (member : unitaryHostChannel T ∈ OrdinaryAnchoredChannel.expectationFamily tables embed)
    (X : Matrix C C ℂ) (fixed : D.split.commutantChannel *ᵥ entries X = entries X) :
    Commute T (X ⊗ₖ (1 : Matrix Z Z ℂ)) :=
  PlacedUniformCodeModel.commute_unitaryHost D T member X fixed

end SymPlGH.OrdinaryUniformCodeModel
