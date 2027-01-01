module

public import SymPlGH.Paper.OrderEightFamily.Phases
public import SymPlGH.Paper.OrderEightFamily.Reduction
public import SymPlGH.Paper.OrderEightFamily.CoreTheorem
public import SymPlGH.Paper.OrderEightFamily.FamilyFiniteType

/-!
# Lemma 46.4: order at most eight over the fourth roots of unity

A symmetric matrix of order at most eight with entries in `{±1, ±i}` whose rows are pairwise
orthogonal or proportional has finite type if and only if it is of group type or equivalent, by a
renumbering of the colours, a scalar in `{±1, ±i}` and complex conjugation, to one of the 32
matrices `C^{ε,j,k,l}` of the family around the matrix of order eight.

The proof follows the paper. Group type gives finite type (Lemma 11.3), and so do the 32 matrices
(Theorem 50.22); finite type is invariant under the equivalence. Conversely, finite type
gives torsion at one and two terminals (Lemma 2.1); after the scalar `M (0, 0)⁻¹` the matrix is
`D K D` with a core `K`, which by the paths F4 and F5 and Theorem 50.23 is one of twelve cores
after a renumbering of the colours; the lemmas on the phases, with the lists of Lemma 50.32 and
the 77 rejected orbits, then give group type or a matrix of the family.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper SymPlGH.Paper.QuadraticPhase

/-- Group type gives finite type. -/
theorem IsOfGroupType.finiteType {C : Type} [Fintype C] {M : Matrix C C ℂ} (h : IsOfGroupType M) :
    FiniteType M := by
  obtain ⟨Γ, i1, i2, a, φ, N, β, c, -, hN, hφ, hβ, -, -, hq, hM⟩ := h
  have : M = Matrix.of fun y z => c * φ y * φ z * β (a y) (a z) := by ext y z; exact hM y z
  rw [this]
  exact finiteType_twins hN hφ hβ hq c

/-- The "if" direction. -/
theorem finiteType_of_groupType_or_family {C : Type} [Fintype C] {M : Matrix C C ℂ}
    (h : IsOfGroupType M ∨ ∃ e j k l, EquivalentHere M (family e j k l)) : FiniteType M := by
  rcases h with h | ⟨e, j, k, l, h⟩
  · exact h.finiteType
  · exact h.finiteType_iff.mpr (family_finiteType e j k l)

/-- **The "only if" direction.** -/
theorem groupType_or_family_of_finiteType {n : ℕ} [NeZero n] (hn : n ≤ 8)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsQuaternaryTwinnedHadamard M) (hFT : FiniteType M) :
    IsOfGroupType M ∨ ∃ e j k l, EquivalentHere M (family e j k l) := by
  obtain ⟨A, rfl⟩ := exists_exponents hM.entry
  -- the scalar
  have hE1 : EquivalentHere (ofExponents A) (ofExponents (normExp A)) :=
    ⟨Equiv.refl _, cpow (A 0 0), false, isFourthRoot_cpow _, fun x y => by
      rw [ofExponents_normExp]; simp [twist]⟩
  have hFT1 : FiniteType (ofExponents (normExp A)) := hE1.finiteType_iff.mp hFT
  rw [normExp_eq] at hE1 hFT1
  -- the core
  obtain ⟨h4, h5⟩ := core_paths_torsion _ _ hFT1
  obtain ⟨b, m, hb, hmn, σ, hσ0, hσ⟩ :=
    coreClassification hn _ (isCore_coreExp hM) h4 h5
  -- the renumbering
  set δ : Fin n → ZMod 4 := fun x => diagExp A (σ x)
  have hcore : ∀ x y, coreExp A (σ x) (σ y) = coreKx b m n x y := fun x y => by
    have := hσ x y
    rw [canonicalCore_eq] at this
    exact cpow_injective this
  have hE2 : EquivalentHere (ofExponents (dkdExponent (coreKx b m n) δ))
      (ofExponents (dkdExponent (coreExp A) (diagExp A))) :=
    ⟨σ, 1, false, Or.inl rfl, fun x y => by
      simp only [twist, ofExponents, dkdExponent, δ, hcore, one_mul, Bool.false_eq_true,
        ↓reduceIte]⟩
  have hFT2 := hE2.finiteType_iff.mpr hFT1
  have h0 : δ 0 = 0 := by simp only [δ, hσ0, diagExp_zero]
  rcases phases_twelve b m hb n hn hmn δ h0 hFT2 with hg | ⟨e, j, k, l, hf⟩
  · exact Or.inl (hE1.isOfGroupType (hE2.symm.isOfGroupType hg))
  · exact Or.inr ⟨e, j, k, l, hE1.trans (hE2.symm.trans hf)⟩

/-- **Lemma 46.4 (order at most eight).** A symmetric matrix of order at most eight with entries in
`{±1, ±i}` whose rows are pairwise orthogonal or proportional has finite type if and only if it is
of group type or equivalent to one of the 32 matrices `C^{ε,j,k,l}`. -/
theorem orderAtMostEight_finiteType_iff {n : ℕ} [NeZero n] (hn : n ≤ 8)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsQuaternaryTwinnedHadamard M) :
    FiniteType M ↔ IsOfGroupType M ∨ ∃ e j k l, EquivalentHere M (family e j k l) :=
  ⟨groupType_or_family_of_finiteType hn hM, finiteType_of_groupType_or_family⟩

end SymPlGH.Paper.OrderEightFamily
