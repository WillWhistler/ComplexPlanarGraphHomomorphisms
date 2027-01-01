module

public import SymPlGH.Paper.OrderEightFamily.Defs
public import SymPlGH.Paper.Statement.Reindex
public import SymPlGH.Paper.NormalForm.TypesSheet

/-!
# Finite type under the equivalence of Section 46.4

Finite type is unchanged by a renumbering of the colours, by a nonzero scalar and by complex
conjugation; hence by the equivalence `EquivalentHere`, which is an equivalence relation.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open PlanarCounting.Statement SymPlGH.Paper
open scoped ComplexConjugate

section Scalar

variable {K C : Type} [Field K] [Fintype C]

open scoped Classical in
theorem gadgetValue_smul (s : K) (M : Matrix C C K) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) :
    gadgetValue (s • M) G = s ^ Fintype.card E • gadgetValue M G := by
  funext x
  simp only [gadgetValue, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Pi.smul_apply, Finset.mul_sum]

open scoped Classical in
theorem identifyTerminals_smul {D : Type} [Fintype D] {n m : ℕ} (occ : Fin n → Fin m) (c : K)
    (T : (Fin m → D) → K) : identifyTerminals occ (c • T) = c • identifyTerminals occ T := by
  funext x
  simp only [identifyTerminals, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem span_smul_singleton {W : Type} [AddCommGroup W] [Module K W] {c : K} (hc : c ≠ 0) (T : W) :
    Submodule.span K {c • T} = Submodule.span K {T} :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) T

/-- **Finite type is unchanged by a nonzero scalar.** -/
theorem finiteType_smul_iff {s : K} (hs : s ≠ 0) (M : Matrix C C K) :
    FiniteType (s • M) ↔ FiniteType M := by
  have key : ∀ (n m : ℕ) (occ : Fin n → Fin m),
      (fun T => Submodule.span K {T}) '' (identifyTerminals occ '' gadgetValues (s • M) m) =
      (fun T => Submodule.span K {T}) '' (identifyTerminals occ '' gadgetValues M m) := by
    intro n m occ
    ext P
    constructor
    · rintro ⟨_, ⟨_, ⟨V, E, iV, iE, G, hG, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨V, E, iV, iE, G, hG, rfl⟩, rfl⟩, ?_⟩
      simp only [gadgetValue_smul, identifyTerminals_smul, span_smul_singleton (pow_ne_zero _ hs)]
    · rintro ⟨_, ⟨_, ⟨V, E, iV, iE, G, hG, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨V, E, iV, iE, G, hG, rfl⟩, rfl⟩, ?_⟩
      simp only [gadgetValue_smul, identifyTerminals_smul, span_smul_singleton (pow_ne_zero _ hs)]
  simp only [FiniteType, key]

end Scalar

/-! ### The equivalence -/

theorem isFourthRoot_ne_zero {s : ℂ} (hs : IsFourthRoot s) : s ≠ 0 := by
  rcases hs with rfl | rfl | rfl | rfl <;> simp [Complex.I_ne_zero]

theorem twist_matrix_eq {C D : Type} (M : Matrix C C ℂ) (N : Matrix D D ℂ) (σ : C ≃ D) (s : ℂ)
    (c : Bool) (h : ∀ x y, M x y = twist s c (N (σ x) (σ y))) :
    M = s • ((if c then N.map (starRingEnd ℂ) else N).submatrix σ σ) := by
  ext x y
  rw [h]
  cases c <;> simp [twist]

/-- **Finite type is invariant under the equivalence.** -/
theorem EquivalentHere.finiteType_iff {C D : Type} [Fintype C] [Fintype D] {M : Matrix C C ℂ}
    {N : Matrix D D ℂ} (h : EquivalentHere M N) : FiniteType M ↔ FiniteType N := by
  obtain ⟨σ, s, c, hs, hM⟩ := h
  rw [twist_matrix_eq M N σ s c hM, finiteType_smul_iff (isFourthRoot_ne_zero hs),
    finiteType_submatrix]
  cases c
  · rfl
  · exact finiteType_map_iff N (starRingEnd ℂ)

theorem EquivalentHere.refl {C : Type} (M : Matrix C C ℂ) : EquivalentHere M M :=
  ⟨Equiv.refl C, 1, false, Or.inl rfl, fun x y => by simp [twist]⟩

theorem isFourthRoot_inv {s : ℂ} (hs : IsFourthRoot s) : IsFourthRoot s⁻¹ := by
  rcases hs with rfl | rfl | rfl | rfl <;> simp [IsFourthRoot]

theorem isFourthRoot_mul {s t : ℂ} (hs : IsFourthRoot s) (ht : IsFourthRoot t) :
    IsFourthRoot (s * t) := by
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
    simp [IsFourthRoot]

theorem isFourthRoot_conj {s : ℂ} (hs : IsFourthRoot s) : IsFourthRoot (conj s) := by
  rcases hs with rfl | rfl | rfl | rfl <;> simp [IsFourthRoot]

theorem EquivalentHere.symm {C D : Type} {M : Matrix C C ℂ} {N : Matrix D D ℂ}
    (h : EquivalentHere M N) : EquivalentHere N M := by
  obtain ⟨σ, s, c, hs, hM⟩ := h
  have hs0 := isFourthRoot_ne_zero hs
  cases c
  · refine ⟨σ.symm, s⁻¹, false, isFourthRoot_inv hs, fun x y => ?_⟩
    simp only [twist, hM, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte]
    field_simp
  · refine ⟨σ.symm, conj s⁻¹, true, isFourthRoot_conj (isFourthRoot_inv hs), fun x y => ?_⟩
    simp only [twist, hM, Equiv.apply_symm_apply, ↓reduceIte, map_mul, Complex.conj_conj, map_inv₀]
    have : (starRingEnd ℂ) s ≠ 0 := by simpa using hs0
    rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]

theorem EquivalentHere.trans {C D E : Type} {M : Matrix C C ℂ} {N : Matrix D D ℂ}
    {P : Matrix E E ℂ} (h : EquivalentHere M N) (h' : EquivalentHere N P) :
    EquivalentHere M P := by
  obtain ⟨σ, s, c, hs, hM⟩ := h
  obtain ⟨τ, t, c', ht, hN⟩ := h'
  cases c
  · refine ⟨σ.trans τ, s * t, c', isFourthRoot_mul hs ht, fun x y => ?_⟩
    simp only [hM, hN, twist, Equiv.trans_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  · refine ⟨σ.trans τ, s * conj t, !c', isFourthRoot_mul hs (isFourthRoot_conj ht),
      fun x y => ?_⟩
    simp only [hM, hN, twist, Equiv.trans_apply, ↓reduceIte]
    cases c' <;> simp [mul_assoc]

end SymPlGH.Paper.OrderEightFamily
