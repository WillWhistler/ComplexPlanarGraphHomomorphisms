module

public import SymPlGH.Evaluation.Structural.FusionTableCore

/-!
# The cup table

See Lemma 17.15. With closed reads, a self-dual strand
and self-adjoint orthogonal projections resolving it, the cup table
`U(a, b) = read(ω (P_a ⊗ P_b) ω†)` is `d [b = j(a)]` for a permutation `j`, and
`ω (P_a ⊗ 1) = ω (1 ⊗ P_(j a))` (`exists_cupPermutation`). If the cup is COPY after the unit, the
unit lies in the vacuum grade and the fusion table is `off`, then `j(a)` is the inverse of `a` for
the fusion table (`cupPermutation_inverse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger
open scoped ComplexOrder

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  (R : PositiveRead D) {V : C} [ExactPairing V V]
  {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → (V ⟶ V))

/-- **The cup table is a permutation** (Lemma 17.15). -/
theorem exists_cupPermutation
    (hadj : ∀ a, D.adjoint (P a) = P a)
    (hmul : ∀ a b, P a ≫ P b = if a = b then P a else 0) (hsum : ∑ a, P a = 𝟙 V)
    (d : ℕ) (hd : 0 < d) (vac : ι)
    (closure : ∀ a, η_ V V ≫ (P a ▷ V) ≫ D.adjoint (η_ V V) = (d : ℂ) • 𝟙 _)
    (cupVacuum : η_ V V ≫ (P vac ▷ V) = η_ V V ≫ (V ◁ P vac))
    (powersU : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun p : ι × ι => cupRead R P p.1 p.2) ^ (n + 1))).Finite) :
    ∃ j : ι → ι, Function.Bijective j ∧
      (∀ a, η_ V V ≫ (P a ▷ V) = η_ V V ≫ (V ◁ P (j a))) ∧
      (∀ a b, η_ V V ≫ (P a ⊗ₘ P b) ≠ 0 ↔ b = j a) := by
  classical
  have dpos : (0 : ℝ) < d := by exact_mod_cast hd
  have dne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsq (a : ι) : P a ≫ P a = P a := (hmul a a).trans (ite_eq_left rfl)
  -- closure reads
  have closureVal (a : ι) : closureRead R (P a) = d := by
    unfold closureRead
    rw [closure, R.read_smul_id]
  have Pne (a : ι) : P a ≠ 0 := by
    intro h
    have := closureVal a
    rw [h] at this
    unfold closureRead at this
    rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, map_zero] at this
    exact dne this.symm
  -- Step 1: the cup table
  have Urow (a : ι) : ∑ b, cupRead R P a b = d := by
    have e : ∑ b, cupRead R P a b = closureRead R (P a) := by
      unfold cupRead closureRead
      rw [← map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.tensor_sum,
        hsum, MonoidalCategory.tensorHom_id]
    rw [e, closureVal]
  have Uanchor : cupRead R P vac vac = d := by
    have e : η_ V V ≫ (P vac ⊗ₘ P vac) = η_ V V ≫ (P vac ▷ V) := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc, cupVacuum, Category.assoc, ← whiskerLeft_comp, hmul,
        ite_eq_left rfl, ← cupVacuum]
    unfold cupRead
    rw [← Category.assoc, e, Category.assoc, closure, R.read_smul_id]
  let tU : ι × ι × ι → ℝ := fun p => (cupRead R P p.1 p.2.2).re / d
  have tU_eq (p : ι × ι × ι) : ((tU p : ℝ) : ℂ) = (d : ℂ)⁻¹ * cupRead R P p.1 p.2.2 := by
    simp only [tU, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [← eq_re_of_nonneg (cupRead_nonneg R P hadj hmul _ _), div_eq_inv_mul]
  have hU' : (projectiveRay ℂ '' Set.range
      (fun k : ℕ => (fun p => ((tU p : ℝ) : ℂ)) ^ (k + 1))).Finite := by
    have h := finitePowers_reindex (fun p : ι × ι => cupRead R P p.1 p.2)
      (fun p : ι × ι × ι => (p.1, p.2.2)) (d : ℂ)⁻¹ (inv_ne_zero dne) powersU
    have e : (fun p => ((tU p : ℝ) : ℂ)) = (fun p => (d : ℂ)⁻¹ * cupRead R P p.1 p.2.2) :=
      funext tU_eq
    rw [e]
    exact h
  obtain ⟨jj, hj⟩ := SymPlGH.exists_fusionSelector_of_finitePowers tU vac hU'
    (by
      simp only [tU, Uanchor, Complex.natCast_re]
      exact div_self dpos.ne')
    (fun p => div_nonneg (Complex.nonneg_iff.mp (cupRead_nonneg R P hadj hmul _ _)).1 dpos.le)
    (fun a b => by
      simp only [tU]
      rw [← Finset.sum_div, ← Complex.re_sum, Urow, Complex.natCast_re, div_self dpos.ne'])
  let j : ι → ι := fun a => jj a vac
  have Uval (a c : ι) : cupRead R P a c = if c = j a then (d : ℂ) else 0 := by
    have h := hj a vac c
    have e := tU_eq (a, vac, c)
    rw [h] at e
    split_ifs at e ⊢ with hc
    · rw [Complex.ofReal_one] at e
      field_simp at e
      exact e.symm
    · rw [Complex.ofReal_zero] at e
      exact ((mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero dne))
  have cupSplit (a c : ι) (hc : c ≠ j a) : η_ V V ≫ (P a ⊗ₘ P c) = 0 :=
    cup_proj_eq_zero R P hadj hmul a c ((Uval a c).trans (ite_eq_right hc))
  have cupLeft (a : ι) : η_ V V ≫ (P a ▷ V) = η_ V V ≫ (P a ⊗ₘ P (j a)) := by
    rw [← MonoidalCategory.tensorHom_id, ← hsum, CategoryTheory.tensor_sum, Preadditive.comp_sum,
      Finset.sum_eq_single (j a)]
    · intro c _ hc; exact cupSplit a c hc
    · intro h; exact absurd (Finset.mem_univ _) h
  have jsurj : Function.Surjective j := by
    intro b
    by_contra hb
    push Not at hb
    have z : η_ V V ≫ (V ◁ P b) = 0 := by
      rw [← MonoidalCategory.id_tensorHom, ← hsum, CategoryTheory.sum_tensor, Preadditive.comp_sum]
      exact Finset.sum_eq_zero (fun a _ => cupSplit a b (Ne.symm (hb a)))
    apply Pne b
    apply cup_whiskerLeft_injective
    rw [z, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
  have jbij : Function.Bijective j := ⟨Finite.injective_iff_surjective.mpr jsurj, jsurj⟩
  have cupRight (b : ι) : η_ V V ≫ (V ◁ P b) = η_ V V ≫ (P (Function.surjInv jsurj b) ⊗ₘ P b) := by
    rw [← MonoidalCategory.id_tensorHom, ← hsum, CategoryTheory.sum_tensor, Preadditive.comp_sum,
      Finset.sum_eq_single (Function.surjInv jsurj b)]
    · intro a _ ha
      apply cupSplit
      intro e
      exact ha (jbij.1 (e.symm.trans (Function.surjInv_eq jsurj b).symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  have cupId (a : ι) : η_ V V ≫ (P a ▷ V) = η_ V V ≫ (V ◁ P (j a)) := by
    rw [cupLeft, cupRight]
    have : Function.surjInv jsurj (j a) = a := jbij.1 (Function.surjInv_eq jsurj (j a))
    rw [this]
  refine ⟨j, jbij, cupId, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hb
    exact h (cupSplit a b hb)
  · intro z
    have hu := Uval a b
    rw [ite_eq_left h] at hu
    unfold cupRead at hu
    rw [show η_ V V ≫ (P a ⊗ₘ P b) ≫ D.adjoint (η_ V V) =
      (η_ V V ≫ (P a ⊗ₘ P b)) ≫ D.adjoint (η_ V V) from (Category.assoc _ _ _).symm, z,
      Limits.zero_comp, map_zero] at hu
    exact dne hu.symm

/-- **The cup permutation is the inverse for the fusion table**: if the cup is COPY after the unit
`u`, `u` lies in the vacuum grade and `P_c Δ (P_a ⊗ P_b) = 0` off `c = f(a, b)`, then
`f(a, j(a)) = vac`. -/
theorem cupPermutation_inverse (Δ : V ⟶ V ⊗ V) (u : 𝟙_ C ⟶ V) (vac : ι) (hsum : ∑ a, P a = 𝟙 V)
    (cupCopy : η_ V V = u ≫ Δ) (unitGrade : ∀ c, c ≠ vac → u ≫ P c = 0)
    (out : ι → ι → ι) (off : ∀ a b c, c ≠ out a b → P c ≫ (Δ ≫ (P a ⊗ₘ P b)) = 0)
    (a b : ι) (hne : η_ V V ≫ (P a ⊗ₘ P b) ≠ 0) : out a b = vac := by
  by_contra hout
  apply hne
  rw [cupCopy, Category.assoc]
  calc u ≫ Δ ≫ (P a ⊗ₘ P b) = u ≫ (∑ c, P c) ≫ Δ ≫ (P a ⊗ₘ P b) := by rw [hsum, Category.id_comp]
    _ = ∑ c, u ≫ P c ≫ Δ ≫ (P a ⊗ₘ P b) := by rw [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 0 := Finset.sum_eq_zero fun c _ => by
        by_cases hc : c = vac
        · subst hc
          rw [off a b c (fun h => hout h.symm), Limits.comp_zero]
        · rw [← Category.assoc, unitGrade c hc, Limits.zero_comp]

end SymPlGH.Evaluation.Symmetric
