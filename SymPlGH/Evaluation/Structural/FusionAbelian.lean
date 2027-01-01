module

public import SymPlGH.Evaluation.Structural.CodedSums

/-!
# The abelian law from the centralizer counts

See Lemma 17.15. The closure of `P_c M_ab` is the
Gram read `G(c, a, b)` (`closureRead_proj_comp_eq_gram`: slide `P_c` around the cup,
`closureRead_comp_proj`). With `G(c, a, b) = κ [c = f(a, b)]`, the count
`Σ_(b, c) G(c, a, b) G(c, b, a)` is `κ²` times the number of labels commuting with `a`. If its
pointwise powers have finitely many rays, the counts are all equal to the count at the unit, which
is every label, so the law is abelian (`comm_of_centralizer_rays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finitely many rays of the centralizer counts make the law abelian.** -/
theorem comm_of_centralizer_rays (out : ι → ι → ι) (vac : ι) (hl : ∀ b, out vac b = b)
    (hr : ∀ a, out a vac = a) (κ : ℂ) (hκ : κ ≠ 0) (t : ι → ι → ι → ℂ)
    (ht : ∀ c a b, t c a b = if c = out a b then κ else 0)
    (hfin : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun a => ∑ b, ∑ c, t c a b * t c b a) ^ (n + 1))).Finite) :
    ∀ a b, out a b = out b a := by
  set N : ι → ℕ := fun a => (Finset.univ.filter (fun b => out a b = out b a)).card
  set F : ι → ℂ := fun a => ∑ b, ∑ c, t c a b * t c b a
  have hF (a : ι) : F a = κ ^ 2 * (N a : ℂ) := by
    simp only [F, N, ht]
    have e (b : ι) : ∑ c, (if c = out a b then κ else 0) * (if c = out b a then κ else 0) =
        if out a b = out b a then κ ^ 2 else 0 := by
      rw [Finset.sum_eq_single (out a b) (fun c _ hc => by rw [ite_eq_right hc, zero_mul])
        (by simp)]
      rw [ite_eq_left rfl]
      split_ifs <;> ring
    simp only [e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hN (a : ι) : 0 < N a := Finset.card_pos.mpr ⟨vac, by simp [hl, hr]⟩
  have hFne (a : ι) : F a ≠ 0 := by
    rw [hF]; exact mul_ne_zero (pow_ne_zero _ hκ) (by exact_mod_cast (hN a).ne')
  -- two proportional powers
  set w : ℕ → (ι → ℂ) := fun n => F ^ (n + 1)
  have hmaps : ∀ n, projectiveRay ℂ (w n) ∈ projectiveRay ℂ '' Set.range w :=
    fun n => ⟨w n, ⟨n, rfl⟩, rfl⟩
  have : Finite (projectiveRay ℂ '' Set.range w) := hfin.to_subtype
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨projectiveRay ℂ (w n), hmaps n⟩ : projectiveRay ℂ '' Set.range w))
  have hray : ∃ n k : ℕ, k ≠ 0 ∧ projectiveRay ℂ (w n) = projectiveRay ℂ (w (n + k)) := by
    have e := congrArg Subtype.val heq
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨n₁, n₂ - n₁, by omega, by rw [show n₁ + (n₂ - n₁) = n₂ by omega]; exact e⟩
    · exact ⟨n₂, n₁ - n₂, by omega, by rw [show n₂ + (n₁ - n₂) = n₁ by omega]; exact e.symm⟩
  obtain ⟨n, k, hk, hnk⟩ := hray
  obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ _ _).mp hnk
  have hpow (a : ι) : F a ^ k = c := by
    have e := congrFun hc a
    simp only [w, Pi.smul_apply, Pi.pow_apply, Units.smul_def, smul_eq_mul] at e
    have hne : F a ^ (n + 1) ≠ 0 := pow_ne_zero _ (hFne a)
    apply mul_left_cancel₀ hne
    rw [← pow_add, show n + 1 + k = n + k + 1 by omega, ← e]
    ring
  have hNeq (a : ι) : N a = N vac := by
    have e : (κ ^ 2 * (N a : ℂ)) ^ k = (κ ^ 2 * (N vac : ℂ)) ^ k := by
      rw [← hF, ← hF, hpow, hpow]
    rw [mul_pow, mul_pow] at e
    have e' := mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hκ)) e
    have e'' : N a ^ k = N vac ^ k := by exact_mod_cast e'
    exact Nat.pow_left_injective hk e''
  have hNvac : N vac = Fintype.card ι := by
    simp [N, hl, hr, Finset.card_univ]
  intro a b
  have hfull : Finset.univ.filter (fun b => out a b = out b a) = Finset.univ :=
    Finset.eq_univ_of_card _ ((hNeq a).trans hNvac)
  have hb : b ∈ Finset.univ.filter (fun b => out a b = out b a) := by
    rw [hfull]; exact Finset.mem_univ b
  exact (Finset.mem_filter.mp hb).2

end Count

section Cyclic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} (R : PositiveRead D)
  {V : C} [ExactPairing V V]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A projection slides around the cup**: `tr(Y P) = tr(P Y)` when `η (P ⊗ 1) = η (1 ⊗ Q)` with
`P`, `Q` self-adjoint. -/
theorem closureRead_comp_proj (P Q : V ⟶ V) (hP : D.adjoint P = P) (hQ : D.adjoint Q = Q)
    (hcup : η_ V V ≫ (P ▷ V) = η_ V V ≫ (V ◁ Q)) (Y : V ⟶ V) :
    closureRead R (Y ≫ P) = closureRead R (P ≫ Y) := by
  unfold closureRead
  congr 1
  have hcup' : P ▷ V ≫ D.adjoint (η_ V V) = V ◁ Q ≫ D.adjoint (η_ V V) := by
    have e := congrArg D.adjoint hcup
    rwa [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, hP, hQ] at e
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hcup',
    ← whisker_exchange_assoc, ← Category.assoc (η_ V V), ← hcup, Category.assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → (V ⟶ V))

/-- **The closure of `P_c M_ab` is the Gram read.** -/
theorem closureRead_proj_comp_eq_gram (hadj : ∀ a, D.adjoint (P a) = P a)
    (hmul : ∀ a b, P a ≫ P b = if a = b then P a else 0) (j : ι → ι)
    (cupId : ∀ a, η_ V V ≫ (P a ▷ V) = η_ V V ≫ (V ◁ P (j a))) (Δ : V ⟶ V ⊗ V) (c a b : ι) :
    closureRead R (P c ≫ Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ) = gramRead R P Δ (c, a, b) := by
  rw [gramRead_eq R P hadj hmul Δ c a b]
  change _ = closureRead R (P c ≫ (Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ) ≫ P c)
  have e : P c ≫ (Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ) ≫ P c =
      (P c ≫ (Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ)) ≫ P c := (Category.assoc _ _ _).symm
  rw [e, closureRead_comp_proj R (P c) (P (j c)) (hadj c) (hadj (j c)) (cupId c),
    ← Category.assoc (P c) (P c), (hmul c c).trans (ite_eq_left rfl)]

end Cyclic

end SymPlGH.Evaluation.Symmetric
