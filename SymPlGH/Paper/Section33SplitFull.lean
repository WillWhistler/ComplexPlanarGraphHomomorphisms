module

public import SymPlGH.Paper.SplitCoordinates

/-!
# Lemma 33.6 (split), as printed

For a symmetric Hadamard matrix `U` with unit diagonal and a partition `X` of its indices with
the hypotheses of Lemma 33.6, the map `y ↦ ([y]_X, [y]_{ann X})` is a bijection, and there are
symmetric Hadamard matrices `U₁` on the parts of `X` (of order the part size of `ann X`) and
`U₂` on the parts of `ann X` (of order the part size of `X`), with unit diagonal, and signs `γ`
on the pairs with `U(y, y') = γ γ' U₁ U₂`. At every level at `U` with the indicators of `X` and
`ann X` insertable, the equalities of the two coordinates are insertable.

* `isHadamard_of_splitFormula`: a factor of a split Hadamard matrix is Hadamard.
* `splitData_of_pair_full`: **Lemma 33.6**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Paper.SplitParts

open Matrix SymPlGH.TwoSorted SymPlGH.Core SymPlGH.Hardness.Ordinary.Channel
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Factor

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The entries of the first factor of a split unimodular matrix are unimodular. -/
theorem entry_unit_of_splitFormula (U : Matrix ι ι ℂ) (hU : U.IsHadamard) (φ : ι ≃ α × β)
    (g : α × β → ℂ) (U₁ : Matrix α α ℂ) (U₂ : Matrix β β ℂ)
    (formula : ∀ p p' x x', U (φ.symm (p, x)) (φ.symm (p', x')) =
      g (p, x) * g (p', x') * U₁ p p' * U₂ x x')
    (g_sq : ∀ u, g u * g u = 1) (U₂_diag : ∀ x, U₂ x x = 1) (x : β) (p p' : α) :
    U₁ p p' * star (U₁ p p') = 1 := by
  have h := Unitary.mul_star_self_of_mem (hU.apply_mem (φ.symm (p, x)) (φ.symm (p', x)))
  rw [formula, U₂_diag, star_mul', star_mul', star_mul', star_one] at h
  have g1 := star_mul_self_of_mul_self_eq_one (g_sq (p, x))
  have g2 := star_mul_self_of_mul_self_eq_one (g_sq (p', x))
  linear_combination h - (U₁ p p' * star (U₁ p p') * (star (g (p', x)) * g (p', x))) * g1 -
    U₁ p p' * star (U₁ p p') * g2

/-- **A factor of a split Hadamard matrix is a Hadamard matrix**: if
`U(φ⁻¹(p,x), φ⁻¹(p',x')) = g(p,x) g(p',x') U₁(p,p') U₂(x,x')` with `g² = 1`, `U₂` unimodular with
unit diagonal, then `U₁` is a Hadamard matrix. -/
theorem isHadamard_of_splitFormula (U : Matrix ι ι ℂ) (hU : U.IsHadamard) (φ : ι ≃ α × β)
    (g : α × β → ℂ) (U₁ : Matrix α α ℂ) (U₂ : Matrix β β ℂ)
    (formula : ∀ p p' x x', U (φ.symm (p, x)) (φ.symm (p', x')) =
      g (p, x) * g (p', x') * U₁ p p' * U₂ x x')
    (g_sq : ∀ u, g u * g u = 1) (U₂_diag : ∀ x, U₂ x x = 1)
    (U₂_unit : ∀ x x', U₂ x x' * star (U₂ x x') = 1) (x : β) : U₁.IsHadamard := by
  have unit1 := entry_unit_of_splitFormula U hU φ g U₁ U₂ formula g_sq U₂_diag x
  have g_unit : ∀ u, star (g u) * g u = 1 := fun u => star_mul_self_of_mul_self_eq_one (g_sq u)
  have orth : ∀ {p q : α}, p ≠ q → ∑ p', U₁ p p' * star (U₁ q p') = 0 := by
    intro p q hpq
    have yz : φ.symm (p, x) ≠ φ.symm (q, x) := by
      intro h
      exact hpq (congrArg Prod.fst (φ.symm.injective h))
    have hH := congrFun (congrFun hU.mul_conjTranspose (φ.symm (p, x))) (φ.symm (q, x))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      yz, ite_false, smul_zero] at hH
    rw [← φ.symm.sum_comp, Fintype.sum_prod_type] at hH
    set c := g (p, x) * star (g (q, x)) with hc
    have term (p' : α) (x' : β) :
        U (φ.symm (p, x)) (φ.symm (p', x')) * star (U (φ.symm (q, x)) (φ.symm (p', x'))) =
          c * (U₁ p p' * star (U₁ q p')) := by
      rw [formula, formula, star_mul', star_mul', star_mul']
      have gw := g_unit (p', x')
      have vv := U₂_unit x x'
      rw [hc]
      linear_combination (g (p, x) * star (g (q, x)) * U₁ p p' * star (U₁ q p')) *
        (U₂ x x' * star (U₂ x x')) * gw +
        (g (p, x) * star (g (q, x)) * U₁ p p' * star (U₁ q p')) * vv
    simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hH
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hH
    have cβ : (Fintype.card β : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
    have cne : c ≠ 0 := by
      intro h0
      have g1 := g_unit (p, x)
      have g2 := g_unit (q, x)
      rcases mul_eq_zero.mp h0 with h | h
      · rw [h, mul_zero] at g1; exact zero_ne_one g1
      · rw [star_eq_zero] at h; rw [h, mul_zero] at g2; exact zero_ne_one g2
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hH).resolve_left cβ)).resolve_left cne)
  have entry (p p' : α) : U₁ p p' ∈ unitary ℂ := by
    rw [Unitary.mem_iff]
    exact ⟨by rw [mul_comm]; exact unit1 p p', unit1 p p'⟩
  have hmul : U₁ * U₁ᴴ = (Fintype.card α : ℂ) • (1 : Matrix α α ℂ) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [unit1, ite_true]
      simp
    · rw [orth hpq]
      simp [hpq]
  rcases isEmpty_or_nonempty α with h | h
  · refine ⟨entry, hmul, ?_⟩
    ext p
    exact h.elim p
  · exact IsHadamard.of_mul_conjTranspose entry hmul
      (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

end Factor

/-- **Lemma 33.6 (split)**, as printed. Let `U` be a symmetric Hadamard matrix with unit
diagonal, and `X` a partition of its indices into parts of one size `f ≥ 2` whose annihilator
`ann X = D(X)` has parts of one size `e ≥ 2`, with `f e = m_U`, `D(D(X)) = X` and `X ⊓ ann X`
the partition into single indices. Then the map `y ↦ ([y]_X, [y]_{ann X})` is a bijection of the
indices with the pairs of a part of `X` and a part of `ann X`, and there are symmetric Hadamard
matrices `U₁` on the parts of `X`, of order `e = |ann X|`, and `U₂` on the parts of `ann X`, of
order `f = |X|`, with unit diagonal, and signs `γ = ±1` on the pairs, with
`U(y, y') = γ([y]_X, [y]_{ann X}) γ([y']_X, [y']_{ann X}) U₁([y]_X, [y']_X) U₂([y]_{ann X}, [y']_{ann X})`.
If the indicators of `X` and of `ann X` are insertable at `U` (at any level `Lv` at `U`), then the
equality of the second coordinate and the equality of the first are insertable at `U`. -/
theorem splitData_of_pair_full (U : Matrix ι ι ℂ) (hU : U.IsHadamard) (hsymm : ∀ i j, U i j = U j i)
    (hdiag : ∀ i, U i i = 1) {X : Setoid ι} {f e : ℕ} (wX : ClassAverageWidth X f)
    (wD : ClassAverageWidth (hadamardColumnDual U hU X) e) (two_f : 2 ≤ f) (two_e : 2 ≤ e)
    (size : f * e = Fintype.card ι)
    (dd : hadamardColumnDual U hU (hadamardColumnDual U hU X) = X)
    (meet : X ⊓ hadamardColumnDual U hU X = ⊥) :
    Function.Bijective
        (fun y => (Quotient.mk X y, Quotient.mk (hadamardColumnDual U hU X) y)) ∧
      ∃ (U₁ : Matrix (Quotient X) (Quotient X) ℂ)
        (U₂ : Matrix (Quotient (hadamardColumnDual U hU X)) (Quotient (hadamardColumnDual U hU X)) ℂ)
        (γ : Quotient X × Quotient (hadamardColumnDual U hU X) → ℂ),
        U₁.IsHadamard ∧ (∀ p p', U₁ p p' = U₁ p' p) ∧ (∀ p, U₁ p p = 1) ∧
        Fintype.card (Quotient X) = e ∧
        U₂.IsHadamard ∧ (∀ x x', U₂ x x' = U₂ x' x) ∧ (∀ x, U₂ x x = 1) ∧
        Fintype.card (Quotient (hadamardColumnDual U hU X)) = f ∧
        (∀ u, γ u = 1 ∨ γ u = -1) ∧
        (∀ y y', U y y' =
          γ (Quotient.mk X y, Quotient.mk (hadamardColumnDual U hU X) y) *
            γ (Quotient.mk X y', Quotient.mk (hadamardColumnDual U hU X) y') *
            U₁ (Quotient.mk X y) (Quotient.mk X y') *
            U₂ (Quotient.mk (hadamardColumnDual U hU X) y)
              (Quotient.mk (hadamardColumnDual U hU X) y')) ∧
        ∀ Lv : ChannelLevel ι, Lv.H = U → Lv.Av (indicator X) →
          Lv.Av (indicator (hadamardColumnDual Lv.H Lv.hadamard X)) →
          Lv.Av (indicator (Setoid.ker fun y => Quotient.mk (hadamardColumnDual U hU X) y)) ∧
            Lv.Av (indicator (Setoid.ker fun y => Quotient.mk X y)) := by
  set D := hadamardColumnDual U hU X with hDdef
  have cα : Fintype.card (Quotient X) = e := by
    have h1 := card_quotient_mul wX
    rw [← size, mul_comm f e] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have cβ : Fintype.card (Quotient D) = f := by
    have h1 := card_quotient_mul wD
    rw [← size] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  let m : ι → Quotient X × Quotient D := fun y => (Quotient.mk X y, Quotient.mk D y)
  have inj : Function.Injective m := by
    intro y y' h
    have h1 : X y y' := Quotient.exact (congrArg Prod.fst h)
    have h2 : D y y' := Quotient.exact (congrArg Prod.snd h)
    have h3 : (X ⊓ D) y y' := Setoid.inf_iff_and.mpr ⟨h1, h2⟩
    rw [meet, Setoid.bot_def] at h3
    exact h3
  have bij : Function.Bijective m := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    rw [Fintype.card_prod, cα, cβ, mul_comm, size]
  have base : Nonempty ι := by
    apply Fintype.card_pos_iff.mp
    rw [← size]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨y₀⟩ := base
  let φ : ι ≃ Quotient X × Quotient D := Equiv.ofBijective m bij
  have φfst : ∀ y, (φ y).1 = Quotient.mk X y := fun y => rfl
  have φsnd : ∀ y, (φ y).2 = Quotient.mk D y := fun y => rfl
  let A : Quotient X × Quotient D → Quotient X × Quotient D → ℂ :=
    fun u v => U (φ.symm u) (φ.symm v)
  have unit : ∀ i j, U i j * star (U i j) = 1 := fun i j =>
    Unitary.mul_star_self_of_mem (hU.apply_mem i j)
  have ne : ∀ u v, A u v ≠ 0 := fun u v h => by
    have := unit (φ.symm u) (φ.symm v); simp only [A] at h; rw [h, zero_mul] at this
    exact zero_ne_one this
  have sym : ∀ u v, A u v = A v u := fun u v => hsymm _ _
  have one : ∀ u, A u u = 1 := fun u => hdiag _
  have ratio : ∀ {Y : Setoid ι} {y y' a b : ι}, (hadamardColumnDual U hU Y).r y y' →
      Y a b → U a y' / U a y = U b y' / U b y := by
    intro Y y y' a b hyy hab
    have h := hyy a b hab
    simp only [diamondColumnPhase] at h
    rw [div_eq_mul_inv, div_eq_mul_inv, ← star_eq_inv_of_unit (unit a y),
      ← star_eq_inv_of_unit (unit b y)]
    exact h
  have coordF : ∀ u : Quotient X × Quotient D, Quotient.mk X (φ.symm u) = u.1 := fun u => by
    rw [← φfst, Equiv.apply_symm_apply]
  have coordD : ∀ u : Quotient X × Quotient D, Quotient.mk D (φ.symm u) = u.2 := fun u => by
    rw [← φsnd, Equiv.apply_symm_apply]
  have R1 : ∀ (x : Quotient D) (p p' : Quotient X) (a b : Quotient X × Quotient D), a.1 = b.1 →
      A a (p', x) / A a (p, x) = A b (p', x) / A b (p, x) := by
    intro x p p' a b hab
    have hyy : D (φ.symm (p, x)) (φ.symm (p', x)) := by
      apply Quotient.exact; rw [coordD, coordD]
    have hrows : X (φ.symm a) (φ.symm b) := by
      apply Quotient.exact; rw [coordF, coordF, hab]
    exact ratio hyy hrows
  have R2 : ∀ (p : Quotient X) (x x' : Quotient D) (a b : Quotient X × Quotient D), a.2 = b.2 →
      A a (p, x') / A a (p, x) = A b (p, x') / A b (p, x) := by
    intro p x x' a b hab
    have hyy : (hadamardColumnDual U hU D) (φ.symm (p, x)) (φ.symm (p, x')) := by
      rw [dd]; apply Quotient.exact; rw [coordF, coordF]
    have hrows : D (φ.symm a) (φ.symm b) := by
      apply Quotient.exact; rw [coordD, coordD, hab]
    exact ratio hyy hrows
  let p₀ := (φ y₀).1
  let x₀ := (φ y₀).2
  let U₁ : Matrix (Quotient X) (Quotient X) ℂ := fun p p' => A (p, x₀) (p', x₀)
  let U₂ : Matrix (Quotient D) (Quotient D) ℂ := fun x x' => A (p₀, x) (p₀, x')
  let γ : Quotient X × Quotient D → ℂ := splitGauge A p₀ x₀
  have formula : ∀ p p' x x', U (φ.symm (p, x)) (φ.symm (p', x')) =
      γ (p, x) * γ (p', x') * U₁ p p' * U₂ x x' := fun p p' x x' =>
    split_formula A ne sym one R1 R2 p₀ x₀ p p' x x'
  have g_sq : ∀ u, γ u * γ u = 1 := splitGauge_sq A ne sym one R1 R2 p₀ x₀
  have U₁_diag : ∀ p, U₁ p p = 1 := fun p => one _
  have U₂_diag : ∀ x, U₂ x x = 1 := fun x => one _
  -- the formula with the coordinates exchanged
  let ψ : ι ≃ Quotient D × Quotient X := φ.trans (Equiv.prodComm _ _)
  let γ' : Quotient D × Quotient X → ℂ := fun v => γ (v.2, v.1)
  have formula' : ∀ x x' p p', U (ψ.symm (x, p)) (ψ.symm (x', p')) =
      γ' (x, p) * γ' (x', p') * U₂ x x' * U₁ p p' := by
    intro x x' p p'
    simp only [ψ, γ', Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
    rw [formula]
    ring
  have U₂_unit := entry_unit_of_splitFormula U hU ψ γ' U₂ U₁ formula' (fun v => g_sq _) U₁_diag p₀
  have U₁_unit := entry_unit_of_splitFormula U hU φ γ U₁ U₂ formula g_sq U₂_diag x₀
  refine ⟨bij, U₁, U₂, γ,
    isHadamard_of_splitFormula U hU φ γ U₁ U₂ formula g_sq U₂_diag U₂_unit x₀,
    fun p p' => sym _ _, U₁_diag, cα,
    isHadamard_of_splitFormula U hU ψ γ' U₂ U₁ formula' (fun v => g_sq _) U₁_diag U₁_unit p₀,
    fun x x' => sym _ _, U₂_diag, cβ, fun u => mul_self_eq_one_iff.mp (g_sq u), ?_, ?_⟩
  · intro y y'
    have := formula (φ y).1 (φ y').1 (φ y).2 (φ y').2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
    exact this
  · intro Lv hLv avX avD
    subst hLv
    have e1 : indicator (Setoid.ker fun y => Quotient.mk X y) = indicator X := by
      ext a b
      simp only [indicator, Matrix.of_apply, Setoid.ker_def, Quotient.eq]
    have e2 : indicator (Setoid.ker fun y => Quotient.mk D y) = indicator D := by
      ext a b
      simp only [indicator, Matrix.of_apply, Setoid.ker_def, Quotient.eq]
    rw [e1, e2]
    exact ⟨avD, avX⟩

/-- **Lemma 33.6 (split).** The printed statement: `SymPlGH.Paper.SplitParts.splitData_of_pair_full`. -/
alias _root_.SymPlGH.Hardness.Ordinary.Channel.splitData_of_pair := SymPlGH.Paper.SplitParts.splitData_of_pair_full

end SymPlGH.Paper.SplitParts
