module

public import SymPlGH.Paper.Section14StepsCommutant
public import SymPlGH.Paper.Section14StepsKrausSpan

/-!
# The channel `Φ ∘ E` and the conjugation of the algebra of the side (Section 14.6, Step 4)

Let a channel `Φ` have the normal form `Φ(X) = ∑_k W E'_k X E'_k W^*` (`StepsCommutant.normal_form`), and let
`E(Y) = ∑_g E_g Y E_g` be the least expectation of the side, in Kraus form `kraus A.E`.

* `kraus_comp_expect` (the step `The channel Φ ∘ E'): `Φ(E(Y)) = ∑_g W E_g Y E_g W^*`, so the matrices of
  `Φ ∘ E` are the `W E_g`, which span `W 𝒜`.
* `psi_conj`: for the adjoint family `(W E_g)^*`, `Ψ(X) = ∑_g (W E_g W^*) X (W E_g W^*)`, the expectation
  `Φ E Φ^*`.
* `exists_perm` : if the commutant of the range of `Φ E Φ^*` lies in `𝒜`, then `W` permutes the minimal
  projections, `W E_g W^* = E_{π(g)}`; and `π(0) = 0` (`perm_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCommutant

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]
variable (A : SideAlgebra ι r d)

theorem E_mul_E (g h : Fin r) : A.E g * A.E h = if g = h then A.E g else 0 := A.orth g h

/-- **The channel `Φ ∘ E`**: its matrices are the `W E_g`. -/
theorem kraus_comp_expect (B : Set (Matrix ι ι ℂ)) {L : Type} [Fintype L] (G : L → Matrix ι ι ℂ)
    (W : Matrix ι ι ℂ) (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ)
    (Y : Matrix ι ι ℂ) : kraus G (kraus A.E Y) = kraus (fun g => W * A.E g) Y := by
  rw [hform]
  simp only [kraus, Matrix.mul_sum, Matrix.sum_mul, E_herm, conjTranspose_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e : ∀ k : Cls A B, W * Ep A B k * (A.E g * Y * A.E g) * Ep A B k * Wᴴ =
      if (Quotient.mk _ g : Cls A B) = k then W * A.E g * Y * A.E g * Wᴴ else 0 := fun k => by
    have : W * Ep A B k * (A.E g * Y * A.E g) * Ep A B k * Wᴴ =
        W * (Ep A B k * A.E g) * Y * (A.E g * Ep A B k) * Wᴴ := by simp only [Matrix.mul_assoc]
    rw [this, Ep_mul_E, E_mul_Ep]
    split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_ite_eq]
  simp [Matrix.mul_assoc]

variable {W : Matrix ι ι ℂ}

/-- **The expectation `Φ E Φ^*`**, as `Ψ` of the adjoint family. -/
theorem psi_conj (hU : W * Wᴴ = 1) (X : Matrix ι ι ℂ) :
    psi (fun g => (W * A.E g)ᴴ) X = ∑ g, (W * A.E g * Wᴴ) * X * (W * A.E g * Wᴴ) := by
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  simp only [psi, kraus, krausAdj, conjTranspose_conjTranspose, conjTranspose_mul, E_herm, Matrix.mul_sum,
    Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · have : W * A.E g * (A.E g * Wᴴ * X * (W * A.E g)) * (A.E g * Wᴴ) =
        W * (A.E g * A.E g) * Wᴴ * X * W * (A.E g * A.E g) * Wᴴ := by simp only [Matrix.mul_assoc]
    rw [this, E_mul_E, if_pos rfl]
    simp only [Matrix.mul_assoc]
  · intro h _ hh
    have : W * A.E h * (A.E g * Wᴴ * X * (W * A.E g)) * (A.E h * Wᴴ) =
        W * (A.E h * A.E g) * Wᴴ * X * W * A.E g * A.E h * Wᴴ := by simp only [Matrix.mul_assoc]
    rw [this, E_mul_E, if_neg hh]
    simp
  · simp

theorem conjE_mul (hU : W * Wᴴ = 1) (g h : Fin r) :
    (W * A.E g * Wᴴ) * (W * A.E h * Wᴴ) = if g = h then W * A.E g * Wᴴ else 0 := by
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  have : (W * A.E g * Wᴴ) * (W * A.E h * Wᴴ) = W * (A.E g * A.E h) * Wᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, WW, Matrix.one_mul]
  rw [this, E_mul_E]
  split_ifs <;> simp

/-- The conjugates `W E_g W^*` commute with the fixed matrices of `Φ E Φ^*`. -/
theorem conjE_mem_comm (hU : W * Wᴴ = 1) (g : Fin r) :
    W * A.E g * Wᴴ ∈ comm {X | psi (fun g => (W * A.E g)ᴴ) X = X} := by
  intro X hX
  simp only [Set.mem_setOf_eq, psi_conj A hU] at hX
  rw [← hX, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e1 : (W * A.E h * Wᴴ) * X * (W * A.E h * Wᴴ) * (W * A.E g * Wᴴ) =
      (W * A.E h * Wᴴ) * X * ((W * A.E h * Wᴴ) * (W * A.E g * Wᴴ)) := by simp only [Matrix.mul_assoc]
  have e2 : (W * A.E g * Wᴴ) * ((W * A.E h * Wᴴ) * X * (W * A.E h * Wᴴ)) =
      ((W * A.E g * Wᴴ) * (W * A.E h * Wᴴ)) * X * (W * A.E h * Wᴴ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, conjE_mul A hU, conjE_mul A hU]
  by_cases hgh : g = h
  · subst hgh
    simp
  · rw [if_neg (Ne.symm hgh), if_neg hgh]
    simp

theorem E_diag_apply (g : Fin r) (z : ι) : A.E g z z = (r : ℂ)⁻¹ := by
  rw [A.E_eq, if_pos rfl, ← A.v_abs g z, mul_comm]

theorem comb_injective [Nonempty ι] {c c' : Fin r → ℂ} (h : comb A c = comb A c') : c = c' := by
  obtain ⟨z⟩ := ‹Nonempty ι›
  funext g
  have e := congrArg (A.E g * ·) h
  simp only [E_mul_comb] at e
  have := congrFun (congrFun e z) z
  simp only [Matrix.smul_apply, smul_eq_mul, A.E_eq, if_pos rfl, ← A.v_abs g z] at this
  have hr : conj (A.v g z) * A.v g z ≠ 0 := by
    rw [A.v_abs]; exact inv_ne_zero (by exact_mod_cast NeZero.ne r)
  have hr' : A.v g z * conj (A.v g z) ≠ 0 := by rwa [mul_comm]
  exact mul_right_cancel₀ hr' this

/-- **`W` permutes the minimal projections of the algebra of the side**, when the commutant of the range
of `Φ E Φ^*` lies in `𝒜`. -/
theorem exists_perm (hU : W * Wᴴ = 1)
    (hleast : ∀ Y ∈ comm {X | psi (fun g => (W * A.E g)ᴴ) X = X}, ∃ c, Y = comb A c) :
    ∃ π : Equiv.Perm (Fin r), ∀ g, W * A.E g * Wᴴ = A.E (π g) := by
  classical
  by_cases hι : IsEmpty ι
  · exact ⟨Equiv.refl _, fun g => Subsingleton.elim _ _⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨z⟩ := hι
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  choose c hc using fun g => hleast _ (conjE_mem_comm A hU g)
  haveI : Nonempty ι := ⟨z⟩
  have orth : ∀ g h, c g * c h = if g = h then c g else 0 := fun g h => by
    apply comb_injective A
    rw [← comb_mul, ← hc, ← hc, conjE_mul A hU]
    by_cases hgh : g = h
    · subst hgh
      simp only [↓reduceIte]
      exact hc g
    · simp only [hgh, ↓reduceIte]
      simp [comb]
  have nz : ∀ g, ∃ h, c g h ≠ 0 := fun g => by
    by_contra hall
    push_neg at hall
    have : W * A.E g * Wᴴ = 0 := by rw [hc g]; simp [comb, hall]
    have e : Wᴴ * (W * A.E g * Wᴴ) * W = A.E g := by
      simp only [← Matrix.mul_assoc]; rw [WW, Matrix.one_mul, Matrix.mul_assoc, WW, Matrix.mul_one]
    rw [this, Matrix.mul_zero, Matrix.zero_mul] at e
    have := congrFun (congrFun e z) z
    rw [E_diag_apply, Matrix.zero_apply] at this
    exact inv_ne_zero (by exact_mod_cast NeZero.ne r) this.symm
  choose f hf using nz
  have idem : ∀ g h, c g h = 0 ∨ c g h = 1 := fun g h => by
    have := congrFun (orth g g) h
    simp only [↓reduceIte, Pi.mul_apply] at this
    rcases mul_eq_zero.mp (show c g h * (c g h - 1) = 0 by rw [mul_sub, this, mul_one, sub_self]) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (sub_eq_zero.mp h1)
  have one : ∀ g, c g (f g) = 1 := fun g => (idem g (f g)).resolve_left (hf g)
  have zero_of : ∀ g g', g ≠ g' → c g (f g') = 0 := fun g g' hne => by
    have := congrFun (orth g g') (f g')
    simp only [if_neg hne, Pi.mul_apply, one g', mul_one, Pi.zero_apply] at this
    exact this
  have inj : Function.Injective f := fun g g' e => by
    by_contra hne
    have := zero_of g g' hne
    rw [← e, one g] at this
    exact one_ne_zero this
  have bij : Function.Bijective f := (Finite.injective_iff_bijective).mp inj
  refine ⟨Equiv.ofBijective f bij, fun g => ?_⟩
  rw [hc g]
  have : c g = Pi.single (f g) 1 := by
    funext h
    obtain ⟨g', rfl⟩ := bij.2 h
    by_cases e : g = g'
    · subst e; simp [one g]
    · rw [zero_of g g' e, Pi.single_apply, if_neg (fun h' => e (inj h').symm)]
  rw [this]
  simp [comb, Pi.single_apply]

/-- `π(0) = 0`: `W E_0 W^* = E_0` when `W 𝟙 = 𝟙`. -/
theorem perm_zero [Nonempty ι] (hU : W * Wᴴ = 1) (h1 : W *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    {π : Equiv.Perm (Fin r)} (hπ : ∀ g, W * A.E g * Wᴴ = A.E (π g)) : π 0 = 0 := by
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  have h1' : Wᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    conv_lhs => rw [← h1]
    rw [mulVec_mulVec, WW, one_mulVec]
  have e : A.E (π 0) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [← hπ, ← mulVec_mulVec, ← mulVec_mulVec, h1', E_mulVec_one, if_pos rfl, h1]
  by_contra hne
  rw [E_mulVec_one, if_neg hne] at e
  obtain ⟨z⟩ := ‹Nonempty ι›
  exact zero_ne_one (congrFun e z)

end SymPlGH.Paper.StepsCommutant
