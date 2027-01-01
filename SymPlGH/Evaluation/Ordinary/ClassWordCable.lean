module

public import SymPlGH.Evaluation.Ordinary.ClassStateCodePass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The neutral passage of a state on any word

Lemma 17.7, for a state on an arbitrary word of strands.
The strand passes a word `Z` by the cabled four-cycle `c = c_(A, Z)`. Five laws of `c` are all that
5.2 uses (`CableLaws`): unitarity, the two unit flips of the strand (`anchorIn`, `anchorOut`), the
passage of the unit of the word (`sum_out`) and the conjugation symmetry
`conj c((a, x), (e, i)) = c((i, x), (e, a))` (`symm`), which exchanges the word indices of input
and output. The cable over every word satisfies them (`wordCable_laws`), by induction from the
four-cycle (`four_rev`, `four_conj_rot`, the sums of the four-cycle).

For a unit state `t` of `Z`, `W = c (1 ⊗ t)` is an isometry with `Σ_z W_z W_z* = I` (by `symm` and
`c c* = 1`, `cableW_unital`), `W_z η = t_z η` in both directions and `Σ_z W_z = (Σ t) I`. Its
channel (`cableChannel`) is unital in both directions, fixes `η η*` in both directions, and has the
identity among its Kraus operators when `Σ t ≠ 0`. If the blocks `W_z` lie in a commutative
transpose-closed code, the cabled passage of the code pair sends `vec X ⊗ t` to `t ⊗ vec X`
(`cable_passes_vec`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Abstract

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The laws of a cabled passage of the strand past a word** used by Lemma 17.3. -/
structure CableLaws (c : Y × Fin n → Fin n × Y → ℂ) : Prop where
  unitary : (Matrix.of c)ᴴ * Matrix.of c = 1
  anchorIn : ∀ y e' x, ∑ e, c (y, e') (e, x) = if y = x then 1 else 0
  anchorOut : ∀ y e x, ∑ e', c (y, e') (e, x) = if y = x then 1 else 0
  sum_out : ∀ e' e x, ∑ y, c (y, e') (e, x) = if e' = e then 1 else 0
  symm : ∀ a x e i, star (c (a, x) (e, i)) = c (i, x) (e, a)

variable (c : Y × Fin n → Fin n × Y → ℂ)

/-- The passage of a state `t` of the word: `W x = c (x ⊗ t)`. -/
def cableW (t : Y → ℂ) : Matrix (Y × Fin n) (Fin n) ℂ := fun o e => ∑ x, c o (e, x) * t x

/-- The Kraus family of the passage of a state: `adjacentKraus (cableKraus c t) z = W_z`. -/
def cableKraus (t : Y → ℂ) : Matrix (Fin n × Fin n) Y ℂ := fun p a => cableW c t (a, p.2) p.1

/-- The block `W_z` of the passage of a state, as an operator on the strand. -/
def cableBlock (t : Y → ℂ) (z : Y) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => cableW c t (z, i) j

/-- **The channel of the passage of a state**: `Φ(X) = Σ_z W_z X W_z*`. -/
def cableChannel (t : Y → ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  normalizedGramChannel (cableKraus c t) 1

/-- The Kraus operators of the cable channel have entries given by the cable passage `cableW`. -/
theorem cableKraus_apply (t : Y → ℂ) (a : Y) (i j : Fin n) :
    adjacentKraus (cableKraus c t) a i j = cableW c t (a, i) j := rfl

/-- The Kraus operators of the cable channel are the cable blocks. -/
theorem cableKraus_eq_block (t : Y → ℂ) (a : Y) :
    adjacentKraus (cableKraus c t) a = cableBlock c t a := rfl

variable {c} (h : CableLaws c)
include h

/-- A cable satisfying the cable laws is a coisometry. -/
theorem CableLaws.coisometry : Matrix.of c * (Matrix.of c)ᴴ = 1 :=
  (mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp h.unitary

/-- `W` is an isometry. -/
theorem cableW_isometry {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) (e₁ e₂ : Fin n) :
    ∑ o, star (cableW c t o e₁) * cableW c t o e₂ = if e₁ = e₂ then 1 else 0 := by
  have e3 : ∀ x x', ∑ o, star (c o (e₁, x)) * c o (e₂, x') =
      if e₁ = e₂ ∧ x = x' then 1 else 0 := fun x x' => by
    have := congrFun (congrFun h.unitary (e₁, x)) (e₂, x')
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      Matrix.of_apply] using this
  calc ∑ o, star (cableW c t o e₁) * cableW c t o e₂
      = ∑ o, ∑ x, ∑ x', (star (c o (e₁, x)) * c o (e₂, x')) * (star (t x) * t x') := by
        refine Finset.sum_congr rfl fun o _ => ?_
        simp only [cableW, star_sum, star_mul', Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        ring
    _ = ∑ x, ∑ x', (∑ o, star (c o (e₁, x)) * c o (e₂, x')) * (star (t x) * t x') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_mul]
    _ = _ := by
        simp only [e3, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        split_ifs
        · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact ht
        · simp

/-- `Σ_z W_z W_z* = I`. -/
theorem cableW_unital {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) (e' e'' : Fin n) :
    ∑ y, ∑ e, cableW c t (y, e') e * star (cableW c t (y, e'') e) = if e' = e'' then 1 else 0 := by
  have inner : ∀ x x', ∑ y, ∑ e, c (y, e') (e, x) * star (c (y, e'') (e, x')) =
      if x' = x ∧ e'' = e' then 1 else 0 := by
    intro x x'
    have := congrFun (congrFun h.coisometry (x', e'')) (x, e')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq, Matrix.of_apply] at this
    rw [← this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← h.symm x e' e y, ← h.symm y e'' e x', mul_comm]
  calc ∑ y, ∑ e, cableW c t (y, e') e * star (cableW c t (y, e'') e)
      = ∑ y, ∑ e, ∑ x, ∑ x', (c (y, e') (e, x) * star (c (y, e'') (e, x'))) * (t x * star (t x')) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => ?_
        simp only [cableW, star_sum, star_mul', Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        ring
    _ = ∑ x, ∑ x', (∑ y, ∑ e, c (y, e') (e, x) * star (c (y, e'') (e, x'))) * (t x * star (t x')) := by
        calc _ = ∑ y, ∑ x, ∑ e, ∑ x', (c (y, e') (e, x) * star (c (y, e'') (e, x'))) *
                (t x * star (t x')) := Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ y, ∑ x, ∑ x', ∑ e, (c (y, e') (e, x) * star (c (y, e'') (e, x'))) *
                (t x * star (t x')) :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ x, ∑ y, ∑ x', ∑ e, (c (y, e') (e, x) * star (c (y, e'') (e, x'))) *
                (t x * star (t x')) := Finset.sum_comm
          _ = ∑ x, ∑ x', ∑ y, ∑ e, (c (y, e') (e, x) * star (c (y, e'') (e, x'))) *
                (t x * star (t x')) := Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = _ := by simp only [Finset.sum_mul]
    _ = _ := by
        simp only [inner, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        by_cases hee : e'' = e'
        · subst hee
          simp only [ite_true]
          rw [← ht]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        · simp [hee, Ne.symm hee]

/-- **The unit flip through the cable**: `W_z η = t_z η`. -/
theorem cableW_anchor (t : Y → ℂ) (y : Y) (e' : Fin n) : ∑ e, cableW c t (y, e') e = t y := by
  simp only [cableW]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h.anchorIn, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The unit flip at the output: `Σ_i W((z, i), j) = t_z`. -/
theorem cableW_anchor_out (t : Y → ℂ) (y : Y) (e : Fin n) : ∑ e', cableW c t (y, e') e = t y := by
  simp only [cableW]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h.anchorOut, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The passage of the unit of the word**: `Σ_z W_z = (Σ t) I`. -/
theorem cableW_sum (t : Y → ℂ) (e' e : Fin n) :
    ∑ y, cableW c t (y, e') e = (∑ x, t x) * if e' = e then 1 else 0 := by
  simp only [cableW]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h.sum_out, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

/-- For a unit state, the cable channel fixes the identity. -/
theorem cableChannel_forward {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    cableChannel c t *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  apply normalizedGramChannel_identity _ one_pos
  ext i i'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cableKraus_apply,
    Nat.cast_one, one_smul]
  rw [cableW_unital h ht i i', Matrix.one_apply]

/-- For a unit state, the adjoint of the cable channel fixes the identity. -/
theorem cableChannel_backward {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (cableChannel c t)ᴴ *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  apply normalizedGramChannel_adjoint_identity _ one_pos
  ext j j'
  have hw := cableW_isometry h ht j j'
  simp only [Fintype.sum_prod_type] at hw
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cableKraus_apply,
    Nat.cast_one, one_smul, Matrix.one_apply]
  rw [← hw]

/-- **The channel fixes `η η*`.** -/
theorem cableChannel_uniform {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    cableChannel c t *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hJ : (fun _ : Fin n × Fin n => (1 : ℂ)) =
      entries (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hJ, cableChannel, normalizedGramChannel_kraus]
  funext p
  obtain ⟨i, i'⟩ := p
  simp only [entries, Matrix.of_apply, Nat.cast_one, inv_one, one_smul, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, cableKraus_apply, one_mul]
  have e : ∀ a : Y, ∑ j, cableW c t (a, i) j * ∑ j', star (cableW c t (a, i') j') =
      star (t a) * t a := fun a => by
    rw [← Finset.sum_mul, cableW_anchor h, ← star_sum, cableW_anchor h, mul_comm]
  simp only [e]
  exact ht

/-- **The trace-dual channel fixes `η η*`.** -/
theorem cableChannel_uniform_adj {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (cableChannel c t)ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hJ : (fun _ : Fin n × Fin n => (1 : ℂ)) =
      entries (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hJ, cableChannel, normalizedGramChannel_adjoint, normalizedGramChannel_kraus]
  funext p
  obtain ⟨j, j'⟩ := p
  simp only [entries, Matrix.of_apply, Nat.cast_one, inv_one, one_smul, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, adjacentKraus_adjointAdjacentFactor,
    cableKraus_apply, one_mul, star_star]
  have e : ∀ a : Y, ∑ i, star (cableW c t (a, i) j) * ∑ i', cableW c t (a, i') j' =
      star (t a) * t a := fun a => by
    rw [← Finset.sum_mul, ← star_sum, cableW_anchor_out h, cableW_anchor_out h]
  simp only [e]
  exact ht

/-- **The identity lies in the span of the Kraus operators** when `Σ t ≠ 0`. -/
theorem cableKraus_identity (t : Y → ℂ) (hs : ∑ x, t x ≠ 0) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Submodule.span ℂ (Set.range (adjacentKraus (cableKraus c t))) := by
  have hsum : ∑ a, adjacentKraus (cableKraus c t) a = (∑ x, t x) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, cableKraus_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [cableW_sum h]
  have hmem : (∑ x, t x) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      Submodule.span ℂ (Set.range (adjacentKraus (cableKraus c t))) := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨a, rfl⟩
  have := Submodule.smul_mem _ (∑ x, t x)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-- **The cabled passage of `vec X ⊗ t`** is `t ⊗ vec X`, for `X` in a commutative
transpose-closed code containing the blocks of the passage of `t` Lemma 17.7. -/
theorem cable_passes_vec (C : CodeAtoms (Fin n)) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    {t : Y → ℂ} (hW : ∀ y, cableBlock c t y ∈ C.code)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ C.code) (y : Y) (x₁' x₂' : Fin n) :
    ∑ x₁, ∑ x₂, ∑ y', (∑ y'', c (y, x₁') (x₁, y'') * c (y'', x₂') (x₂, y')) *
        X x₁ x₂ * t y' = t y * X x₁' x₂' := by
  have step1 : ∀ x₁, ∑ x₂, ∑ y', (∑ y'', c (y, x₁') (x₁, y'') *
        c (y'', x₂') (x₂, y')) * X x₁ x₂ * t y' =
      ∑ y'', c (y, x₁') (x₁, y'') * (X * (cableBlock c t y'')ᵀ) x₁ x₂' := by
    intro x₁
    simp only [cableBlock, cableW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    refine Finset.sum_congr rfl fun y'' _ => ?_
    ring
  have comm : ∀ y'', X * (cableBlock c t y'')ᵀ = (cableBlock c t y'')ᵀ * X := fun y'' =>
    code_mul_comm C hX (code_transpose_mem C transpose (hW y''))
  simp only [step1, comm]
  have inner : ∀ z, ∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * cableW c t (y'', z) x₁ =
      if x₁' = z then t y else 0 := by
    intro z
    have e : ∀ x₁ y'', cableW c t (y'', z) x₁ = ∑ y', star (c (y', z) (x₁, y'')) * t y' := by
      intro x₁ y''
      simp only [cableW]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [h.symm]
    simp only [e, Finset.mul_sum]
    have swap : ∀ x₁, ∑ y'', ∑ y', c (y, x₁') (x₁, y'') * (star (c (y', z) (x₁, y'')) * t y') =
        ∑ y', t y' * (∑ y'', c (y, x₁') (x₁, y'') * star (c (y', z) (x₁, y''))) := by
      intro x₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      ring
    simp only [swap]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hc : ∀ y', ∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * star (c (y', z) (x₁, y'')) =
        if y = y' ∧ x₁' = z then 1 else 0 := by
      intro y'
      have h2 := congrFun (congrFun h.coisometry (y, x₁')) (y', z)
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq, Matrix.of_apply] using h2
    simp only [hc, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  calc ∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * ((cableBlock c t y'')ᵀ * X) x₁ x₂'
      = ∑ z, (∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * cableW c t (y'', z) x₁) * X z x₂' := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, cableBlock, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = t y * X x₁' x₂' := by
        simp only [inner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Abstract

section Word

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The cable of the strand past a word on the code alphabet. -/
abbrev wordCable (Z : Word Unit) :=
  cable (codeAlphabet D PK) n (fun ℓ' => codeCross D PK () ℓ') Z

/-- **The cable over every word satisfies the laws of Lemma 17.3.** -/
theorem wordCable_laws : ∀ Z : Word Unit, CableLaws (wordCable D PK Z)
  | .empty => by
    refine ⟨cable_unitary (fun _ => fourCycle_unitary D) .empty, ?_, ?_, ?_, ?_⟩
    · intro y e' x
      change ∑ e : Fin n, (if e' = e then (1 : ℂ) else 0) = _
      simp
    · intro y e x
      change ∑ e' : Fin n, (if e' = e then (1 : ℂ) else 0) = _
      simp
    · intro e' e x
      change ∑ y : Unit, (if e' = e then (1 : ℂ) else 0) = _
      simp
    · intro a x e i
      change star (if x = e then (1 : ℂ) else 0) = if x = e then 1 else 0
      split_ifs <;> simp
  | .letter () => by
    refine ⟨fourCycle_unitary D, ?_, ?_, ?_, ?_⟩
    · intro y e' x
      exact fourCycle_unit_left D y e' x
    · intro y e x
      exact four_sum_out₂ D y e x
    · intro e' e x
      exact four_sum_out D e' e x
    · intro a x e i
      exact (four_conj_rot D a x e i).trans (four_rev D a e x i)
  | .tensor Z₁ Z₂ => by
    have h₁ := wordCable_laws Z₁
    have h₂ := wordCable_laws Z₂
    refine ⟨cable_unitary (fun _ => fourCycle_unitary D) (.tensor Z₁ Z₂), ?_, ?_, ?_, ?_⟩
    · rintro ⟨y₁, y₂⟩ e' ⟨x₁, x₂⟩
      rw [show ∑ e, wordCable D PK (.tensor Z₁ Z₂) ((y₁, y₂), e') (e, (x₁, x₂)) =
          ∑ e, ∑ f, wordCable D PK Z₁ (y₁, f) (e, x₁) * wordCable D PK Z₂ (y₂, e') (f, x₂) from rfl]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h₁.anchorIn, ite_mul, one_mul, zero_mul, Prod.mk.injEq]
      by_cases hy : y₁ = x₁ <;> simp [hy, h₂.anchorIn]
    · rintro ⟨y₁, y₂⟩ e ⟨x₁, x₂⟩
      rw [show ∑ e', wordCable D PK (.tensor Z₁ Z₂) ((y₁, y₂), e') (e, (x₁, x₂)) =
          ∑ e', ∑ f, wordCable D PK Z₁ (y₁, f) (e, x₁) * wordCable D PK Z₂ (y₂, e') (f, x₂) from rfl]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h₂.anchorOut, mul_ite, mul_one, mul_zero, Prod.mk.injEq]
      by_cases hy : y₂ = x₂ <;> simp [hy, h₁.anchorOut]
    · intro e' e ⟨x₁, x₂⟩
      rw [show ∑ y : Index (codeAlphabet D PK).dim (.tensor Z₁ Z₂),
          wordCable D PK (.tensor Z₁ Z₂) (y, e') (e, (x₁, x₂)) =
          ∑ y₁, ∑ y₂, ∑ f, wordCable D PK Z₁ (y₁, f) (e, x₁) * wordCable D PK Z₂ (y₂, e') (f, x₂) from
        Fintype.sum_prod_type _]
      have hh : ∀ y₁, ∑ y₂, ∑ f, wordCable D PK Z₁ (y₁, f) (e, x₁) * wordCable D PK Z₂ (y₂, e') (f, x₂) =
          ∑ f, wordCable D PK Z₁ (y₁, f) (e, x₁) * (if e' = f then 1 else 0) := fun y₁ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.mul_sum, h₂.sum_out]
      simp only [hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact h₁.sum_out e' e x₁
    · rintro ⟨a₁, a₂⟩ x e ⟨i₁, i₂⟩
      change star (∑ f, wordCable D PK Z₁ (a₁, f) (e, i₁) * wordCable D PK Z₂ (a₂, x) (f, i₂)) =
        ∑ f, wordCable D PK Z₁ (i₁, f) (e, a₁) * wordCable D PK Z₂ (i₂, x) (f, a₂)
      rw [star_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [star_mul', h₁.symm, h₂.symm]

end Word

end SymPlGH.Evaluation.Ordinary
