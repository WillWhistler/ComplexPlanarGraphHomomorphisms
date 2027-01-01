module

public import SymPlGH.Tensor.Symmetry.Brauer
public import SymPlGH.Tensor.Symmetry.Changed

/-!
# The loop values are natural numbers

Theorem 13.32: `ptr A_{m+1}=(n-m)A_m` and `tr A_m=∏_{j<m}(n-j)≥0`, the inequality following from
`A_m^*A_m=m! A_m` and the positivity of closure against a cup; for nonintegral `n`, the choice `m=⌊n⌋+2`
contradicts it.

For one letter `a` with loop value `λ`, the permutations of `m` copies of the letter act on the
word (`P`); their alternating sum is `A m`. The partial trace over the top letter (`ptr`) is the
insertion of the last point: a permutation of `m + 1` points is a transposition of the last point
with a point `j` followed by a permutation of `m` points (`decomp`), and the partial trace of the
transposition is `λ` if `j` is the last point and the identity otherwise. Hence
`ptr (A (m + 1)) = (λ - m) • A m` (`ptr_A`) and the full trace of `A m` is `λ(λ-1)⋯(λ-m+1)`
(`tr_A`). The permutations are unitary (`adjoint_P`), so `A m` is self-adjoint with
`A m ≫ A m = m! • A m`, and the trace is a squared norm form (`tr_eq_conj`); hence
`λ(λ-1)⋯(λ-m+1) ≥ 0` for every `m` (`loop_prod_nonneg`) and `λ` is a natural number
(`exists_nat_loop`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Equiv
open scoped ComplexOrder

universe u v w

variable {I : Type w} (a : I × Bool)

/-- The word of `m` copies of one letter. -/
@[reducible] def cw : (m : ℕ) → Wd (I × Bool) m
  | 0 => PUnit.unit
  | m + 1 => (cw m, a)

/-- The constant word reads its letter everywhere. -/
theorem get_cw : ∀ (m : ℕ) (i : Fin m), Wd.get m (cw a m) i = a
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.lastCases with
    | last => exact Wd.get_last m (cw a (m + 1))
    | cast j => rw [Wd.get_castSucc]; exact get_cw m j

/-- Permuting a constant word gives the same word. -/
theorem tgt_cw (m : ℕ) (σ : Perm (Fin m)) : Wd.tgt m (cw a m) σ = cw a m :=
  Wd.tgt_eq_of_preserves m _ σ fun i => by rw [get_cw, get_cw]

/-! ## Permutations of points -/

/-- A permutation fixing the last element is the extension of its restriction. -/
theorem extPerm_restPerm_of {m : ℕ} (τ : Perm (Fin (m + 1))) (h : τ (Fin.last m) = Fin.last m) :
    extPerm (restPerm τ) = τ := by
  refine Equiv.ext fun x => ?_
  induction x using Fin.lastCases with
  | last => rw [extPerm_last, h]
  | cast j =>
    rw [extPerm_castSucc, ← succAbove_restPerm]
    have ht : topImage τ = Fin.last m := h
    rw [ht, Fin.succAbove_last]

/-- **Inserting the last point**: a permutation of `m + 1` points is a transposition of the last
point followed by a permutation of the other `m`. -/
def decomp (m : ℕ) : Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) where
  toFun p := Equiv.swap p.1 (Fin.last m) * extPerm p.2
  invFun σ := (σ (Fin.last m), restPerm (Equiv.swap (σ (Fin.last m)) (Fin.last m) * σ))
  left_inv p := by
    obtain ⟨j, ρ⟩ := p
    have hj : (Equiv.swap j (Fin.last m) * extPerm ρ) (Fin.last m) = j := by
      rw [Perm.mul_apply, extPerm_last, swap_apply_right]
    simp only [hj, swap_mul_self_mul, restPerm_extPerm]
  right_inv σ := by
    simp only
    rw [extPerm_restPerm_of _ (by rw [Perm.mul_apply, swap_apply_left]), swap_mul_self_mul]

/-- Extending a permutation keeps its sign. -/
theorem sign_extPerm {m : ℕ} (ρ : Perm (Fin m)) : Perm.sign (extPerm ρ) = Perm.sign ρ := by
  classical
  unfold extPerm Perm.viaEmbedding
  convert Perm.sign_extendDomain ρ _

/-- The sign of a decomposed permutation is the sign of the part times a sign for the moved last
    point. -/
theorem sign_decomp {m : ℕ} (j : Fin (m + 1)) (ρ : Perm (Fin m)) :
    Perm.sign (decomp m (j, ρ)) = (if j = Fin.last m then 1 else -1) * Perm.sign ρ := by
  change Perm.sign (Equiv.swap j (Fin.last m) * extPerm ρ) = _
  rw [Perm.sign_mul, sign_extPerm]
  split_ifs with h
  · rw [h, swap_self, Perm.sign_refl]
  · rw [Perm.sign_swap h]

/-- The square of an integer unit is one. -/
theorem units_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The extension of an inverse permutation is the inverse of the extension. -/
theorem extPerm_inv {m : ℕ} (ρ : Perm (Fin m)) : (extPerm ρ)⁻¹ = extPerm ρ⁻¹ := by
  exact inv_eq_of_mul_eq_one_right (by rw [← extPerm_mul, mul_inv_cancel, extPerm_one])

/-- A transposition with the last point is the top transposition conjugated. -/
theorem swap_last_eq {m : ℕ} (j : Fin (m + 1)) :
    Equiv.swap (Fin.castSucc j) (Fin.last (m + 1)) =
      extPerm (Equiv.swap j (Fin.last m)) * topSwap * extPerm (Equiv.swap j (Fin.last m))⁻¹ := by
  rw [topSwap, ← extPerm_inv, ← Equiv.swap_apply_apply, extPerm_castSucc, extPerm_last, Equiv.swap_apply_right]

/-! ## The action on copies of one letter -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} (D : ExchangedDuals V)

/-- A permutation acting on `m` copies of the letter. -/
def P (m : ℕ) (σ : Perm (Fin m)) : word V m (cw a m) ⟶ word V m (cw a m) :=
  permMor D.S m (cw a m) σ ≫ castW V (tgt_cw a m σ)

/-- The permutation representation reverses products: the morphism of `σ * τ` is that of `τ`
    followed by that of `σ`. -/
theorem P_mul (m : ℕ) (σ τ : Perm (Fin m)) : P a D m (σ * τ) = P a D m τ ≫ P a D m σ := by
  simp only [P]
  rw [permMor_mul, permMor_congr_word D.S (tgt_cw a m τ) σ]
  simp only [Category.assoc, castW_trans, castW_trans_assoc]

/-- The identity permutation gives the identity morphism. -/
theorem P_one (m : ℕ) : P a D m 1 = 𝟙 _ := by
  simp only [P]
  rw [permMor_one, castW_trans, castW_self]

/-- Extending a permutation whiskers its morphism. -/
theorem p_ext (m : ℕ) (ρ : Perm (Fin m)) : P a D (m + 1) (extPerm ρ) = P a D m ρ ▷ V a := by
  simp only [P]
  rw [permMor_extPerm, comp_whiskerRight, castW_whiskerRight, Category.assoc, castW_trans]

/-- The top swap gives the swap morphism. -/
theorem p_topSwap (m : ℕ) : P a D (m + 2) topSwap = swap D.S (word V m (cw a m)) a a := by
  simp only [P]
  rw [permMor_topSwap, Category.assoc, castW_trans, castW_self, Category.comp_id]

/-- The alternating sum of the permutations of `m` copies of the letter. -/
def A (m : ℕ) : word V m (cw a m) ⟶ word V m (cw a m) :=
  ∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : ℂ) • P a D m σ

/-! ## The partial trace over the top letter -/

/-- The partial trace over the top letter, closed by the cup and the crossed cap. -/
def ptr {Q R : C} (f : Q ⊗ V a ⟶ R ⊗ V a) : Q ⟶ R :=
  D.cupT Q a ≫ (f ▷ V (bar a)) ≫ D.capXT R a

/-- The partial trace is additive. -/
theorem ptr_add {Q R : C} (f g : Q ⊗ V a ⟶ R ⊗ V a) :
    ptr a D (f + g) = ptr a D f + ptr a D g := by
  simp [ptr, MonoidalPreadditive.add_whiskerRight]

/-- The partial trace is linear in scalars. -/
theorem ptr_smul {Q R : C} (c : ℂ) (f : Q ⊗ V a ⟶ R ⊗ V a) :
    ptr a D (c • f) = c • ptr a D f := by
  simp [ptr]

/-- The partial trace as a linear map. -/
def ptrLin (Q R : C) : (Q ⊗ V a ⟶ R ⊗ V a) →ₗ[ℂ] (Q ⟶ R) where
  toFun := ptr a D
  map_add' := ptr_add a D
  map_smul' := ptr_smul a D

/-- The partial trace of a whiskered morphism is the loop scalar times it. -/
theorem ptr_whisker {Q R : C} (g : Q ⟶ R) : ptr a D (g ▷ V a) = D.loop a.1 • g := by
  simp only [ptr]
  rw [← Category.assoc, ← D.cupT_natural, Category.assoc, D.cupT_capXT, Linear.comp_smul,
    Category.comp_id]

/-- The partial trace commutes with precomposition by a whiskered morphism. -/
theorem ptr_pre {Q Q' R : C} (g : Q' ⟶ Q) (f : Q ⊗ V a ⟶ R ⊗ V a) :
    ptr a D ((g ▷ V a) ≫ f) = g ≫ ptr a D f := by
  simp only [ptr, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (D.cupT Q' a), ← D.cupT_natural, Category.assoc]

/-- The partial trace commutes with postcomposition by a whiskered morphism. -/
theorem ptr_post {Q R R' : C} (f : Q ⊗ V a ⟶ R ⊗ V a) (h : R ⟶ R') :
    ptr a D (f ≫ (h ▷ V a)) = ptr a D f ≫ h := by
  simp only [ptr, comp_whiskerRight, Category.assoc]
  rw [D.capXT_natural]

/-- The partial trace of the swap is the identity. -/
theorem ptr_swap (Q : C) : ptr a D (swap D.S Q a a) = 𝟙 (Q ⊗ V a) :=
  D.snake_one Q a

/-- **The partial trace of an inserted point**: `λ` if the last point is fixed, the identity
otherwise. -/
theorem ptr_P_decomp (m : ℕ) (j : Fin (m + 1)) (ρ : Perm (Fin m)) :
    ptr a D (P a D (m + 1) (decomp m (j, ρ))) =
      if j = Fin.last m then D.loop a.1 • P a D m ρ else P a D m ρ := by
  change ptr a D (P a D (m + 1) (Equiv.swap j (Fin.last m) * extPerm ρ)) = _
  rw [P_mul, p_ext, ptr_pre]
  split_ifs with h
  · subst h
    rw [swap_self, ← Perm.one_def, P_one, ← id_whiskerRight, ptr_whisker, Linear.comp_smul,
      Category.comp_id]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := j.isLt; have : j ≠ Fin.last m := h; omega⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr h
    rw [swap_last_eq, P_mul, P_mul, p_topSwap, p_ext, p_ext, ptr_pre, ptr_post, ptr_swap,
      Category.id_comp, ← P_mul, mul_inv_cancel, P_one, Category.comp_id]

/-- **The insertion recursion**: `ptr (A (m + 1)) = (λ - m) • A m`. -/
theorem ptr_A (m : ℕ) : ptr a D (A a D (m + 1)) = (D.loop a.1 - m) • A a D m := by
  have e : A a D (m + 1) = ∑ p : Fin (m + 1) × Perm (Fin m),
      ((Perm.sign (decomp m p) : ℤ) : ℂ) • P a D (m + 1) (decomp m p) :=
    (Equiv.sum_comp (decomp m) _).symm
  change ptrLin a D _ _ (A a D (m + 1)) = _
  rw [e, map_sum]
  simp only [map_smul]
  change ∑ p : Fin (m + 1) × Perm (Fin m),
      ((Perm.sign (decomp m p) : ℤ) : ℂ) • ptr a D (P a D (m + 1) (decomp m p)) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [ptr_P_decomp, sign_decomp, Fin.castSucc_ne_last, ite_false, ite_true, one_mul,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Units.val_mul, Int.cast_mul,
    neg_mul, neg_smul, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_smul]
  simp only [A, sub_smul, Finset.smul_sum, smul_smul]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← sub_smul]
  congr 1
  ring

/-! ## The full trace -/

/-- The trace of an endomorphism of `m` copies of the letter: the partial traces over all
letters. -/
def tr : (m : ℕ) → (word V m (cw a m) ⟶ word V m (cw a m)) → (𝟙_ C ⟶ 𝟙_ C)
  | 0, f => f
  | m + 1, f => tr m (ptr a D f)

/-- The trace is linear in scalars. -/
theorem tr_smul : ∀ (m : ℕ) (c : ℂ) (f : word V m (cw a m) ⟶ word V m (cw a m)),
    tr a D m (c • f) = c • tr a D m f
  | 0, _, _ => rfl
  | m + 1, c, f => by
    change tr a D m (ptr a D (c • f)) = c • tr a D m (ptr a D f)
    rw [ptr_smul, tr_smul m]

/-- The antisymmetrizer of the empty word is the identity. -/
theorem A_zero : A a D 0 = 𝟙 _ := by
  rw [A, Fintype.sum_eq_single 1 (fun σ h => absurd (Subsingleton.elim σ 1) h), Perm.sign_one,
    Units.val_one, Int.cast_one, one_smul, P_one]

/-- **The trace of the alternating sum** is `λ(λ-1)⋯(λ-m+1)`. -/
theorem tr_A : ∀ m : ℕ,
    tr a D m (A a D m) = (∏ j ∈ Finset.range m, (D.loop a.1 - j)) • 𝟙 _
  | 0 => by rw [Finset.prod_range_zero, one_smul, A_zero]; rfl
  | m + 1 => by
    change tr a D m (ptr a D (A a D (m + 1))) = _
    rw [ptr_A, tr_smul, tr_A m, smul_smul, Finset.prod_range_succ, mul_comm]

/-! ## Unitarity of the permutations -/

section Dagger

variable (d : MonoidalDagger C)

/-- A unitary arrow for the adjoint `d`. -/
def IsUni {X Y : C} (f : X ⟶ Y) : Prop := f ≫ d.adjoint f = 𝟙 X ∧ d.adjoint f ≫ f = 𝟙 Y

variable {d}

/-- The composite of two unitaries is unitary. -/
theorem IsUni.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUni d f) (hg : IsUni d g) :
    IsUni d (f ≫ g) := by
  constructor
  · rw [d.adjoint_comp, Category.assoc, ← Category.assoc g, hg.1, Category.id_comp, hf.1]
  · rw [d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint f), hf.2, Category.id_comp,
      hg.2]

/-- Whiskering a unitary on the right gives a unitary. -/
theorem IsUni.whiskerRight {X Y : C} {f : X ⟶ Y} (hf : IsUni d f) (Z : C) :
    IsUni d (f ▷ Z) := by
  constructor
  · rw [d.adjoint_whiskerRight, ← comp_whiskerRight, hf.1, id_whiskerRight]
  · rw [d.adjoint_whiskerRight, ← comp_whiskerRight, hf.2, id_whiskerRight]

/-- Whiskering a unitary on the left gives a unitary. -/
theorem IsUni.whiskerLeft {X Y : C} {f : X ⟶ Y} (hf : IsUni d f) (Z : C) :
    IsUni d (Z ◁ f) := by
  constructor
  · rw [d.adjoint_whiskerLeft, ← whiskerLeft_comp, hf.1, whiskerLeft_id]
  · rw [d.adjoint_whiskerLeft, ← whiskerLeft_comp, hf.2, whiskerLeft_id]

/-- Identities are unitary. -/
theorem isUni_id (X : C) : IsUni d (𝟙 X) := by
  constructor <;> rw [d.adjoint_id, Category.id_comp]

/-- Equalities of objects give unitaries. -/
theorem isUni_eqToHom {X Y : C} (h : X = Y) : IsUni d (eqToHom h) := by
  subst h; exact isUni_id _

/-- Associators are unitary. -/
theorem isUni_assoc (X Y Z : C) : IsUni d (α_ X Y Z).hom := by
  constructor <;> simp [d.adjoint_associator]

/-- Inverse associators are unitary. -/
theorem isUni_assoc_inv (X Y Z : C) : IsUni d (α_ X Y Z).inv := by
  have h : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  constructor <;> simp [h]

variable (hβ : ∀ x y : I × Bool, d.adjoint (β_ (V x) (V y)).hom = (β_ (V y) (V x)).hom)
include hβ

/-- Swaps are unitary. -/
theorem isUni_swap (Q : C) (x y : I × Bool) : IsUni d (swap D.S Q x y) := by
  have hb : IsUni d (β_ (V x) (V y)).hom := by
    constructor
    · rw [hβ, SymmetricCategory.symmetry]
    · rw [hβ, SymmetricCategory.symmetry]
  have h := ((isUni_assoc Q (V x) (V y)).comp (hb.whiskerLeft Q)).comp (isUni_assoc_inv Q (V y) (V x))
  rw [Category.assoc] at h
  exact h

/-- Top insertions are unitary. -/
theorem isUni_insertTop : ∀ (k n : ℕ) (w : Wd (I × Bool) n) (x : I × Bool),
    IsUni d (insertTop D.S n k w x)
  | 0, _, _, _ => isUni_id _
  | _ + 1, 0, _, _ => isUni_id _
  | k + 1, n + 1, w, x => (isUni_swap D hβ _ _ _).comp ((isUni_insertTop k n w.1 x).whiskerRight _)

/-- Permutation morphisms are unitary. -/
theorem isUni_permMor : ∀ (n : ℕ) (w : Wd (I × Bool) n) (σ : Perm (Fin n)),
    IsUni d (permMor D.S n w σ)
  | 0, _, _ => isUni_id _
  | n + 1, w, σ => ((isUni_permMor n w.1 (restPerm σ)).whiskerRight _).comp
      (isUni_insertTop D hβ _ _ _ _)

/-- **The adjoint of a permutation is the inverse permutation.** -/
theorem adjoint_P (m : ℕ) (σ : Perm (Fin m)) : d.adjoint (P a D m σ) = P a D m σ⁻¹ := by
  have hu : IsUni d (P a D m σ) := (isUni_permMor D hβ m _ σ).comp (isUni_eqToHom _)
  have hinv : P a D m σ ≫ P a D m σ⁻¹ = 𝟙 _ := by rw [← P_mul, inv_mul_cancel, P_one]
  calc d.adjoint (P a D m σ) = (d.adjoint (P a D m σ) ≫ P a D m σ) ≫ P a D m σ⁻¹ := by
        rw [Category.assoc, hinv, Category.comp_id]
    _ = _ := by rw [hu.2, Category.id_comp]

/-- The antisymmetrizer is self-adjoint. -/
theorem adjoint_A (m : ℕ) : d.adjoint (A a D m) = A a D m := by
  rw [A, map_sum]
  simp only [map_smulₛₗ, adjoint_P a D hβ, map_intCast]
  exact Fintype.sum_equiv (Equiv.inv (Perm (Fin m))) _ _ (fun σ => by simp [Perm.sign_inv])

omit hβ in
/-- The antisymmetrizer satisfies `A ≫ A = m! • A`. -/
theorem a_mul_self (m : ℕ) : A a D m ≫ A a D m = (m.factorial : ℂ) • A a D m := by
  have inner : ∀ σ : Perm (Fin m), P a D m σ ≫ A a D m = ((Perm.sign σ : ℤ) : ℂ) • A a D m := by
    intro σ
    rw [A, Preadditive.comp_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => ?_)
    rw [Linear.comp_smul, Equiv.coe_mulRight, P_mul, smul_smul, Perm.sign_mul, Units.val_mul,
      Int.cast_mul, mul_comm (((Perm.sign τ : ℤ) : ℂ)), ← mul_assoc, units_cast_mul_self, one_mul]
  have e : A a D m ≫ A a D m =
      (∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : ℂ) • P a D m σ) ≫ A a D m := rfl
  rw [e, Preadditive.sum_comp]
  simp only [Linear.smul_comp, inner, smul_smul, units_cast_mul_self, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

omit hβ in
/-- The adjoint of a cup at a word is the exchanged cap. -/
theorem adjoint_cupT (hc : d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a) (Q : C) :
    d.adjoint (D.cupT Q a) = D.capXT Q a := by
  have hr : d.adjoint (ρ_ Q).inv = (ρ_ Q).hom := by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have ha : d.adjoint (α_ Q (V a) (V (bar a))).inv = (α_ Q (V a) (V (bar a))).hom := by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  simp only [ExchangedDuals.cupT, ExchangedDuals.capXT, ExchangedDuals.capX, d.adjoint_comp,
    hr, ha, d.adjoint_whiskerLeft, hc, Category.assoc]

omit hβ in
/-- **The trace is a squared norm form**: `tr k = K ≫ (k ▷ Z) ≫ K†`. -/
theorem tr_eq_conj (hc : d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a) :
    ∀ m : ℕ, ∃ (Z : C) (K : 𝟙_ C ⟶ word V m (cw a m) ⊗ Z),
      ∀ k, tr a D m k = K ≫ (k ▷ Z) ≫ d.adjoint K
  | 0 => ⟨𝟙_ C, (ρ_ _).inv, fun k => by
      have hr : d.adjoint (ρ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).hom := by
        rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
      change k = _
      rw [hr, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]⟩
  | m + 1 => by
    obtain ⟨Z, K, hK⟩ := tr_eq_conj hc m
    refine ⟨V (bar a) ⊗ Z, K ≫ (D.cupT _ a ▷ Z) ≫ (α_ _ _ _).hom, fun k => ?_⟩
    change tr a D m (ptr a D k) = _
    rw [hK, ptr, ← adjoint_cupT a D hc]
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_associator, comp_whiskerRight,
      Category.assoc]
    rw [← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]

variable (hc : d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a)
  (hpos : ∀ {Z : C} (t : 𝟙_ C ⟶ Z) (c : ℂ), t ≫ d.adjoint t = c • 𝟙 _ → 0 ≤ c)
include hc hpos

/-- **Positivity of the alternating sums**: `λ(λ-1)⋯(λ-m+1) ≥ 0`. -/
theorem loop_prod_nonneg (m : ℕ) : 0 ≤ ∏ j ∈ Finset.range m, (D.loop a.1 - j) := by
  obtain ⟨Z, K, hK⟩ := tr_eq_conj a D hc m
  set q := ∏ j ∈ Finset.range m, (D.loop a.1 - j)
  have h1 : tr a D m (A a D m ≫ A a D m) = ((m.factorial : ℂ) * q) • 𝟙 _ := by
    rw [a_mul_self, tr_smul, tr_A, smul_smul]
  have h2 : tr a D m (A a D m ≫ A a D m) =
      (K ≫ (A a D m ▷ Z)) ≫ d.adjoint (K ≫ (A a D m ▷ Z)) := by
    have e : tr a D m (A a D m ≫ A a D m) = tr a D m (A a D m ≫ d.adjoint (A a D m)) := by
      rw [adjoint_A a D hβ m]
    rw [e, hK, d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
  have h3 := hpos _ _ (h2.symm.trans h1)
  have hf : (0 : ℂ) < (m.factorial : ℂ) := by exact_mod_cast Nat.factorial_pos m
  have hq : q = ((m.factorial : ℂ))⁻¹ * ((m.factorial : ℂ) * q) := by
    rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]
  rw [hq]
  exact mul_nonneg (inv_nonneg.mpr hf.le) h3

end Dagger

/-- A complex number all of whose descending products `x(x-1)⋯(x-m+1)` are nonnegative is a natural
number. -/
theorem exists_nat_of_prod_nonneg (x : ℂ)
    (h : ∀ m : ℕ, 0 ≤ ∏ j ∈ Finset.range m, (x - j)) : ∃ k : ℕ, x = k := by
  have h1 := h 1
  rw [Finset.prod_range_one, Nat.cast_zero, sub_zero] at h1
  obtain ⟨hre, him⟩ := Complex.le_def.mp h1
  set r := x.re
  have hx : x = (r : ℂ) := Complex.ext (by simp [r]) (by simp [← him])
  refine ⟨⌊r⌋₊, ?_⟩
  by_contra hne
  have hr0 : (0 : ℝ) ≤ r := by simpa using hre
  have hlt : (⌊r⌋₊ : ℝ) < r := by
    rcases (Nat.floor_le hr0).lt_or_eq with hl | he
    · exact hl
    · exact absurd (hx.trans ((congrArg Complex.ofReal he.symm).trans (Complex.ofReal_natCast _))) hne
  have hup : r < ⌊r⌋₊ + 1 := Nat.lt_floor_add_one r
  have hm := h (⌊r⌋₊ + 2)
  rw [hx] at hm
  have e : ∏ j ∈ Finset.range (⌊r⌋₊ + 2), ((r : ℂ) - j) =
      ((∏ j ∈ Finset.range (⌊r⌋₊ + 2), (r - j) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.zero_le_real, Finset.prod_range_succ] at hm
  have hpos : 0 < ∏ j ∈ Finset.range (⌊r⌋₊ + 1), (r - j) := by
    apply Finset.prod_pos
    intro j hj
    have : (j : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    linarith
  have hneg : r - ((⌊r⌋₊ + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
  linarith [mul_neg_of_pos_of_neg hpos hneg]

/-- **The loop value of a letter is a natural number** (Theorem 13.32, by positivity of the alternating
sums), when states have nonnegative squared norms. -/
theorem exists_nat_loop (d : MonoidalDagger C)
    (hβ : ∀ x y : I × Bool, d.adjoint (β_ (V x) (V y)).hom = (β_ (V y) (V x)).hom)
    (hc : d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a)
    (hpos : ∀ {Z : C} (t : 𝟙_ C ⟶ Z) (c : ℂ), t ≫ d.adjoint t = c • 𝟙 _ → 0 ≤ c) :
    ∃ k : ℕ, D.loop a.1 = k :=
  exists_nat_of_prod_nonneg _ (loop_prod_nonneg a D hβ hc hpos)


end SymPlGH.Tensor.Symmetry
