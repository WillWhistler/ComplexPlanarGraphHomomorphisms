module

public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosureAt
public import SymPlGH.Core.ScalarCompComm

/-!
# The Gram of the block states of a range vacuum (Lemma 15.17)

Lemma 15.17 (the block units `p_i` are orthogonal central idempotents of squared norm `d_B`, on one common unit
component), Lemma 15.16 (an individual point moved by an old passage is not such a coefficient).

For states `q_a` of a range vacuum `B` with orthogonal idempotent self-adjoint left multiplications `Q_a = L(q_a)`:

* `RangeCentre.blockState_comp_adjoint`: **orthogonality**, `q_b q_a^* = [a = b] q_a η^*`;
* `RangeCentre.blockState_gram`: with the norms `q_a η^* = n_a o_(c a)` on components,
  `q_b q_a^* = [a = b] n_a o_(c a)`;
  `blockState_norm_ne_zero`: `n_a ≠ 0` for a nonzero state and a faithful positive state on the unit;
  `blockState_norm_conj`: `n_a` is real on a self-adjoint nonzero component;
* `norm_of_minimal`: **on a minimal component** `o` (`o z o ∈ ℂ o` for every `z`), every closed arrow `x y` through
  a state `x` on `o` is a multiple of `o` (the endomorphisms of the unit commute);
* `RangeCentre.blockState_norm_eq_closure`: **the multiplicity**, `q_a η^* = d_B cl_R(Z Q_a)`: the closure of the cut
  centre projection `Z Q_a` is `n_a / d_B` times the component, the number `b_a` of blocks of `Z` under `q_a`;
* `RangeCentre.blockState_rankOne_le`: the rank-one projection `n_a⁻¹ q_a^* q_a` lies under `Z Q_a`;
* `restrict_comp_adjoint`, `restrict_stateLMul`: the Gram of states and the left multiplications are kept by the
  restriction to the range `N` of an isometry `ι` (`ι^* ι = e`), the product `(ι ⊗ ι) m ι^*` and the unit `η ι^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **On a minimal component of the unit, a closed arrow through a state on the component is a multiple of the
component**: `o (x y) o = c o`, and `o (x y) o = x y` as `o x = x` and the endomorphisms of the unit commute. -/
theorem norm_of_minimal {H : C} (o : 𝟙_ C ⟶ 𝟙_ C) (hmin : ∀ z : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, o ≫ z ≫ o = c • o)
    {x : 𝟙_ C ⟶ H} (hox : o ≫ x = x) (y : H ⟶ 𝟙_ C) : ∃ c : ℂ, x ≫ y = c • o := by
  obtain ⟨c, hc⟩ := hmin (x ≫ y)
  refine ⟨c, ?_⟩
  have h1 : o ≫ x ≫ y = x ≫ y := by rw [← Category.assoc, hox]
  have h2 : (x ≫ y) ≫ o = x ≫ y := by rw [SymPlGH.MonoidalUnit.scalar_comp_comm, h1]
  rw [← hc, h2, h1]

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-- The unit followed by the left multiplication by a state in the range of `e` is the state. -/
theorem unit_stateLMul_of_supp {x : 𝟙_ C ⟶ H} (hx : x ≫ B.e = x) : B.unit ≫ stateLMul B.mul x = x := by
  rw [unit_stateLMul, B.mul_unit, hx]

variable {ι : Type} [DecidableEq ι] (q : ι → (𝟙_ C ⟶ H))

/-- **The block states are orthogonal**: `q_b q_a^* = [a = b] q_a η^*`, for states in the range of `e` with
orthogonal idempotent self-adjoint left multiplications. -/
theorem blockState_comp_adjoint (hsupp : ∀ a, q a ≫ B.e = q a)
    (hprod : ∀ a b, q b ≫ stateLMul B.mul (q a) = if a = b then q a else 0)
    (hadj : ∀ a, D.adjoint (stateLMul B.mul (q a)) = stateLMul B.mul (q a)) (a b : ι) :
    q b ≫ D.adjoint (q a) = if a = b then q a ≫ D.adjoint B.unit else 0 := by
  have e : D.adjoint (q a) = stateLMul B.mul (q a) ≫ D.adjoint B.unit := by
    conv_lhs => rw [← B.unit_stateLMul_of_supp (hsupp a)]
    rw [D.adjoint_comp, hadj]
  rw [e, ← Category.assoc, hprod a b]
  split_ifs
  · rfl
  · exact Limits.zero_comp

/-- **The Gram of the block states** (Lemma 15.17, with the norms on components): `q_b q_a^* = [a = b] n_a o_(c a)`. -/
theorem blockState_gram {κ : Type} (hsupp : ∀ a, q a ≫ B.e = q a)
    (hprod : ∀ a b, q b ≫ stateLMul B.mul (q a) = if a = b then q a else 0)
    (hadj : ∀ a, D.adjoint (stateLMul B.mul (q a)) = stateLMul B.mul (q a))
    (o : κ → (𝟙_ C ⟶ 𝟙_ C)) (c : ι → κ) (n : ι → ℂ) (hnorm : ∀ a, q a ≫ D.adjoint B.unit = n a • o (c a))
    (a b : ι) : q b ≫ D.adjoint (q a) = if a = b then n a • o (c a) else 0 := by
  rw [B.blockState_comp_adjoint q hsupp hprod hadj a b]
  split_ifs
  · exact hnorm a
  · rfl

/-- **The norm of a nonzero block state is nonzero**, for a faithful positive state on the unit. -/
theorem blockState_norm_ne_zero {κ : Type} (rows : D.toComplexDagger.RowState (𝟙_ C)) (hsupp : ∀ a, q a ≫ B.e = q a)
    (hprod : ∀ a b, q b ≫ stateLMul B.mul (q a) = if a = b then q a else 0)
    (hadj : ∀ a, D.adjoint (stateLMul B.mul (q a)) = stateLMul B.mul (q a))
    (o : κ → (𝟙_ C ⟶ 𝟙_ C)) (c : ι → κ) (n : ι → ℂ) (hnorm : ∀ a, q a ≫ D.adjoint B.unit = n a • o (c a))
    (a : ι) (hne : q a ≠ 0) : n a ≠ 0 := by
  intro h0
  apply hne
  have hg := B.blockState_gram q hsupp hprod hadj o c n hnorm a a
  rw [ite_eq_left rfl, h0, zero_smul] at hg
  have hf := congrArg rows.functional hg
  rw [map_zero] at hf
  exact rows.faithful H (q a) hf

/-- **The norm of a block state is real** on a self-adjoint nonzero component: `q_a q_a^*` is self-adjoint. -/
theorem blockState_norm_conj {κ : Type} (hsupp : ∀ a, q a ≫ B.e = q a)
    (hprod : ∀ a b, q b ≫ stateLMul B.mul (q a) = if a = b then q a else 0)
    (hadj : ∀ a, D.adjoint (stateLMul B.mul (q a)) = stateLMul B.mul (q a))
    (o : κ → (𝟙_ C ⟶ 𝟙_ C)) (c : ι → κ) (n : ι → ℂ) (hnorm : ∀ a, q a ≫ D.adjoint B.unit = n a • o (c a))
    (a : ι) (hos : D.adjoint (o (c a)) = o (c a)) (hone : o (c a) ≠ 0) : (starRingEnd ℂ) (n a) = n a := by
  have hg := B.blockState_gram q hsupp hprod hadj o c n hnorm a a
  rw [ite_eq_left rfl] at hg
  have hs := congrArg D.adjoint hg
  rw [D.adjoint_comp, D.adjoint_adjoint, hg, map_smulₛₗ, hos] at hs
  have h2 : ((starRingEnd ℂ) (n a) - n a) • o (c a) = 0 := by rw [sub_smul, ← hs, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hone)

/-- **The multiplicity of a block state** (Lemmas 15.17 and 15.16): `q_a η^* = d_B cl_R(Z Q_a)` for the centre
projection `Z` and the cut `Q_a = L(q_a)`, self-adjoint, commuting with `Z` and central for the product on the right
leg. With `q_a η^* = n_a o` the closure of `Z Q_a` is `(n_a / d_B) o`: `n_a = b_a d_B` for the number `b_a` of blocks
of `Z` under `q_a`. -/
theorem blockState_norm_eq_closure {x : 𝟙_ C ⟶ H} (hx : x ≫ B.e = x)
    (hQs : D.adjoint (stateLMul B.mul x) = stateLMul B.mul x)
    (hQZ : stateLMul B.mul x ≫ sepMorW D B.mul B.unit B.self = sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul x)
    (hzr : (H ◁ stateLMul B.mul x) ≫ B.mul = B.mul ≫ stateLMul B.mul x) :
    x ≫ D.adjoint B.unit =
      (B.dB : ℂ) • frobeniusClosureRight D B.mul B.unit (sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul x) := by
  have hQr : stateLMul B.mul x ≫ D.adjoint B.mul = D.adjoint B.mul ≫ (H ◁ stateLMul B.mul x) := by
    have h := congrArg D.adjoint hzr
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, hQs] at h
    exact h.symm
  have h := unitNorm_eq_closureRight B.e_adj B.unit_supp B.dB_pos B.centre_column hQZ hQr
  rwa [← Category.assoc, B.unit_stateLMul_of_supp hx] at h

/-- **The rank-one projection onto a block state lies under the cut centre projection**: for `q Z = q` and
`q Q = q`, `(n⁻¹ q^* q) (Z Q) = n⁻¹ q^* q`. -/
theorem blockState_rankOne_le {x : 𝟙_ C ⟶ H} (hxZ : x ≫ sepMorW D B.mul B.unit B.self = x)
    (hxQ : x ≫ stateLMul B.mul x = x) (n : ℂ) :
    (n⁻¹ • (D.adjoint x ≫ x)) ≫ sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul x = n⁻¹ • (D.adjoint x ≫ x) := by
  rw [Linear.smul_comp, Category.assoc, ← Category.assoc x, hxZ, hxQ]

end RangeCentre

/-! ### Restriction to the range of an isometry -/

section Restrict

variable {D : MonoidalDagger C} {N H : C} (ι : N ⟶ H) {e : H ⟶ H}

/-- **The Gram of states is kept by the restriction**: for `ι ι^* = 1`, `ι^* ι = e` and `x e = x`,
`(x ι^*) (y ι^*)^* = x y^*`. -/
theorem restrict_comp_adjoint (he : D.adjoint ι ≫ ι = e) {x : 𝟙_ C ⟶ H} (hx : x ≫ e = x) (y : 𝟙_ C ⟶ H) :
    (x ≫ D.adjoint ι) ≫ D.adjoint (y ≫ D.adjoint ι) = x ≫ D.adjoint y := by
  rw [D.adjoint_comp, D.adjoint_adjoint, Category.assoc, ← Category.assoc (D.adjoint ι), he, ← Category.assoc, hx]

/-- **The left multiplication of the restricted product**: for the product `(ι ⊗ ι) m ι^*` on `N` and `x e = x`,
`L_N(x ι^*) = ι L(x) ι^*`. -/
theorem restrict_stateLMul (he : D.adjoint ι ≫ ι = e) (m : H ⊗ H ⟶ H) {x : 𝟙_ C ⟶ H} (hx : x ≫ e = x) :
    stateLMul ((ι ⊗ₘ ι) ≫ m ≫ D.adjoint ι) (x ≫ D.adjoint ι) = ι ≫ stateLMul m x ≫ D.adjoint ι := by
  have h1 : ((x ≫ D.adjoint ι) ▷ N) ≫ (ι ⊗ₘ ι) = (x ▷ N) ≫ (H ◁ ι) := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Category.assoc, he,
      hx]
  unfold stateLMul
  rw [← Category.assoc ((x ≫ D.adjoint ι) ▷ N), h1, ← whisker_exchange]
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc]

end Restrict

end SymPlGH.Evaluation.Odd.Structure
