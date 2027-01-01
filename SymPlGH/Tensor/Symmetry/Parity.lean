module

public import SymPlGH.Tensor.Symmetry.Twist
public import SymPlGH.Tensor.Symmetry.Semisimple

/-!
# Plus and minus summands

Theorem 13.32: every object gets its orthogonal plus and minus summands by this rule on simples, and all maps
preserve them.

`SymmetricSetting d` collects the hypotheses of Theorem 13.32 on a symmetric linear dagger
category: unitary symmetry, scalar-simple unit, faithful positive row states,
finite-dimensional endomorphisms and ranges of self-adjoint idempotents. A scalar-simple
object is *minus* (`IsMinus`) when its twist `t_X(𝟙)` is negative.

`parity X` is the sum of the projections onto the minus summands of a chosen orthogonal
decomposition of `X` into scalar simples. It is characterized by its action on simples
(`comp_parity_of_simple`): a map from a scalar-simple `Y` is kept if `Y` is minus and
killed otherwise. Hence it is natural (`parity_natural`), a self-adjoint idempotent
(`parity_idem`, `parity_adjoint`), and multiplicative in the graded sense
(`parity_tensor`): `p_{X⊗Y} = p_X ⊗ (1 − p_Y) + (1 − p_X) ⊗ p_Y`, by the product rule
`twist_summand`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The hypotheses of Theorem 13.32 on a symmetric linear dagger category. -/
structure SymmetricSetting [SymmetricCategory C] (d : MonoidalDagger C) where
  unitary : ∀ A B : C, d.adjoint (β_ A B).hom = (β_ A B).inv
  unit : ScalarSimple (𝟙_ C)
  rows : ∀ A : C, d.toComplexDagger.RowState A
  fin : ∀ A : C, FiniteDimensional ℂ (A ⟶ A)
  ranges : HasProjectionRanges d.toComplexDagger

namespace SymmetricSetting

variable [SymmetricCategory C] [RightRigidCategory C] {d : MonoidalDagger C}
  (S : SymmetricSetting d)

/-- A scalar-simple object is *minus* when its twist is negative. -/
def IsMinus (X : C) : Prop := (twist d S.unit X).re < 0

/-- Two scalar-simple objects joined by a nonzero morphism have the same parity. -/
theorem isMinus_iff_of_ne_zero {X Y : C} (hX : ScalarSimple X) (hY : ScalarSimple Y)
    (a : X ⟶ Y) (ha : a ≠ 0) : S.IsMinus X ↔ S.IsMinus Y := by
  unfold IsMinus
  rw [twist_eq_of_ne_zero S.unit S.rows hX hY a ha]

/-- The chosen orthogonal decomposition of an object into scalar simples. -/
def decompLength (X : C) : ℕ :=
  (exists_orthogonalDecomposition S.rows S.fin S.ranges X).choose

/-- A chosen orthogonal decomposition of an object into simple summands. -/
def decomp (X : C) : FiniteDecomposition (simpleLabel C) X (S.decompLength X) :=
  (exists_orthogonalDecomposition S.rows S.fin S.ranges X).choose_spec.choose

/-- Each projection of the decomposition is the adjoint of the corresponding inclusion. -/
theorem decomp_out (X : C) (j : Fin (S.decompLength X)) :
    (S.decomp X).out j = d.adjoint ((S.decomp X).into j) :=
  (exists_orthogonalDecomposition S.rows S.fin S.ranges X).choose_spec.choose_spec j

/-- The projection onto the minus summands. -/
def parity (X : C) : X ⟶ X :=
  ∑ j, if S.IsMinus ((S.decomp X).label j).val then (S.decomp X).out j ≫ (S.decomp X).into j
    else 0

/-- **Characterization on simples**: a map from a scalar-simple object composed with the
parity projection is kept if the source is minus and killed otherwise. -/
theorem comp_parity_of_simple {Y X : C} (hY : ScalarSimple Y) (g : Y ⟶ X) :
    g ≫ S.parity X = if S.IsMinus Y then g else 0 := by
  have total : g = ∑ j, g ≫ (S.decomp X).out j ≫ (S.decomp X).into j := by
    rw [← Preadditive.comp_sum, (S.decomp X).total, Category.comp_id]
  have term : ∀ j, g ≫ (if S.IsMinus ((S.decomp X).label j).val then (S.decomp X).out j ≫ (S.decomp X).into j else 0) =
      if S.IsMinus Y then g ≫ (S.decomp X).out j ≫ (S.decomp X).into j else 0 := by
    intro j
    by_cases z : g ≫ (S.decomp X).out j = 0
    · split_ifs <;> simp [reassoc_of% z]
    · have e := S.isMinus_iff_of_ne_zero hY ((S.decomp X).label j).property _ z
      by_cases m : S.IsMinus Y
      · simp [e.mp m, m]
      · have m' : ¬ S.IsMinus ((S.decomp X).label j).val := fun h => m (e.mpr h)
        simp [m, m']
  unfold parity
  rw [Preadditive.comp_sum]
  simp only [term]
  by_cases m : S.IsMinus Y
  · simp only [m, ite_true]; exact total.symm
  · simp [m]

/-- On a scalar simple object the parity is the identity if the object is odd and zero otherwise. -/
theorem parity_of_simple {Y : C} (hY : ScalarSimple Y) :
    S.parity Y = if S.IsMinus Y then 𝟙 Y else 0 := by
  simpa using S.comp_parity_of_simple hY (𝟙 Y)

/-- Composition through the decomposition. -/
theorem eq_of_comp_into {X Z : C} {f g : X ⟶ Z}
    (h : ∀ j, (S.decomp X).into j ≫ f = (S.decomp X).into j ≫ g) : f = g := by
  have tf : f = ∑ j, (S.decomp X).out j ≫ (S.decomp X).into j ≫ f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, (S.decomp X).total, Category.id_comp]
  have tg : g = ∑ j, (S.decomp X).out j ≫ (S.decomp X).into j ≫ g := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, (S.decomp X).total, Category.id_comp]
  rw [tf, tg]
  simp only [h]

/-- **All maps preserve the plus and minus summands.** -/
theorem parity_natural {X Z : C} (f : X ⟶ Z) : f ≫ S.parity Z = S.parity X ≫ f := by
  apply S.eq_of_comp_into
  intro j
  have hL := ((S.decomp X).label j).property
  rw [← Category.assoc, S.comp_parity_of_simple hL, ← Category.assoc,
    S.comp_parity_of_simple hL]
  split_ifs <;> simp

/-- The parity morphism of an object is idempotent. -/
theorem parity_idem (X : C) : S.parity X ≫ S.parity X = S.parity X := by
  apply S.eq_of_comp_into
  intro j
  have hL := ((S.decomp X).label j).property
  rw [← Category.assoc, S.comp_parity_of_simple hL]
  by_cases m : S.IsMinus ((S.decomp X).label j).val
  · simp only [m, ite_true, S.comp_parity_of_simple hL]
  · simp [m, S.comp_parity_of_simple hL]

/-- The parity morphism of an object is self-adjoint. -/
theorem parity_adjoint (X : C) : d.adjoint (S.parity X) = S.parity X := by
  unfold parity
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [d.adjoint_comp, S.decomp_out, d.adjoint_adjoint]
  · simp

/-- The plus projection. -/
def plus (X : C) : X ⟶ X := 𝟙 X - S.parity X

/-- The even projection is natural. -/
theorem plus_natural {X Z : C} (f : X ⟶ Z) : f ≫ S.plus Z = S.plus X ≫ f := by
  simp [plus, Preadditive.comp_sub, Preadditive.sub_comp, S.parity_natural]

/-- Composing with the plus projection kills morphisms from minus objects and fixes the others. -/
theorem comp_plus_of_simple {Y X : C} (hY : ScalarSimple Y) (g : Y ⟶ X) :
    g ≫ S.plus X = if S.IsMinus Y then 0 else g := by
  rw [plus, Preadditive.comp_sub, S.comp_parity_of_simple hY, Category.comp_id]
  split_ifs <;> simp

/-- For a positive triple product, the first factor is negative exactly when the other two have
    different signs. -/
theorem sign_rule {a b c : ℝ} (h : 0 < a * (b * c)) : a < 0 ↔ ¬ (b < 0 ↔ c < 0) := by
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have hc : c ≠ 0 := by rintro rfl; simp at h
  have h1 : a < 0 ↔ b * c < 0 := by
    constructor
    · intro a0; nlinarith
    · intro bc; nlinarith
  rw [h1, mul_neg_iff]
  constructor
  · rintro (⟨b0, c0⟩ | ⟨b0, c0⟩) hh
    · exact absurd (hh.mpr c0) (not_lt.mpr b0.le)
    · exact absurd (hh.mp b0) (not_lt.mpr c0.le)
  · intro hh
    rcases lt_or_gt_of_ne hb with b0 | b0 <;> rcases lt_or_gt_of_ne hc with c0 | c0
    · exact absurd ⟨fun _ => c0, fun _ => b0⟩ hh
    · exact Or.inr ⟨b0, c0⟩
    · exact Or.inl ⟨b0, c0⟩
    · exact absurd ⟨fun x => absurd x (not_lt.mpr b0.le), fun x => absurd x (not_lt.mpr c0.le)⟩ hh

/-- On a product of two scalar simples, the parity is the identity or zero according to
the product of the signs. -/
theorem parity_tensor_simple {X Y : C} (hX : ScalarSimple X) (hY : ScalarSimple Y) :
    S.parity (X ⊗ Y) = if (S.IsMinus X ↔ S.IsMinus Y) then 0 else 𝟙 (X ⊗ Y) := by
  apply S.eq_of_comp_into
  intro j
  let D := S.decomp (X ⊗ Y)
  have hL := (D.label j).property
  rw [S.comp_parity_of_simple hL]
  obtain ⟨εX, εY, κ, κ0, tZ, sX, sY⟩ := twist_summand S.unitary S.unit S.rows hX hY hL
    (D.into j) (by rw [← S.decomp_out]; exact D.diagonal j)
  have pos : 0 < (twist d S.unit (D.label j).val).re *
      ((twist d S.unit X).re * (twist d S.unit Y).re) := by
    rw [tZ, Complex.ofReal_re]
    have : εX * εY * κ * ((twist d S.unit X).re * (twist d S.unit Y).re) =
        κ * ((εX * (twist d S.unit X).re) * (εY * (twist d S.unit Y).re)) := by ring
    rw [this]
    exact mul_pos κ0 (mul_pos sX sY)
  have key : S.IsMinus (D.label j).val ↔ ¬ (S.IsMinus X ↔ S.IsMinus Y) := by
    unfold IsMinus
    exact sign_rule pos
  by_cases e : (S.IsMinus X ↔ S.IsMinus Y)
  · have : ¬ S.IsMinus (D.label j).val := fun h => key.mp h e
    simp [this, e]
  · have : S.IsMinus (D.label j).val := key.mpr e
    simp [this, e]

/-- Arrows out of a product agree if they agree on products of simple summands. -/
theorem eq_of_comp_into₂ {X Y Z : C} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ i j, ((S.decomp X).into i ⊗ₘ (S.decomp Y).into j) ≫ f =
      ((S.decomp X).into i ⊗ₘ (S.decomp Y).into j) ≫ g) : f = g := by
  have one : 𝟙 (X ⊗ Y) = ∑ i, ∑ j, ((S.decomp X).out i ⊗ₘ (S.decomp Y).out j) ≫
      ((S.decomp X).into i ⊗ₘ (S.decomp Y).into j) := by
    rw [← id_tensorHom_id, ← (S.decomp X).total, ← (S.decomp Y).total, sum_tensor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tensorHom_comp_tensorHom]
  rw [← Category.id_comp f, ← Category.id_comp g, one]
  simp only [Preadditive.sum_comp, Category.assoc, h]

/-- **Graded multiplicativity of the parity** (Theorem 13.32, from the product rule). -/
theorem parity_tensor (X Y : C) :
    S.parity (X ⊗ Y) = S.parity X ⊗ₘ S.plus Y + S.plus X ⊗ₘ S.parity Y := by
  apply S.eq_of_comp_into₂
  intro i j
  have hi := ((S.decomp X).label i).property
  have hj := ((S.decomp Y).label j).property
  rw [S.parity_natural, S.parity_tensor_simple hi hj, Preadditive.comp_add,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, S.comp_parity_of_simple hi,
    S.comp_parity_of_simple hj, S.comp_plus_of_simple hi, S.comp_plus_of_simple hj]
  by_cases mi : S.IsMinus ((S.decomp X).label i).val <;>
    by_cases mj : S.IsMinus ((S.decomp Y).label j).val <;> simp [mi, mj]

/-- The even projection is idempotent. -/
theorem plus_idem (X : C) : S.plus X ≫ S.plus X = S.plus X := by
  simp [plus, Preadditive.comp_sub, Preadditive.sub_comp, S.parity_idem]

/-- The even projection followed by the parity is zero. -/
theorem plus_parity (X : C) : S.plus X ≫ S.parity X = 0 := by
  simp [plus, Preadditive.sub_comp, S.parity_idem]

/-- The parity followed by the even projection is zero. -/
theorem parity_plus (X : C) : S.parity X ≫ S.plus X = 0 := by
  simp [plus, Preadditive.comp_sub, S.parity_idem]

/-- The even projection is self-adjoint. -/
theorem plus_adjoint (X : C) : d.adjoint (S.plus X) = S.plus X := by
  simp [plus, S.parity_adjoint, d.adjoint_id]

/-- The even projection and the parity sum to the identity. -/
theorem plus_add_parity (X : C) : S.plus X + S.parity X = 𝟙 X := by
  simp [plus]

end SymmetricSetting

end SymPlGH.Tensor.Symmetry
