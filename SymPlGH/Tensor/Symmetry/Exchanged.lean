module

public import SymPlGH.Tensor.Symmetry.Changed
public import SymPlGH.Tensor.Symmetry.DirectSum

/-!
# Exchanged cups for the changed symmetry

Theorem 13.32: for this symmetry every simple has exchanged cups, and direct sums of the normalized pairs
along the simple decompositions give exchanged cups on every object.

* The conjugate of a scalar-simple object is scalar-simple (`dual_scalarSimple`) and has the
  same sign (`isMinus_dual`: interchanging the cups carries the sign to the dual).
* On a scalar-simple object the changed symmetry gives `c' r = |ε| s`, and reciprocal
  rescaling by `√|ε|` gives exchanged cups `c' r = s` (`exists_exchanged_simple`).
* With finite biproducts, every object has exchanged cups (`exists_exchanged`): the direct
  sum of the exchanged cups of its simple summands, the conjugate being the right dual,
  decomposed into the conjugates of the summands by the orthogonalized mates of the simple
  decomposition (`exists_exchanged_rightDual`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits SymPlGH.CompactOpening
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The dagger of the morphism induced by an equality of objects is the morphism of the reversed
    equality. -/
theorem adjoint_eqToHom {X Y : C} (h : X = Y) : d.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h; simp [d.adjoint_id]

namespace ConjugatePair

variable {X Z : C}

/-- Bending on the conjugate leg: `g ↦ (1_X g) s` is injective. -/
theorem whiskerLeft_injective (P : ConjugatePair d X) {g h : P.dual ⟶ Z}
    (e : P.s ≫ X ◁ g = P.s ≫ X ◁ h) : g = h := by
  let E := @tensorLeftHomEquiv C _ _ (𝟙_ C) X P.dual Z P.exactPairing
  have key : ∀ k : P.dual ⟶ Z, E ((ρ_ _).hom ≫ k) = P.s ≫ X ◁ k := by
    intro k
    change (λ_ (𝟙_ C)).inv ≫ P.s ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ X ◁ ((ρ_ _).hom ≫ k) = _
    rw [whiskerLeft_comp]
    monoidal
  have := E.injective (by rw [key, key, e] : E ((ρ_ _).hom ≫ g) = E ((ρ_ _).hom ≫ h))
  simpa using this

/-- The conjugate of a scalar-simple object is scalar-simple. -/
theorem dual_scalarSimple (P : ConjugatePair d X) (hX : ScalarSimple X) :
    ScalarSimple P.dual := by
  refine ⟨fun z => ?_, fun g => ?_⟩
  · apply zag_ne_zero (C := C) hX.id_ne_zero
    have : P.s = 0 := by
      have := congrArg (fun k => P.s ≫ X ◁ k) z
      simpa using this
    rw [← P.zag, this, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  · obtain ⟨c, hc⟩ := P.cup_eq_smul hX (P.s ≫ X ◁ g)
    refine ⟨c, P.whiskerLeft_injective ?_⟩
    rw [hc, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, whiskerLeft_id, Category.comp_id]

end ConjugatePair

namespace SymmetricSetting

variable [SymmetricCategory C] [RightRigidCategory C] (S : SymmetricSetting d)

/-- The sign passes to the conjugate. -/
theorem isMinus_dual {X : C} (P : ConjugatePair d X) (hX : ScalarSimple X) :
    S.IsMinus P.dual ↔ S.IsMinus X := by
  obtain ⟨ε, κ, ε0, κ0, hε, tX⟩ := twist_eq_sign_mul S.unitary S.unit (S.rows _) hX P
  obtain ⟨ε', κ', ε'0, κ'0, hε', tXb⟩ :=
    twist_eq_sign_mul S.unitary S.unit (S.rows _) (P.dual_scalarSimple hX) P.dualPair
  simp only [ConjugatePair.dualPair_r, ConjugatePair.dualPair_s, ConjugatePair.dualPair_dual] at hε'
  have hr : P.s ≫ (β_ X P.dual).hom = ((ε : ℂ))⁻¹ • P.r := by
    have := congrArg (· ≫ (β_ X P.dual).hom) hε
    simp only [Category.assoc, SymmetricCategory.symmetry, Category.comp_id, Linear.smul_comp]
      at this
    rw [this, smul_smul, inv_mul_cancel₀ (by exact_mod_cast ε0), one_smul]
  rw [hr] at hε'
  have e : (ε' : ℂ) = (ε : ℂ)⁻¹ := by
    have r0 := P.r_ne_zero hX.id_ne_zero
    exact (smul_left_injective ℂ r0 hε').symm
  have e' : ε' = ε⁻¹ := by exact_mod_cast e
  unfold IsMinus
  rw [tX, tXb, Complex.ofReal_re, Complex.ofReal_re, e']
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 0 < ε := by
      rcases lt_or_gt_of_ne ε0 with a | a
      · nlinarith [mul_pos κ0 (neg_pos.mpr a)]
      · exact a
    nlinarith [mul_pos (inv_pos.mpr this) κ'0]
  · intro h
    have : ε < 0 := by
      rcases lt_or_gt_of_ne ε0 with a | a
      · exact a
      · nlinarith [mul_pos a κ0]
    nlinarith [mul_neg_of_neg_of_pos (inv_lt_zero.mpr this) κ'0]

/-- The changed braiding is natural. -/
theorem changed_tensorHom {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (S.changedBraiding X' Y').hom = (S.changedBraiding X Y).hom ≫ (g ⊗ₘ f) := by
  simp only [changedBraiding]
  rw [← Category.assoc, S.signOp_natural, Category.assoc, BraidedCategory.braiding_naturality,
    Category.assoc]

/-- On a scalar-simple object the changed symmetry exchanges the cups of the right dual up to
a positive real factor. -/
theorem exists_changed_cup {X : C} (hX : ScalarSimple X) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ConjugatePair.ofRightDual (d := d) X).r ≫
      (S.changedBraiding (ConjugatePair.ofRightDual (d := d) X).dual X).hom =
        ((|ε| : ℝ) : ℂ) • (ConjugatePair.ofRightDual (d := d) X).s := by
  let P := ConjugatePair.ofRightDual (d := d) X
  obtain ⟨ε, κ, ε0, κ0, hε, tX⟩ := twist_eq_sign_mul S.unitary S.unit (S.rows _) hX P
  have hXb := P.dual_scalarSimple hX
  have dualSign := S.isMinus_dual P hX
  -- the changed symmetry multiplies by the sign of `ε`
  have key : P.r ≫ (S.changedBraiding P.dual X).hom = ((|ε| : ℝ) : ℂ) • P.s := by
    simp only [changedBraiding, signOp, S.parity_of_simple hX, S.parity_of_simple hXb]
    by_cases m : S.IsMinus X
    · have neg : ε < 0 := by
        unfold IsMinus at m; rw [tX, Complex.ofReal_re] at m
        rcases lt_or_gt_of_ne ε0 with a | a
        · exact a
        · nlinarith [mul_pos a κ0]
      simp only [m, dualSign.mpr m, ite_true, id_tensorHom_id, Preadditive.comp_sub,
        Preadditive.sub_comp, Category.id_comp, Linear.smul_comp, Linear.comp_smul, hε,
        abs_of_neg neg]
      push_cast
      module
    · have pos : 0 < ε := by
        unfold IsMinus at m; rw [tX, Complex.ofReal_re] at m
        rcases lt_or_gt_of_ne ε0 with a | a
        · exfalso; exact m (by nlinarith [mul_pos (neg_pos.mpr a) κ0])
        · exact a
      have m' : ¬ S.IsMinus P.dual := fun h => m (dualSign.mp h)
      simp only [m, m', ite_false, MonoidalPreadditive.zero_tensor, smul_zero, sub_zero,
        Category.id_comp, hε, abs_of_pos pos]
  exact ⟨ε, ε0, key⟩

/-- The rescaling factor `√|ε|` of the exchanged cups of a simple object. -/
def exchangedScale {X : C} (hX : ScalarSimple X) : ℂ :=
  ((Real.sqrt |(S.exists_changed_cup hX).choose| : ℝ) : ℂ)

/-- The exchanged scale of a scalar-simple object is nonzero. -/
theorem exchangedScale_ne_zero {X : C} (hX : ScalarSimple X) : S.exchangedScale hX ≠ 0 := by
  simp only [exchangedScale, ne_eq, Complex.ofReal_eq_zero]
  exact (Real.sqrt_pos.mpr (abs_pos.mpr (S.exists_changed_cup hX).choose_spec.1)).ne'

/-- **Exchanged cups on a simple object** for the changed symmetry: the cups of the right dual
rescaled reciprocally by `√|ε|`. -/
theorem exchangedScale_spec {X : C} (hX : ScalarSimple X) :
    ((ConjugatePair.ofRightDual (d := d) X).scale (S.exchangedScale hX)
      (S.exchangedScale_ne_zero hX)).r ≫ (S.changedBraiding (ConjugatePair.ofRightDual (d := d) X).dual X).hom =
      ((ConjugatePair.ofRightDual (d := d) X).scale (S.exchangedScale hX)
      (S.exchangedScale_ne_zero hX)).s := by
  obtain ⟨ε0, key⟩ := (S.exists_changed_cup hX).choose_spec
  have sa : star (S.exchangedScale hX) = S.exchangedScale hX := by simp [exchangedScale]
  have aa : S.exchangedScale hX * S.exchangedScale hX =
      ((|(S.exists_changed_cup hX).choose| : ℝ) : ℂ) := by
    simp only [exchangedScale, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
  have a0 := S.exchangedScale_ne_zero hX
  change ((star (S.exchangedScale hX))⁻¹ • (ConjugatePair.ofRightDual (d := d) X).r) ≫
      (S.changedBraiding (ConjugatePair.ofRightDual (d := d) X).dual X).hom =
    S.exchangedScale hX • (ConjugatePair.ofRightDual (d := d) X).s
  rw [Linear.smul_comp, key, smul_smul, sa, ← aa]
  congr 1
  field_simp

/-- The orthogonal decomposition of an object into its chosen simple summands. -/
def orthDecomp (X : C) :
    OrthDecomp d X (S.decompLength X) (fun j => ((S.decomp X).label j).val) where
  ι j := (S.decomp X).into j
  iso j := by rw [← S.decomp_out]; exact (S.decomp X).diagonal j
  orth j k h := by rw [← S.decomp_out]; exact (S.decomp X).offDiagonal j k h
  total := by
    simp only [← S.decomp_out]; exact (S.decomp X).total

/-- An orthogonal decomposition of an object from a decomposition into scalar-simple objects
`B j` indexed by itself. -/
theorem exists_orthDecomp_of_decomposition (rows : ∀ A : C, d.toComplexDagger.RowState A)
    {Y : C} {n : ℕ} (B : Fin n → C)
    (simple : ∀ j, ScalarSimple (B j)) (D0 : FiniteDecomposition B Y n) (hD0 : D0.label = id) :
    Nonempty (OrthDecomp d Y n B) := by
  obtain ⟨E, hE, orth⟩ := D0.exists_orthogonal simple rows
  have lab : ∀ j, E.label j = j := fun j => (congrFun hE j).trans (congrFun hD0 j)
  refine ⟨{ ι := fun j => eqToHom (congrArg B (lab j).symm) ≫ E.into j
            iso := fun j => ?_
            orth := fun j k h => ?_
            total := ?_ }⟩
  · rw [d.adjoint_comp, adjoint_eqToHom, ← orth, Category.assoc, reassoc_of% (E.diagonal j)]
    simp
  · rw [d.adjoint_comp, adjoint_eqToHom, ← orth, Category.assoc, reassoc_of% (E.offDiagonal j k h)]
    simp
  · simp only [d.adjoint_comp, adjoint_eqToHom, ← orth, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    exact E.total

/-- The right dual of `X` decomposes into the right duals of the simple summands of `X`, by the
mates of the inclusions and projections. -/
def dualDecomposition (X : C) :
    FiniteDecomposition (fun j => (((S.decomp X).label j).val)ᘁ) (Xᘁ) (S.decompLength X) where
  label := id
  into j := ((S.decomp X).out j)ᘁ
  out j := ((S.decomp X).into j)ᘁ
  diagonal j := by
    rw [← comp_rightAdjointMate, (S.decomp X).diagonal]
    exact rightAdjointMate_id
  offDiagonal j k h := by
    rw [← comp_rightAdjointMate, (S.decomp X).offDiagonal k j (Ne.symm h)]
    simp [rightAdjointMate]
  total := by
    simp only [← comp_rightAdjointMate]
    have : ∑ j, (((S.decomp X).out j ≫ (S.decomp X).into j)ᘁ) =
        (∑ j, (S.decomp X).out j ≫ (S.decomp X).into j)ᘁ := by
      simp [rightAdjointMate, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum,
        sum_whiskerRight]
    rw [this, (S.decomp X).total, rightAdjointMate_id]

/-- **Exchanged cups on every object** for the changed symmetry Theorem 13.32, with the right
dual as the conjugate, decomposed by the mates of the simple decomposition. -/
theorem exists_exchanged_rightDual (X : C) :
    ∃ P : ConjugatePair d X, P.dual = Xᘁ ∧ P.r ≫ (S.changedBraiding P.dual X).hom = P.s := by
  let D := S.orthDecomp X
  let A := fun j => ((S.decomp X).label j).val
  have hA : ∀ j, ScalarSimple (A j) := fun j => ((S.decomp X).label j).property
  let P : ∀ j, ConjugatePair d (A j) := fun j =>
    (ConjugatePair.ofRightDual (d := d) (A j)).scale
      (S.exchangedScale (hA j)) (S.exchangedScale_ne_zero (hA j))
  have hP : ∀ j, (P j).r ≫ (S.changedBraiding (P j).dual (A j)).hom = (P j).s :=
    fun j => S.exchangedScale_spec (hA j)
  obtain ⟨D'⟩ := exists_orthDecomp_of_decomposition S.rows (fun j => (P j).dual)
    (fun j => (P j).dual_scalarSimple (hA j)) (S.dualDecomposition X) rfl
  refine ⟨ConjugatePair.directSum P D D', rfl, ?_⟩
  change ConjugatePair.sumR P D D' ≫ (S.changedBraiding (Xᘁ) X).hom = ConjugatePair.sumS P D D'
  simp only [ConjugatePair.sumR, ConjugatePair.sumS, Preadditive.sum_comp, Category.assoc,
    S.changed_tensorHom]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc, hP j]

/-- **Exchanged cups on every object** for the changed symmetry Theorem 13.32. -/
theorem exists_exchanged (X : C) :
    ∃ P : ConjugatePair d X, P.r ≫ (S.changedBraiding P.dual X).hom = P.s :=
  (S.exists_exchanged_rightDual X).imp fun _ h => h.2

/-- **The trace test** (Theorem 13.32): if an object already has exchanged cups for the original
symmetry, all its simple summands are plus, so its parity projection vanishes and the given
cups can be kept. -/
theorem parity_eq_zero_of_exchanged {X : C} (P : ConjugatePair d X)
    (h : P.r ≫ (β_ P.dual X).hom = P.s) : S.parity X = 0 := by
  have plus : ∀ j, ¬ S.IsMinus ((S.decomp X).label j).val := by
    intro j
    have hL := ((S.decomp X).label j).property
    let w : 𝟙_ C ⟶ ((S.decomp X).label j).val ⊗ P.dual := P.s ≫ (S.decomp X).out j ▷ P.dual
    have w0 : w ≠ 0 := by
      intro z
      have : (S.decomp X).out j = 0 := by
        apply P.unbend_injective
        change w = _
        rw [z, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
      apply hL.id_ne_zero
      rw [← (S.decomp X).diagonal j, this, Limits.comp_zero]
    obtain ⟨κ, κ0, hκ⟩ := ScalarSimple.square_eq_positive_scalar S.unit (S.rows _) w w0
    have t := ConjugatePair.trace_comm (ConjugatePair.ofRightDual (d := d) _) P
      ((S.decomp X).into j) ((S.decomp X).out j)
    rw [(S.decomp X).diagonal, trace_id_eq_twist S.unit] at t
    have tP : P.trace ((S.decomp X).out j ≫ (S.decomp X).into j) = (κ : ℂ) • 𝟙 (𝟙_ C) := by
      rw [ConjugatePair.trace, ← Category.assoc, h, ← hκ]
      simp only [w, d.adjoint_comp, d.adjoint_whiskerRight, S.decomp_out, d.adjoint_adjoint,
        comp_whiskerRight, Category.assoc]
    rw [tP] at t
    have := smul_left_injective ℂ S.unit.id_ne_zero t
    unfold IsMinus
    rw [this, Complex.ofReal_re]
    exact not_lt.mpr κ0.le
  unfold parity
  exact Finset.sum_eq_zero fun j _ => by simp [plus j]

end SymmetricSetting

end SymPlGH.Tensor.Symmetry
