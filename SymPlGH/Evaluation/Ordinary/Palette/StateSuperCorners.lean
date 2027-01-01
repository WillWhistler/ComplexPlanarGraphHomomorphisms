module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePairCorner
public import SymPlGH.Evaluation.Symmetric.FermionNeutralComponents
public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnitsTyped
public import SymPlGH.Evaluation.Ordinary.Palette.StateMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# The corners of the strand at super points

The rank argument on `A` and the blocks of types M and Q (Lemma 17.27); `F'(N)_(b,b) ≅ N_cat` (Lemma 17.16).

Let the neutral projection `Pr` of the strand be resolved by even points `U i : 1 → A` and odd points `V j : f → A`
(`Pr = Σ U†U + Σ V†V`), with the fermion acting on the labels from both sides. Then:

* an arrow of the neutral grade from a label to itself is a state beside the label (`neutral_eq_stateBeside`), and
  one from `(b, false)` to `(b, true)` is the odd component of an odd point (`neutral_eq_oddHom`);
* the products of the points with the coefficients `M` make the multiplications by the states `σ x` of a super
  coordinate algebra the multiplications of the algebra (`σ_comp_lmulA`, `σ_comp_rmulA`, `ω_comp_lmulA`,
  `ω_comp_rmulA`);
* so the corners of a diagonal unit are scalar beside the labels (`superCorner_beside`), and at matrix type the odd
  corners of a diagonal unit vanish at the labels (`superOddCorner_eq_zero`): the hypotheses `hecorner` and `hodd` of
  `stateCorner_pairSpan_le_one`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

open scoped Notation.αA

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {J₀ : Type} {Pl : PointedLabels d (J₀ × Bool)} {fo : Q} {ε : fo ⊗ fo ≅ 𝟙_ Q} {Mv : FermionMove Pl fo ε}
  (Lc : LeftFermion Mv) {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w αA)} {V : Fin m' → (fo ⟶ R.w αA)}
  {Pr : R.w αA ⟶ R.w αA} (htot : Pr = ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j)

/-- Flipping the exponent of a label changes it. -/
theorem flipLabel_ne (c : J₀ × Bool) : c ≠ flipLabel c := by
  obtain ⟨c1, c2⟩ := c
  cases c2 <;> simp [flipLabel]

/-! ## The neutral arrows at the labels -/

include Lc htot in
/-- **A neutral arrow from a label to itself is a state beside the label**: the odd points contribute arrows to the
other label of the pair, which vanish. -/
theorem neutral_eq_stateBeside (c : J₀ × Bool) (u : Pl.obj c ⟶ R.w αA ⊗ Pl.obj c) (hu : u ≫ (Pr ▷ Pl.obj c) = u) :
    ∃ κ : Fin m → ℂ, u = stateBeside (∑ i, κ i • U i) (Pl.obj c) := by
  have hV : ∀ j, u ≫ (d.adjoint (V j) ▷ Pl.obj c) = 0 := fun j => by
    have h0 := Pl.off (flipLabel_ne c) (u ≫ (d.adjoint (V j) ▷ Pl.obj c) ≫ (Lc.l c).hom)
    rw [← Category.assoc] at h0
    simpa using (cancel_mono (Lc.l c).hom).mp (h0.trans (Limits.zero_comp).symm)
  choose κ hκ using fun i => Pl.scalar c (u ≫ (d.adjoint (U i) ▷ Pl.obj c) ≫ (λ_ (Pl.obj c)).hom)
  refine ⟨κ, ?_⟩
  have hU : ∀ i, u ≫ (d.adjoint (U i) ▷ Pl.obj c) = κ i • (λ_ (Pl.obj c)).inv := fun i => by
    calc u ≫ (d.adjoint (U i) ▷ Pl.obj c) =
          (u ≫ (d.adjoint (U i) ▷ Pl.obj c) ≫ (λ_ (Pl.obj c)).hom) ≫ (λ_ (Pl.obj c)).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = κ i • (λ_ (Pl.obj c)).inv := by rw [hκ i, Linear.smul_comp, Category.id_comp]
  conv_lhs => rw [← hu, htot]
  simp only [MonoidalPreadditive.add_whiskerRight, sum_whiskerRight, comp_whiskerRight, Preadditive.comp_add,
    Preadditive.comp_sum, ← Category.assoc, hU, hV, Limits.zero_comp, Finset.sum_const_zero, add_zero]
  unfold stateBeside
  rw [sum_whiskerRight, Preadditive.comp_sum]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]

include htot in
/-- **A neutral arrow from `(b, false)` to `(b, true)` is the odd component of an odd point**: the even points
contribute arrows between the two labels of the pair, which vanish. -/
theorem neutral_eq_oddHom (b : J₀) (w : Pl.obj (b, false) ⟶ R.w αA ⊗ Pl.obj (b, true))
    (hw : w ≫ (Pr ▷ Pl.obj (b, true)) = w) : ∃ κ : Fin m' → ℂ, w = Lc.oddHom (∑ j, κ j • V j) b := by
  have hne : (b, false) ≠ (b, true) := by simp
  have hU : ∀ i, w ≫ (d.adjoint (U i) ▷ Pl.obj (b, true)) = 0 := fun i => by
    have h0 := Pl.off hne (w ≫ (d.adjoint (U i) ▷ Pl.obj (b, true)) ≫ (λ_ (Pl.obj (b, true))).hom)
    rw [← Category.assoc] at h0
    simpa using (cancel_mono (λ_ (Pl.obj (b, true))).hom).mp (h0.trans (Limits.zero_comp).symm)
  choose κ hκ using fun j =>
    Pl.scalar (b, false) (w ≫ (d.adjoint (V j) ▷ Pl.obj (b, true)) ≫ (Lc.l (b, true)).hom)
  refine ⟨κ, ?_⟩
  have hV : ∀ j, w ≫ (d.adjoint (V j) ▷ Pl.obj (b, true)) = κ j • (Lc.l (b, true)).inv := fun j => by
    calc w ≫ (d.adjoint (V j) ▷ Pl.obj (b, true)) =
          (w ≫ (d.adjoint (V j) ▷ Pl.obj (b, true)) ≫ (Lc.l (b, true)).hom) ≫ (Lc.l (b, true)).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = κ j • (Lc.l (b, true)).inv := by rw [hκ j, Linear.smul_comp, Category.id_comp]
  conv_lhs => rw [← hw, htot]
  simp only [MonoidalPreadditive.add_whiskerRight, sum_whiskerRight, comp_whiskerRight, Preadditive.comp_add,
    Preadditive.comp_sum, ← Category.assoc, hU, hV, Limits.zero_comp, Finset.sum_const_zero, zero_add]
  unfold LeftFermion.oddHom
  rw [sum_whiskerRight, Preadditive.comp_sum]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]

include Lc htot in
/-- **A neutral arrow from a label to itself is a neutral state beside the label.** -/
theorem neutral_span (hU : ∀ i, U i ≫ Pr = U i) (c : J₀ × Bool) (u : Pl.obj c ⟶ R.w αA ⊗ Pl.obj c)
    (hu : u ≫ (Pr ▷ Pl.obj c) = u) : ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ Pr = s ∧ u = stateBeside s (Pl.obj c) := by
  obtain ⟨κ, hκ⟩ := neutral_eq_stateBeside Lc htot c u hu
  refine ⟨_, ?_, hκ⟩
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Linear.smul_comp, hU]

/-! ## Products of the points -/

/-- A point followed by left multiplication by `g` is the product of `g` and the point under the
    strand multiplication. -/
theorem point_comp_lmulA {S : Q} (g : 𝟙_ Q ⟶ R.w αA) (x : S ⟶ R.w αA) :
    x ≫ lmulA P words R g = (λ_ S).inv ≫ (g ⊗ₘ x) ≫ mulReadA P words R := by
  unfold lmulA
  rw [leftUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def', Category.assoc]

/-- A point followed by right multiplication by `g` is the product of the point and `g` under the
    strand multiplication. -/
theorem point_comp_rmulA {S : Q} (g : 𝟙_ Q ⟶ R.w αA) (x : S ⟶ R.w αA) :
    x ≫ rmulA P words R g = (ρ_ S).inv ≫ (x ⊗ₘ g) ≫ mulReadA P words R := by
  unfold rmulA
  rw [rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def, Category.assoc]

variable {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ mulReadA P words R = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ mulReadA P words R = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ mulReadA P words R = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))

/-- **The even point of a coordinate vector**: `s` times the combination of the even points by its even
coordinates. -/
def superEvenPt (U : Fin m → (𝟙_ Q ⟶ R.w αA)) {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
    (x : Fin A.N → ℂ) : 𝟙_ Q ⟶ R.w αA :=
  s • ∑ i, x (eqv (.inl i)) • U i

/-- **The odd point of a coordinate vector**: `s` times the combination of the odd points by its odd
coordinates. -/
def superOddPt (V : Fin m' → (fo ⟶ R.w αA)) {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
    (x : Fin A.N → ℂ) : fo ⟶ R.w αA :=
  s • ∑ j, x (eqv (.inr j)) • V j

include hγ in
/-- A vector fixed by the grading has vanishing odd coordinates. -/
theorem odd_coord_eq_zero {x : Fin A.N → ℂ} (hx : A.γ *ᵥ x = x) (j : Fin m') : x (eqv (.inr j)) = 0 := by
  have h := hγ x (.inr j)
  rw [hx] at h
  simp only [Sum.elim_inr, sgn, one_ne_zero, ite_false] at h
  linear_combination h / 2

include hγ in
/-- A vector negated by the grading has vanishing even coordinates. -/
theorem even_coord_eq_zero {x : Fin A.N → ℂ} (hx : A.γ *ᵥ x = -x) (i : Fin m) : x (eqv (.inl i)) = 0 := by
  have h := hγ x (.inl i)
  rw [hx] at h
  simp only [Sum.elim_inl, sgn, ite_true, Pi.neg_apply, one_mul] at h
  linear_combination -h / 2

/-- Even super points are homogeneous. -/
theorem superEvenPt_smul (c : ℂ) (x : Fin A.N → ℂ) : superEvenPt U eqv s (c • x) = c • superEvenPt U eqv s x := by
  unfold superEvenPt
  simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by ring_nf

/-- The odd super point of zero is zero. -/
theorem superOddPt_zero : superOddPt V eqv s (0 : Fin A.N → ℂ) = 0 := by
  unfold superOddPt
  simp

include hee hmulA hγ in
/-- **Left multiplication of even points is the product of the coordinate algebra.** -/
theorem superEvenPt_comp_lmulA {x y : Fin A.N → ℂ} (hx : A.γ *ᵥ x = x) (hy : A.γ *ᵥ y = y) :
    superEvenPt U eqv s x ≫ lmulA P words R (superEvenPt U eqv s y) = superEvenPt U eqv s (A.mul y x) := by
  have hc : ∀ k, A.mul y x (eqv (.inl k)) = ∑ i, ∑ j, s * M (.inl i) (.inl j) (.inl k) * y (eqv (.inl i)) *
      x (eqv (.inl j)) := fun k => by
    rw [hmulA]
    simp [Fintype.sum_sum_type, odd_coord_eq_zero eqv hγ hx, odd_coord_eq_zero eqv hγ hy]
  have hp : ∀ i j, U j ≫ lmulA P words R (U i) = ∑ k, M (.inl i) (.inl j) (.inl k) • U k := fun i j => by
    rw [point_comp_lmulA, hee]
  unfold superEvenPt
  simp only [lmulA_smul, lmulA_sum, Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul,
    hp, hc, Finset.smul_sum, Finset.sum_smul, smul_smul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  ring


include hee hmulA hγ in
/-- **Right multiplication of even points is the product of the coordinate algebra.** -/
theorem superEvenPt_comp_rmulA {x y : Fin A.N → ℂ} (hx : A.γ *ᵥ x = x) (hy : A.γ *ᵥ y = y) :
    superEvenPt U eqv s x ≫ rmulA P words R (superEvenPt U eqv s y) = superEvenPt U eqv s (A.mul x y) := by
  have hc : ∀ k, A.mul x y (eqv (.inl k)) = ∑ i, ∑ j, s * M (.inl j) (.inl i) (.inl k) * x (eqv (.inl j)) *
      y (eqv (.inl i)) := fun k => by
    rw [hmulA, Finset.sum_comm]
    simp [Fintype.sum_sum_type, odd_coord_eq_zero eqv hγ hx, odd_coord_eq_zero eqv hγ hy]
  have hp : ∀ i j, U j ≫ rmulA P words R (U i) = ∑ k, M (.inl j) (.inl i) (.inl k) • U k := fun i j => by
    rw [point_comp_rmulA, ← unitors_inv_equal, hee]
  unfold superEvenPt
  simp only [rmulA_smul, rmulA_sum, Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul,
    hp, hc, Finset.smul_sum, Finset.sum_smul, smul_smul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  ring

include heo hmulA hγ in
/-- **Left multiplication of an odd point by an even point is the product of the coordinate algebra.** -/
theorem superOddPt_comp_lmulA {x y : Fin A.N → ℂ} (hx : A.γ *ᵥ x = -x) (hy : A.γ *ᵥ y = y) :
    superOddPt V eqv s x ≫ lmulA P words R (superEvenPt U eqv s y) = superOddPt V eqv s (A.mul y x) := by
  have hc : ∀ k, A.mul y x (eqv (.inr k)) = ∑ i, ∑ j, s * M (.inl i) (.inr j) (.inr k) * y (eqv (.inl i)) *
      x (eqv (.inr j)) := fun k => by
    rw [hmulA]
    simp [Fintype.sum_sum_type, even_coord_eq_zero eqv hγ hx, odd_coord_eq_zero eqv hγ hy]
  have hp : ∀ i j, V j ≫ lmulA P words R (U i) = ∑ k, M (.inl i) (.inr j) (.inr k) • V k := fun i j => by
    rw [point_comp_lmulA, heo]
  unfold superOddPt superEvenPt
  simp only [lmulA_smul, lmulA_sum, Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul,
    hp, hc, Finset.smul_sum, Finset.sum_smul, smul_smul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  ring

include hoe hmulA hγ in
/-- **Right multiplication of an odd point by an even point is the product of the coordinate algebra.** -/
theorem superOddPt_comp_rmulA {x y : Fin A.N → ℂ} (hx : A.γ *ᵥ x = -x) (hy : A.γ *ᵥ y = y) :
    superOddPt V eqv s x ≫ rmulA P words R (superEvenPt U eqv s y) = superOddPt V eqv s (A.mul x y) := by
  have hc : ∀ k, A.mul x y (eqv (.inr k)) = ∑ i, ∑ j, s * M (.inr j) (.inl i) (.inr k) * x (eqv (.inr j)) *
      y (eqv (.inl i)) := fun k => by
    rw [hmulA, Finset.sum_comm]
    simp [Fintype.sum_sum_type, even_coord_eq_zero eqv hγ hx, odd_coord_eq_zero eqv hγ hy]
  have hp : ∀ i j, V j ≫ rmulA P words R (U i) = ∑ k, M (.inr j) (.inl i) (.inr k) • V k := fun i j => by
    rw [point_comp_rmulA, hoe]
  unfold superOddPt superEvenPt
  simp only [rmulA_smul, rmulA_sum, Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul,
    hp, hc, Finset.smul_sum, Finset.sum_smul, smul_smul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  ring


/-! ## The corners of the diagonal units at the labels -/

include hγ in
/-- The grading fixes the extension of even coordinates by zero. -/
theorem γ_evenExt (κ : Fin m → ℂ) :
    A.γ *ᵥ (fun k => Sum.elim (fun i => s⁻¹ * κ i) (fun _ => 0) (eqv.symm k)) =
      fun k => Sum.elim (fun i => s⁻¹ * κ i) (fun _ => 0) (eqv.symm k) := by
  funext k
  obtain ⟨k', rfl⟩ := eqv.surjective k
  rw [hγ]
  rcases k' with i | j <;> simp [sgn]

include hγ in
/-- The grading negates the extension of odd coordinates by zero. -/
theorem γ_oddExt (κ : Fin m' → ℂ) :
    A.γ *ᵥ (fun k => Sum.elim (fun _ => 0) (fun j => s⁻¹ * κ j) (eqv.symm k)) =
      -fun k => Sum.elim (fun _ => 0) (fun j => s⁻¹ * κ j) (eqv.symm k) := by
  funext k
  obtain ⟨k', rfl⟩ := eqv.surjective k
  rw [hγ]
  rcases k' with i | j <;> simp [sgn]

/-- The even super point of an even extension is the combination of the even basis points. -/
theorem superEvenPt_evenExt (hs : s ≠ 0) (κ : Fin m → ℂ) :
    superEvenPt U eqv s (fun k => Sum.elim (fun i => s⁻¹ * κ i) (fun _ => 0) (eqv.symm k)) = ∑ i, κ i • U i := by
  unfold superEvenPt
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- The odd super point of an odd extension is the combination of the odd basis points. -/
theorem superOddPt_oddExt (hs : s ≠ 0) (κ : Fin m' → ℂ) :
    superOddPt V eqv s (fun k => Sum.elim (fun _ => 0) (fun j => s⁻¹ * κ j) (eqv.symm k)) = ∑ j, κ j • V j := by
  unfold superOddPt
  simp only [Equiv.symm_apply_apply, Sum.elim_inr, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- An odd component of `q` followed by the whiskered map `g ▷ _` is the odd component of `q ≫ g`. -/
theorem oddHom_comp_whisker (q : fo ⟶ R.w αA) (g : R.w αA ⟶ R.w αA) (b : J₀) :
    Lc.oddHom q b ≫ (g ▷ Pl.obj (b, true)) = Lc.oddHom (q ≫ g) b := by
  unfold LeftFermion.oddHom
  rw [Category.assoc, comp_whiskerRight]

include Lc htot hee hmulA hγ in
/-- **The corners of a diagonal unit are scalar beside the labels** (Lemmas 17.27 and 17.16): for an even
diagonal unit `y` of the coordinate algebra and its point `e`, a neutral state `t` has `e t e` beside a label a
multiple of `e` beside it: the hypothesis `hecorner` of `stateCorner_pairSpan_le_one`. -/
theorem superCorner_beside (hs : s ≠ 0) {Z : A.EvenBlocks} {B : ℕ}
    (Du : FinSuperStarAlgebra.SuperDiagonalUnits A Z B) (l : Fin Z.r) (p : Fin B) (c : J₀ × Bool)
    (t : 𝟙_ Q ⟶ R.w αA) (ht : t ≫ Pr = t) :
    ∃ ν : ℂ, stateBeside (t ≫ lmulA P words R (superEvenPt U eqv s (Du.y l p)) ≫
        rmulA P words R (superEvenPt U eqv s (Du.y l p))) (Pl.obj c) =
      ν • stateBeside (superEvenPt U eqv s (Du.y l p)) (Pl.obj c) := by
  have hb : stateBeside t (Pl.obj c) ≫ (Pr ▷ Pl.obj c) = stateBeside t (Pl.obj c) := by
    rw [stateBeside_comp, ht]
  obtain ⟨κ, hκ⟩ := neutral_eq_stateBeside Lc htot c _ hb
  set x : Fin A.N → ℂ := fun k => Sum.elim (fun i => s⁻¹ * κ i) (fun _ => 0) (eqv.symm k) with hxdef
  have hx : A.γ *ᵥ x = x := γ_evenExt eqv s hγ κ
  have hy := Du.even l p
  have hyx : A.γ *ᵥ A.mul (Du.y l p) x = A.mul (Du.y l p) x := by rw [A.γ_mul, hy, hx]
  obtain ⟨ν, hν⟩ := Du.corner l p x hx
  refine ⟨ν, ?_⟩
  rw [← stateBeside_comp, hκ, stateBeside_comp, ← superEvenPt_evenExt eqv s hs κ, ← hxdef, ← Category.assoc,
    superEvenPt_comp_lmulA hee eqv s hmulA hγ hx hy, superEvenPt_comp_rmulA hee eqv s hmulA hγ hyx hy, hν,
    superEvenPt_smul]
  unfold stateBeside
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

include Lc htot heo hoe hmulA hγ in
/-- **At matrix type the odd corners of a diagonal unit vanish at the labels** (Lemmas 17.19 and 17.16): a
neutral arrow from `(b, false)` to `(b, true)` absorbed by the multiplications by the point of a diagonal unit whose
odd corners vanish in the coordinate algebra is zero: the hypothesis `hodd` of `stateCorner_pairSpan_le_one`. -/
theorem superOddCorner_eq_zero (hs : s ≠ 0) {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y)
    (hzero : ∀ x, A.γ *ᵥ x = -x → A.mul (A.mul y x) y = 0) (b : J₀)
    (w : Pl.obj (b, false) ⟶ R.w αA ⊗ Pl.obj (b, true)) (hw : w ≫ (Pr ▷ Pl.obj (b, true)) = w)
    (hwl : w ≫ (lmulA P words R (superEvenPt U eqv s y) ▷ _) = w)
    (hwr : w ≫ (rmulA P words R (superEvenPt U eqv s y) ▷ _) = w) : w = 0 := by
  obtain ⟨κ, hκ⟩ := neutral_eq_oddHom Lc htot b w hw
  set x : Fin A.N → ℂ := fun k => Sum.elim (fun _ => 0) (fun j => s⁻¹ * κ j) (eqv.symm k) with hxdef
  have hx : A.γ *ᵥ x = -x := γ_oddExt eqv s hγ κ
  have hyx : A.γ *ᵥ A.mul y x = -A.mul y x := by rw [A.γ_mul, hy, hx, FinSuperStarAlgebra.mul_neg]
  have h1 : w = Lc.oddHom (superOddPt V eqv s x ≫ lmulA P words R (superEvenPt U eqv s y) ≫
      rmulA P words R (superEvenPt U eqv s y)) b := by
    rw [← oddHom_comp_whisker Lc, comp_whiskerRight, ← Category.assoc, superOddPt_oddExt eqv s hs κ, ← hκ, hwl,
      hwr]
  rw [h1, ← Category.assoc, superOddPt_comp_lmulA heo eqv s hmulA hγ hx hy,
    superOddPt_comp_rmulA hoe eqv s hmulA hγ hyx hy, hzero x hx, superOddPt_zero]
  unfold LeftFermion.oddHom
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

end SymPlGH.Evaluation.Ordinary.Palette
