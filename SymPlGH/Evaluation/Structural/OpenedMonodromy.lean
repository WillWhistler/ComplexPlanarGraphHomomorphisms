module

public import SymPlGH.Evaluation.Structural.OpenedCodeNeutral
public import SymPlGH.Evaluation.Structural.CodeRangeLaws

/-!
# The double crossing of two strands is a scalar on the opened grades

See Section 17. The bend of `M = R²` by two cups lies in `K K`
(`MonodromyBendReading`): an old vector `W` read by two bent readers, one on each strand, with `W`
between the two strands. On a unit component a copied point is an eigenvector of multiplication up
to a closed scalar, `μ(x ⊗ q_a) = f_a(x) q_a` (`mul_point_eq`, from the Frobenius law, the counit
law and the copy of points), so the reader has the closed eigenvalue `f_b / √d` on `V_b`
(`reader_projC_eig`); the cup moves `P̂_a` on one leg to `P̂_(a⁻¹)` on the other. Hence the bend of
`M (P̂_a ⊗ P̂_b)` is a closed multiple of the bend of `P̂_a ⊗ P̂_b`, and since bending is injective
`M` is the scalar `z(a, b)` on `V_a V_b` (`exists_openedMonodromy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **Multiplication by a copied point is a closed scalar times the point.** -/
theorem mul_point_eq {A : C} (μ : A ⊗ A ⟶ A) (δ : A ⟶ A ⊗ A) (ε : A ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ A)
    (frob : A ◁ δ ≫ (α_ A A A).inv ≫ μ ▷ A = μ ≫ δ)
    (counit : δ ≫ ε ▷ A ≫ (λ_ A).hom = 𝟙 A)
    (copy : q ≫ δ = (λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ q)) :
    (ρ_ A).inv ≫ A ◁ q ≫ μ = ((ρ_ A).inv ≫ A ◁ q ≫ μ ≫ ε) ≫ q := by
  have h1 : (ρ_ A).inv ≫ A ◁ q ≫ μ ≫ δ =
      (ρ_ A).inv ≫ ((ρ_ A).inv ≫ A ◁ q) ▷ 𝟙_ C ≫ (A ⊗ A) ◁ q ≫ μ ▷ A := by
    rw [← frob, ← MonoidalCategory.whiskerLeft_comp_assoc, copy, MonoidalCategory.tensorHom_def]
    monoidal
  calc (ρ_ A).inv ≫ A ◁ q ≫ μ = ((ρ_ A).inv ≫ A ◁ q ≫ μ) ≫ δ ≫ ε ▷ A ≫ (λ_ A).hom := by
        rw [counit, Category.comp_id]
    _ = ((ρ_ A).inv ≫ A ◁ q ≫ μ ≫ δ) ≫ ε ▷ A ≫ (λ_ A).hom := by simp only [Category.assoc]
    _ = ((ρ_ A).inv ≫ ((ρ_ A).inv ≫ A ◁ q) ▷ 𝟙_ C ≫ (A ⊗ A) ◁ q ≫ μ ▷ A) ≫ ε ▷ A ≫
          (λ_ A).hom := by rw [h1]
    _ = (ρ_ A).inv ≫ ((ρ_ A).inv ≫ A ◁ q) ▷ 𝟙_ C ≫ ((A ⊗ A) ◁ q ≫ (μ ≫ ε) ▷ A) ≫
          (λ_ A).hom := by simp only [Category.assoc, comp_whiskerRight]
    _ = (ρ_ A).inv ≫ ((ρ_ A).inv ≫ A ◁ q) ▷ 𝟙_ C ≫ ((μ ≫ ε) ▷ 𝟙_ C ≫ 𝟙_ C ◁ q) ≫
          (λ_ A).hom := by rw [whisker_exchange]
    _ = _ := by monoidal

end Generic

section Bend

variable {C : Type*} [Category C] [MonoidalCategory C] {V : C}

variable (V) in
/-- A map of the pair acting on the two middle strands of four. -/
def midMap (N : V ⊗ V ⟶ V ⊗ V) : (V ⊗ V) ⊗ (V ⊗ V) ⟶ (V ⊗ V) ⊗ (V ⊗ V) :=
  (α_ V V (V ⊗ V)).hom ≫ V ◁ (α_ V V V).inv ≫ V ◁ (N ▷ V) ≫ V ◁ (α_ V V V).hom ≫
    (α_ V V (V ⊗ V)).inv

/-- The middle map is multiplicative. -/
theorem midMap_comp (M N : V ⊗ V ⟶ V ⊗ V) : midMap V (M ≫ N) = midMap V M ≫ midMap V N := by
  unfold midMap
  monoidal

/-- The middle map of `A ⊗ B` is `(V ◁ A) ⊗ (B ▷ V)`. -/
theorem midMap_tensor (A B : V ⟶ V) : midMap V (A ⊗ₘ B) = (V ◁ A) ⊗ₘ (B ▷ V) := by
  unfold midMap
  monoidal

variable [ExactPairing V V]

variable (V) in
/-- The bend of a map of the pair by two cups. -/
def pairBend (N : V ⊗ V ⟶ V ⊗ V) : 𝟙_ C ⟶ (V ⊗ V) ⊗ (V ⊗ V) :=
  (λ_ (𝟙_ C)).inv ≫ (η_ V V ⊗ₘ η_ V V) ≫ midMap V N

/-- The pair bend of `M ≫ N` is the pair bend of `M` followed by the middle map of `N`. -/
theorem pairBend_comp (M N : V ⊗ V ⟶ V ⊗ V) : pairBend V (M ≫ N) = pairBend V M ≫ midMap V N := by
  unfold pairBend
  rw [midMap_comp]
  simp only [Category.assoc]

/-- The pair bend as the tensor-hom equivalence. -/
theorem pairBend_eq_equiv (N : V ⊗ V ⟶ V ⊗ V) :
    pairBend V N = tensorLeftHomEquiv (𝟙_ C) V V ((V ⊗ V) ⊗ V)
        ((ρ_ V).hom ≫ tensorRightHomEquiv V V V (V ⊗ V) N) ≫
      V ◁ (α_ V V V).hom ≫ (α_ V V (V ⊗ V)).inv := by
  simp only [pairBend, midMap, tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk,
    MonoidalCategory.tensorHom_def]
  monoidal

/-- The pair bend is injective. -/
theorem pairBend_injective : Function.Injective (pairBend V (C := C)) := by
  intro M N h
  rw [pairBend_eq_equiv, pairBend_eq_equiv] at h
  have h1 := (cancel_mono _).mp h
  have h2 := (tensorLeftHomEquiv (𝟙_ C) V V ((V ⊗ V) ⊗ V)).injective h1
  have h3 := (cancel_epi _).mp h2
  exact (tensorRightHomEquiv V V V (V ⊗ V)).injective h3

end Bend

section Eigen

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {K V : C} [ExactPairing V V]

omit [ExactPairing V V] in
/-- The middle map is homogeneous. -/
theorem midMap_smul (r : ℂ) (N : V ⊗ V ⟶ V ⊗ V) : midMap V (r • N) = r • midMap V N := by
  unfold midMap
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]

/-- The pair bend is homogeneous. -/
theorem pairBend_smul (r : ℂ) (N : V ⊗ V ⟶ V ⊗ V) : pairBend V (r • N) = r • pairBend V N := by
  unfold pairBend
  rw [midMap_smul, Linear.comp_smul, Linear.comp_smul]

/-- The bend of a reader `ρ : K ⊗ V → V` by the cup. -/
def readerBend (ρ : K ⊗ V ⟶ V) : K ⟶ V ⊗ V :=
  (ρ_ K).inv ≫ K ◁ η_ V V ≫ (α_ K V V).inv ≫ ρ ▷ V

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Bending a counit `f` through the cup is `f` followed by the cup. -/
theorem readerBend_counit (f : K ⟶ 𝟙_ C) :
    (ρ_ K).inv ≫ K ◁ η_ V V ≫ (α_ K V V).inv ≫ (f ▷ V ≫ (λ_ V).hom) ▷ V = f ≫ η_ V V := by
  rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]
  congr 1
  monoidal

/-- **A reader with a closed eigenvalue on `P` bends to that eigenvalue.** -/
theorem readerBend_whiskerRight (ρ : K ⊗ V ⟶ V) (P : V ⟶ V) (f : K ⟶ 𝟙_ C) (c : ℂ)
    (hcomm : ρ ≫ P = K ◁ P ≫ ρ) (heig : K ◁ P ≫ ρ = c • (f ▷ V ≫ (λ_ V).hom ≫ P)) :
    readerBend ρ ≫ P ▷ V = c • (f ≫ η_ V V ≫ P ▷ V) := by
  unfold readerBend
  simp only [Category.assoc]
  rw [← comp_whiskerRight, hcomm, heig, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul]
  congr 1
  have h := readerBend_counit (V := V) f
  rw [← Category.assoc (f ▷ V), comp_whiskerRight (f ▷ V ≫ (λ_ V).hom)]
  simp only [← Category.assoc] at h ⊢
  rw [h]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A projector slides along the cup of the bent reader.** -/
theorem readerBend_slide (ρ : K ⊗ V ⟶ V) (P Q : V ⟶ V)
    (hslide : η_ V V ≫ V ◁ P = η_ V V ≫ Q ▷ V) (hcomm : ρ ≫ Q = K ◁ Q ≫ ρ) :
    readerBend ρ ≫ V ◁ P = readerBend ρ ≫ Q ▷ V := by
  unfold readerBend
  simp only [Category.assoc]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hslide, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← hcomm, comp_whiskerRight]

/-- **The double crossing read through the bend** (Lemma 17.16): if the bend of
`M` by two cups is an old vector `W` of `K ⊗ K` read by the bent readers, and the bent reader has
closed eigenvalues `fA`, `fB` on `A` and `B`, then `M (A ⊗ B)` bends to a closed multiple of the
bend of `A ⊗ B`. -/
theorem pairBend_comp_tensor (ρ : K ⊗ V ⟶ V) (M : V ⊗ V ⟶ V ⊗ V) (W : 𝟙_ C ⟶ K ⊗ K)
    (hW : W ≫ (readerBend ρ ⊗ₘ readerBend ρ) = pairBend V M) (A B : V ⟶ V) (fA fB : K ⟶ 𝟙_ C)
    (c : ℂ) (hA : readerBend ρ ≫ V ◁ A = c • (fA ≫ η_ V V ≫ V ◁ A))
    (hB : readerBend ρ ≫ B ▷ V = c • (fB ≫ η_ V V ≫ B ▷ V)) :
    pairBend V (M ≫ (A ⊗ₘ B)) =
      (c * c) • ((W ≫ (fA ⊗ₘ fB) ≫ (λ_ (𝟙_ C)).hom) ≫ pairBend V (A ⊗ₘ B)) := by
  have hs : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'), (c • f ⊗ₘ c • g) = (c * c) • (f ⊗ₘ g) := by
    intro X Y X' Y' f g
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
  rw [pairBend_comp, ← hW, midMap_tensor, Category.assoc, tensorHom_comp_tensorHom, hA, hB, hs,
    Linear.comp_smul]
  congr 1
  unfold pairBend
  rw [midMap_tensor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]

/-- **The double crossing is a closed scalar on `A ⊗ B`.** -/
theorem comp_tensor_eq_smul (ρ : K ⊗ V ⟶ V) (M : V ⊗ V ⟶ V ⊗ V) (W : 𝟙_ C ⟶ K ⊗ K)
    (hW : W ≫ (readerBend ρ ⊗ₘ readerBend ρ) = pairBend V M) (A B : V ⟶ V) (fA fB : K ⟶ 𝟙_ C)
    (c : ℂ) (hA : readerBend ρ ≫ V ◁ A = c • (fA ≫ η_ V V ≫ V ◁ A))
    (hB : readerBend ρ ≫ B ▷ V = c • (fB ≫ η_ V V ≫ B ▷ V)) (r : ℂ)
    (hr : W ≫ (fA ⊗ₘ fB) ≫ (λ_ (𝟙_ C)).hom = r • 𝟙 _) :
    M ≫ (A ⊗ₘ B) = (c * c * r) • (A ⊗ₘ B) := by
  apply pairBend_injective
  rw [pairBend_comp_tensor ρ M W hW A B fA fB c hA hB, hr, pairBend_smul, Linear.smul_comp,
    Category.id_comp, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [ExactPairing V V] in
/-- **A reader that is an action has a closed eigenvalue at a point**: if `μ(x ⊗ q) = f(x) q`,
then `ρ(x ⊗ ρ(q ⊗ v)) = s⁻¹ f(x) ρ(q ⊗ v)`. -/
theorem reader_point_eig (ρ : K ⊗ V ⟶ V) (μ : K ⊗ K ⟶ K) (q : 𝟙_ C ⟶ K) (f : K ⟶ 𝟙_ C) (s : ℂ)
    (hs : s ≠ 0) (hact : μ ▷ V ≫ ρ = s • ((α_ K K V).hom ≫ K ◁ ρ ≫ ρ))
    (hq : (ρ_ K).inv ≫ K ◁ q ≫ μ = f ≫ q) :
    K ◁ ((λ_ V).inv ≫ q ▷ V ≫ ρ) ≫ ρ =
      s⁻¹ • (f ▷ V ≫ (λ_ V).hom ≫ (λ_ V).inv ≫ q ▷ V ≫ ρ) := by
  have h2 : K ◁ ρ ≫ ρ = s⁻¹ • ((α_ K K V).inv ≫ μ ▷ V ≫ ρ) := by
    rw [hact, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, Iso.inv_hom_id_assoc]
  have h3 : K ◁ (λ_ V).inv ≫ K ◁ (q ▷ V) ≫ (α_ K K V).inv = ((ρ_ K).inv ≫ K ◁ q) ▷ V := by
    monoidal
  calc K ◁ ((λ_ V).inv ≫ q ▷ V ≫ ρ) ≫ ρ = K ◁ (λ_ V).inv ≫ K ◁ (q ▷ V) ≫ (K ◁ ρ ≫ ρ) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = s⁻¹ • ((K ◁ (λ_ V).inv ≫ K ◁ (q ▷ V) ≫ (α_ K K V).inv) ≫ μ ▷ V ≫ ρ) := by
        rw [h2, Linear.comp_smul, Linear.comp_smul]
        simp only [Category.assoc]
    _ = s⁻¹ • (((ρ_ K).inv ≫ K ◁ q ≫ μ) ▷ V ≫ ρ) := by
        rw [h3, ← Category.assoc, ← comp_whiskerRight, Category.assoc]
    _ = _ := by
        rw [hq, comp_whiskerRight, Iso.hom_inv_id_assoc, Category.assoc]

end Eigen

namespace CodeOpeningData

open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open Matrix OrderedCoordinateMatrix
open scoped Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- The coproduct of the code is supported on `K ⊗ K`. -/
theorem code_kron_comul : (Kin.code ⊗ₖ Kin.code) * Kin.mulᴴ = Kin.mulᴴ := by
  have h := congrArg Matrix.conjTranspose Kin.mul_support
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, Kin.code_adjoint] at h
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Kin.code_idem, h]

/-- **The Frobenius law of the code** with the coproduct on the right leg, as maps of ranges. -/
theorem mulRange_frobenius_left :
    codeRange Φ Kin ◁ Φ.rangeDagger.adjoint (mulRange Φ Kin) ≫ (α_ _ _ _).inv ≫
        mulRange Φ Kin ▷ codeRange Φ Kin =
      mulRange Φ Kin ≫ Φ.rangeDagger.adjoint (mulRange Φ Kin) := by
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_associator_inv, TypedFamily.rread_adjoint, Obj.read_comp, read_p_tensor,
    Obj.read_associator_inv, rread_mulRange Kin, read_codeRange_p Kin]
  change (Kin.mul ⊗ₖ Kin.code) * (ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim Structural.pair)
      (Word.Index F₁.dim Structural.pair) (Word.Index F₁.dim Structural.pair)).symm *
        (Kin.code ⊗ₖ (Kin.code ⊗ₖ Kin.code))) * (Kin.code ⊗ₖ Kin.mulᴴ) = Kin.mulᴴ * Kin.mul
  rw [← Kin.frobenius, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, code_kron_comul,
    Kin.code_idem, Matrix.mul_assoc]

/-- **The counit of the code on the left**, as maps of ranges. -/
theorem mulRange_counit_left :
    Φ.rangeDagger.adjoint (mulRange Φ Kin) ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin) ▷ codeRange Φ Kin ≫
      (λ_ (codeRange Φ Kin)).hom = 𝟙 _ := by
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerRight, TypedFamily.rread_leftUnitor_hom,
    TypedFamily.rread_adjoint, TypedFamily.rread_id, Obj.read_comp, read_p_tensor,
    Obj.read_leftUnitor_hom, rread_mulRange Kin, rread_unitRange Kin, read_codeRange_p Kin, unit_read_one]
  have h := congrArg Matrix.conjTranspose Kin.unit_mul
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, Kin.code_adjoint, ofEquiv_adj,
    Equiv.symm_symm] at h
  change ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim Structural.pair) Unit) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ Kin.code) * (Kin.unitᴴ ⊗ₖ Kin.code) * Kin.mulᴴ = Kin.code
  rw [Matrix.mul_assoc (ofEquiv _), ← mul_kronecker_mul, Matrix.one_mul, Kin.code_idem,
    Matrix.mul_assoc]
  exact h


variable (Φ Kin) in
/-- **The bend of the double crossing lies in `K K`** (Lemma 17.16: the two-rail coefficients of `R²` lie
in `D ⊗ D`, bending its outer legs gives `(1 ⊗ R² ⊗ 1)(Ω ⊗ Ω)`, and this lies in `K K` by transposition
stability): an old vector `W` of `K ⊗ K` whose inclusion into the four
strands is the bend of `R²` by two cups. -/
def MonodromyBendReading : Prop :=
  letI := strandPairing (Φ := Φ)
  ∃ W : 𝟙_ Φ.Ranges ⟶ codeRange Φ Kin ⊗ codeRange Φ Kin,
    W ≫ (codeInclRange Φ Kin ⊗ₘ codeInclRange Φ Kin) =
      pairBend Φ.strandRange ((β_ Φ.strandRange Φ.strandRange).hom ≫ (β_ _ _).hom)

variable (Φ Kin) in
/-- The projection of the pair onto the code range. -/
def codeProjToRange : Φ.strandRange ⊗ Φ.strandRange ⟶ codeRange Φ Kin :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨Structural.pair⟩) (Y := ⟨Structural.pair⟩) Kin.code Kin.code_mem, by
      apply Obj.read_injective
      simp only [Obj.read_comp, read_p_tensor, strand_read_one, Matrix.one_kronecker_one]
      change Kin.code * Kin.code * 1 = Kin.code
      rw [Matrix.mul_one, Kin.code_idem]⟩

/-- The code projection to the range followed by the inclusion is the code projection. -/
theorem codeProjToRange_incl :
    codeProjToRange Φ Kin ≫ codeInclRange Φ Kin = codeProjRange (Kin := Kin) := by
  apply TypedFamily.rread_injective
  change Kin.code * Kin.code = Kin.code
  exact Kin.code_idem

/-- **The bend reading from the code projection**: if the code projection on both pairs fixes the
bend of `R²`, the bend is an old vector of `K ⊗ K`. -/
theorem monodromyBendReading_of
    (h : letI := strandPairing (Φ := Φ)
      pairBend Φ.strandRange ((β_ Φ.strandRange Φ.strandRange).hom ≫ (β_ _ _).hom) ≫
        (codeProjRange (Kin := Kin) ⊗ₘ codeProjRange (Kin := Kin)) =
      pairBend Φ.strandRange ((β_ Φ.strandRange Φ.strandRange).hom ≫ (β_ _ _).hom)) :
    MonodromyBendReading Φ Kin := by
  let _ := strandPairing (Φ := Φ)
  refine ⟨pairBend Φ.strandRange ((β_ Φ.strandRange Φ.strandRange).hom ≫ (β_ _ _).hom) ≫
    (codeProjToRange Φ Kin ⊗ₘ codeProjToRange Φ Kin), ?_⟩
  rw [Category.assoc, tensorHom_comp_tensorHom, codeProjToRange_incl]
  exact h

variable (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance omInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance omInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance omInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance omInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

attribute [local instance] strandPairingC

/-- The closed eigenvalue `f_a = μ(- ⊗ q_a) ε` of multiplication at the opened point `q_a`. -/
def pointEig (a : K.Point) : (toComponent χ).obj (codeRange Φ Kin) ⟶ 𝟙_ (K.Component χ) :=
  (ρ_ _).inv ≫ _ ◁ K.codePointC χ a ≫ K.inComponent χ (mulRange Φ Kin) ≫
    K.inComponent χ (Φ.rangeDagger.adjoint (unitRange Φ Kin))

/-- **Multiplication by an opened point** is the closed eigenvalue times the point (Section 17 and
Lemma 17.16). -/
theorem codePointC_mul (a : K.Point) :
    (ρ_ _).inv ≫ _ ◁ K.codePointC χ a ≫ K.inComponent χ (mulRange Φ Kin) =
      K.pointEig χ a ≫ K.codePointC χ a := by
  have frob := congrArg (K.inComponent χ) (mulRange_frobenius_left (Φ := Φ) (Kin := Kin))
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_map_comp, inComponent_whiskerLeft,
    inComponent_whiskerRight] at frob
  have counit := congrArg (K.inComponent χ) (mulRange_counit_left (Φ := Φ) (Kin := Kin))
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_whiskerRight,
    OpenedGrades.inComponent_id] at counit
  exact mul_point_eq _ _ _ _ frob counit (K.pointCopy χ a)

set_option maxHeartbeats 2000000 in
/-- **The reader has a closed eigenvalue on each opened grade** (for Lemma 17.15):
`ρ(x ⊗ P̂_b v) = d^(-1/2) f_b(x) P̂_b v`. -/
theorem reader_projC_eig (d : ℕ) (hd : 0 < d) (hk : ReaderActionKin (Kin := Kin) d) (b : K.Point) :
    ((toComponent χ).obj (codeRange Φ Kin) ◁ K.projC χ d b) ≫ K.inComponent χ (readerRange Φ Kin) =
      (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (K.pointEig χ b ▷ K.strandC χ ≫ (λ_ _).hom ≫ K.projC χ d b) := by
  have hs : (((Real.sqrt d : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact_mod_cast this.ne'
  have h1 := congrArg (K.inComponent χ) hk
  rw [inComponent_map_comp, inComponent_smul, inComponent_map_comp, inComponent_map_comp,
    inComponent_whiskerRight, inComponent_whiskerLeft, inComponent_associator] at h1
  have e : (toComponent χ).obj (codeRange Φ Kin) ◁ ((λ_ (K.strandC χ)).inv ≫
      K.codePointC χ b ▷ K.strandC χ ≫ K.inComponent χ (readerRange Φ Kin)) ≫
        K.inComponent χ (readerRange Φ Kin) =
      (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (K.pointEig χ b ▷ K.strandC χ ≫ (λ_ (K.strandC χ)).hom ≫
        (λ_ (K.strandC χ)).inv ≫ K.codePointC χ b ▷ K.strandC χ ≫ K.inComponent χ (readerRange Φ Kin)) :=
    reader_point_eig (K.inComponent χ (readerRange Φ Kin)) (K.inComponent χ (mulRange Φ Kin))
      (K.codePointC χ b) (K.pointEig χ b) _ hs h1 (K.codePointC_mul χ b)
  rw [projC_eq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, e, smul_smul]
  simp only [Linear.comp_smul, smul_smul, mul_comm]

/-- The bent reader of the component is the inclusion of the code (the reader is the adjacent cap). -/
theorem readerBend_reader (hbend : CodeBendReading Φ Kin) :
    readerBend (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin)) =
      K.inComponent χ (codeInclRange Φ Kin) := by
  have h := K.codeInclC_bend χ hbend
  unfold codeInclC at h
  erw [toWord_codeRange] at h
  exact h.symm

/-- The bend reading on the component. -/
theorem monodromyBend_component (hbend : CodeBendReading Φ Kin)
    (W : 𝟙_ Φ.Ranges ⟶ codeRange Φ Kin ⊗ codeRange Φ Kin)
    (hW : letI := strandPairing (Φ := Φ)
      W ≫ (codeInclRange Φ Kin ⊗ₘ codeInclRange Φ Kin) =
        pairBend Φ.strandRange ((β_ Φ.strandRange Φ.strandRange).hom ≫ (β_ _ _).hom)) :
    K.inComponent χ W ≫ (readerBend (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin)) ⊗ₘ
        readerBend (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin))) =
      pairBend (K.strandC χ) ((β_ (K.strandC χ) (K.strandC χ)).hom ≫ (β_ _ _).hom) := by
  rw [K.readerBend_reader χ hbend]
  have h := congrArg (K.inComponent χ) hW
  rw [inComponent_map_comp, inComponent_tensor] at h
  refine h.trans ?_
  unfold pairBend midMap
  simp only [inComponent_map_comp, inComponent_tensor, inComponent_whiskerLeft,
    inComponent_whiskerRight, inComponent_associator]
  rfl

set_option maxHeartbeats 2000000 in
/-- The bent reader on the right leg: `ι (P̂_b ⊗ 1) = d^(-1/2) f_b η (P̂_b ⊗ 1)`. -/
theorem readerBend_projC_right (d : ℕ) (hd : 0 < d) (hk : ReaderActionKin (Kin := Kin) d)
    (b : K.Point) :
    readerBend (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin)) ≫
        K.projC χ d b ▷ K.strandC χ =
      (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (K.pointEig χ b ≫ η_ (K.strandC χ) (K.strandC χ) ≫
        K.projC χ d b ▷ K.strandC χ) :=
  readerBend_whiskerRight (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin)) (K.projC χ d b)
    (K.pointEig χ b) _ (K.projC_reader_comm χ d hk codeCommReading_of b).symm
    (K.reader_projC_eig χ d hd hk b)

set_option maxHeartbeats 2000000 in
/-- The bent reader on the left leg, through the cup table:
`ι (1 ⊗ P̂_a) = d^(-1/2) f_(j a) η (1 ⊗ P̂_a)`. -/
theorem readerBend_projC_left (d : ℕ) (hd : 0 < d) (hk : ReaderActionKin (Kin := Kin) d)
    (a a' : K.Point)
    (slide : K.inComponent χ (strandCup Φ) ≫ (K.strandC χ ◁ K.projC χ d a) =
      K.inComponent χ (strandCup Φ) ≫ (K.projC χ d a' ▷ K.strandC χ)) :
    readerBend (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin)) ≫
        K.strandC χ ◁ K.projC χ d a =
      (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (K.pointEig χ a' ≫ η_ (K.strandC χ) (K.strandC χ) ≫
        K.strandC χ ◁ K.projC χ d a) := by
  have h1 := readerBend_slide (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin))
    (K.projC χ d a) (K.projC χ d a') slide (K.projC_reader_comm χ d hk codeCommReading_of a').symm
  have h2 := K.readerBend_projC_right χ d hd hk a'
  have h3 : η_ (K.strandC χ) (K.strandC χ) ≫ K.projC χ d a' ▷ K.strandC χ =
      η_ (K.strandC χ) (K.strandC χ) ≫ K.strandC χ ◁ K.projC χ d a := slide.symm
  rw [h1, h2, h3]

set_option maxHeartbeats 1000000 in
/-- **The double crossing is a scalar on `V_a V_b`** (Lemma 17.16), from the bend reading, the action of the reader, and
a cup table `j` moving `P̂_a` on the right leg of the cup to `P̂_(j a)` on the left leg. -/
theorem exists_openedMonodromy_of (d : ℕ) (hd : 0 < d) (hk : ReaderActionKin (Kin := Kin) d)
    (hbend : CodeBendReading Φ Kin) (hmono : MonodromyBendReading Φ Kin) (j : K.Point → K.Point)
    (cupSlide : ∀ a, K.inComponent χ (strandCup Φ) ≫ (K.strandC χ ◁ K.projC χ d a) =
      K.inComponent χ (strandCup Φ) ≫ (K.projC χ d (j a) ▷ K.strandC χ)) :
    ∃ z, K.OpenedMonodromy χ d z := by
  obtain ⟨W, hW⟩ := hmono
  have hWC := K.monodromyBend_component χ hbend W hW
  refine ⟨fun a b => (((Real.sqrt d : ℝ) : ℂ))⁻¹ * (((Real.sqrt d : ℝ) : ℂ))⁻¹ *
    K.componentRead χ (K.inComponent χ W ≫ (K.pointEig χ (j a) ⊗ₘ K.pointEig χ b) ≫ (λ_ _).hom),
    fun a b => ?_⟩
  have key := comp_tensor_eq_smul (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin)) _
    (K.inComponent χ W) hWC (K.projC χ d a) (K.projC χ d b) (K.pointEig χ (j a)) (K.pointEig χ b) _
    (K.readerBend_projC_left χ d hd hk a (j a) (cupSlide a)) (K.readerBend_projC_right χ d hd hk b) _
    (K.eq_componentRead_smul χ _)
  rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
    ← Category.assoc, key]
  rfl

/-- **The double crossing is a scalar on `V_a V_b`** under the group law of the fusion table
(Lemma 17.15): the cup table is the inverse of the group law. -/
theorem exists_openedMonodromy [Group K.Point] {copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))}
    (L : CodeLibrary Φ Kin copy_mem) (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ) (hd : 0 < d)
    (hk : ReaderActionKin (Kin := Kin) d) (hu : K.UnitReading d) (closure : K.OpenedClosure χ d)
    (cupVacuum : CupVacuumReading (Kin := Kin))
    (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ()))
    (vacuum : K.OpenedVacuum χ unit_mem d K.vac)
    (cupCopy : CupCopyReading (Φ := Φ) unit_mem copy_mem)
    (off : ∀ a b c, c ≠ a * b →
      K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) = 0)
    (hvac : K.vac = 1) (hbend : CodeBendReading Φ Kin) (hmono : MonodromyBendReading Φ Kin) :
    ∃ z, K.OpenedMonodromy χ d z :=
  K.exists_openedMonodromy_of χ d hd hk hbend hmono (fun a => a⁻¹) (fun a => by
    have h := K.cupTable_inverse χ L hc d hd (readerAction_of K d hd hk) hu closure cupVacuum unit_mem
      vacuum cupCopy off hvac a⁻¹
    rw [inv_inv] at h
    exact h.symm)

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
