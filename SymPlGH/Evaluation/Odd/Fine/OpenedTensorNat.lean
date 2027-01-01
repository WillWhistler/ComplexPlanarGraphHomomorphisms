module

public import SymPlGH.Evaluation.Odd.Fine.OpenedHom

/-!
# The opened tensor comparison is natural for opened maps Lemma 13.19, Lemma 13.25

Lemma 13.19, Lemma 13.25 (the tensor rule of opened maps: for `f ⊗ f'` on `YZ` split by `δ`, the second branch
is moved past `F(Y)` by `χ_Y`, and the two completions are applied in parallel).

* `jt_natural`: the record's multiplication map commutes with `(1 ⊗ f) ⊗ (1 ⊗ g)` when the
  transported right actions commute with `1 ⊗ f`;
* `OpenedCarrierData.passRight_natural`, `jMat_natural`, `tensorMap_natural`: for `f` natural for
  the passages of the first factor and any `g`, the comparison of the openings intertwines
  `F(f) ⊗ F(g)` and `F(f ⊗ g)`;
* `OpenedCarrierData.tensorIso_natural`: `tensorIso ≫ F(f ⊗ g) = (F(f) ⊗ F(g)) ≫ tensorIso`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

section Record

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z]
  [DecidableEq Z] [Fintype Z'] [DecidableEq Z']

/-- **The multiplication map is natural** for a matrix commuting with the transported right
actions on the first factor and any matrix on the second. -/
theorem jt_natural (P : Record.RefPassage X Y ℂ) (P' : Record.RefPassage X Y' ℂ) (f : Matrix Y' Y ℂ)
    (g : Matrix Z' Z ℂ)
    (hρ : ∀ z, Record.passRightAct (refRegAlgebra laws) P' z * ((1 : Matrix X X ℂ) ⊗ₖ f) =
      ((1 : Matrix X X ℂ) ⊗ₖ f) * Record.passRightAct (refRegAlgebra laws) P z) :
    Record.jt (refRegAlgebra laws) P' Z' * (((1 : Matrix X X ℂ) ⊗ₖ f) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ g)) =
      ((1 : Matrix X X ℂ) ⊗ₖ (f ⊗ₖ g)) * Record.jt (refRegAlgebra laws) P Z := by
  ext ⟨i, w, w'⟩ ⟨⟨a, x⟩, ⟨t, x'⟩⟩
  have h := congrFun (congrFun (hρ (Pi.single t 1)) (i, w)) (a, x)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Record.jt, of_apply] at h ⊢
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at h ⊢
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Record

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable {D₁ D₂ D₁' D₂' : OpenedCarrierData laws std hV hp}

/-- **A natural matrix commutes with the transported right multiplications.** -/
theorem passRight_natural {f : Matrix D₁'.Y D₁.Y ℂ} (hf : PassNatural D₁ D₁' f) (z : X → ℂ) :
    Record.passRightAct (refRegAlgebra laws) D₁'.recPass z * ((1 : Matrix X X ℂ) ⊗ₖ f) =
      ((1 : Matrix X X ℂ) ⊗ₖ f) * Record.passRightAct (refRegAlgebra laws) D₁.recPass z := by
  unfold Record.passRightAct
  change D₁'.cᴴ * ((1 : Matrix D₁'.Y D₁'.Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) z) * D₁'.c *
      ((1 : Matrix X X ℂ) ⊗ₖ f) =
    ((1 : Matrix X X ℂ) ⊗ₖ f) * (D₁.cᴴ * ((1 : Matrix D₁.Y D₁.Y ℂ) ⊗ₖ
      Record.rightMulR (refRegAlgebra laws) z) * D₁.c)
  have sw : ((1 : Matrix D₁'.Y D₁'.Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) z) *
      (f ⊗ₖ (1 : Matrix X X ℂ)) =
      (f ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix D₁.Y D₁.Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) z) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, Matrix.mul_assoc D₁'.cᴴ, sw, ← Matrix.mul_assoc,
    hf.adj_mul]
  simp only [Matrix.mul_assoc]

/-- The tensor comparison matrix `jMat` is natural in pass-natural matrices `f` and arbitrary `g`
    on the two opened letters. -/
theorem jMat_natural {f : Matrix D₁'.Y D₁.Y ℂ} (hf : PassNatural D₁ D₁' f) (g : Matrix D₂'.Y D₂.Y ℂ) :
    jMat D₁' D₂' * (((1 : Matrix X X ℂ) ⊗ₖ f) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ g)) =
      ((1 : Matrix X X ℂ) ⊗ₖ (f ⊗ₖ g)) * jMat D₁ D₂ :=
  jt_natural _ _ f g (passRight_natural hf)

/-- **The comparison is natural.** -/
theorem tensorMap_natural {f : Matrix D₁'.Y D₁.Y ℂ} (hf : PassNatural D₁ D₁' f)
    (g : Matrix D₂'.Y D₂.Y ℂ) :
    tensorMap D₁' D₂' * (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) ⊗ₖ ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ g)) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (f ⊗ₖ g)) * tensorMap D₁ D₂ := by
  have eW : ∀ {D D' : OpenedCarrierData laws std hV hp} (h : Matrix D'.Y D.Y ℂ),
      D'.W * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ h) = ((1 : Matrix X X ℂ) ⊗ₖ h) * D.W := by
    intro D D' h
    rw [W, W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have eV : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (f ⊗ₖ g)) *
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix (D₁'.Y × D₂'.Y) (D₁'.Y × D₂'.Y) ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ (f ⊗ₖ g)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have eWW : (D₁'.W ⊗ₖ D₂'.W) *
      (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) ⊗ₖ ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ g)) =
      (((1 : Matrix X X ℂ) ⊗ₖ f) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ g)) * (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, eW, eW]
  unfold tensorMap
  rw [Matrix.mul_assoc, eWW, ← Matrix.mul_assoc, Matrix.mul_assoc _ (jMat D₁' D₂'),
    jMat_natural hf g, ← Matrix.mul_assoc, ← eV]
  simp only [Matrix.mul_assoc]

/-- The matrix `1 ⊗ f` on the coordinates of the openings. -/
abbrev openMat (D D' : OpenedCarrierData laws std hV hp) (f : Matrix D'.Y D.Y ℂ) :
    Matrix D'.letter.bim.ι D.letter.bim.ι ℂ :=
  (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f

/-- The matrix of the opened morphism of a pass-natural `f` is its open matrix. -/
theorem mat_openedHom' {f : Matrix D₁'.Y D₁.Y ℂ} (hf : PassNatural D₁ D₁' f) :
    BimCat.mat (openedHom f hf) = openMat D₁ D₁' f := rfl

/-- The tensor map of opened letters is natural in a pass-natural `f` and in `g`. -/
theorem tensorMapB_natural (c₃ hc passMul pass c₃' hc' passMul' pass')
    {f : Matrix D₁'.Y D₁.Y ℂ} (hf : PassNatural D₁ D₁' f) (g : Matrix D₂'.Y D₂.Y ℂ) :
    tensorMapB D₁' D₂' c₃' hc' passMul' pass' * (openMat D₁ D₁' f ⊗ₖ openMat D₂ D₂' g) =
      openMat (tensor D₁ D₂ c₃ hc passMul pass) (tensor D₁' D₂' c₃' hc' passMul' pass') (f ⊗ₖ g) *
        tensorMapB D₁ D₂ c₃ hc passMul pass :=
  tensorMap_natural hf g

/-- The opened tensor map is balanced over the corner. -/
theorem tensorMap_hbal (D₁ D₂ : OpenedCarrierData laws std hV hp) (c₃ hc passMul pass)
    (a : cornerAlg hV) :
    tensorMapB D₁ D₂ c₃ hc passMul pass * (D₁.letter.bim.right (op a) ⊗ₖ
      (1 : Matrix D₂.letter.bim.ι D₂.letter.bim.ι ℂ)) =
      tensorMapB D₁ D₂ c₃ hc passMul pass * ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ
        D₂.letter.bim.left a) := by
  rw [letter_right, letter_left, unop_op]
  exact tensorMap_balanced D₁ D₂ (Supported.pre a).2

/-- **Lemma 13.19: the comparison of the openings is natural for opened maps.** -/
theorem tensorIso_natural (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ))
    (c₃' : Matrix ((D₁'.Y × D₂'.Y) × X) (X × (D₁'.Y × D₂'.Y)) ℂ)
    (hc' : c₃' = successiveCarrierPassage D₁'.c D₂'.c)
    (passMul' : ∀ y' v x y'' y, ∑ t, c₃' (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃' (y₁, s) (y'', y) * c₃' (y', t) (x, y₁) * m v (t, s))
    (pass' : PassesCarrier m η c₃' (V * Vᴴ))
    {f : Matrix D₁'.Y D₁.Y ℂ} (hf : PassNatural D₁ D₁' f) {g : Matrix D₂'.Y D₂.Y ℂ}
    (hg : PassNatural D₂ D₂' g)
    (hfg : PassNatural (tensor D₁ D₂ c₃ hc passMul pass) (tensor D₁' D₂' c₃' hc' passMul' pass')
      (f ⊗ₖ g)) :
    (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫
      openedHom (D₁ := tensor D₁ D₂ c₃ hc passMul pass) (D₂ := tensor D₁' D₂' c₃' hc' passMul' pass')
        (f ⊗ₖ g) hfg =
      (openedHom f hf ⊗ₘ openedHom g hg) ≫ (tensorIso D₁' D₂' c₃' hc' passMul' pass').hom := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_tensorHom', mat_tensorIso_hom,
    mat_tensorIso_hom]
  unfold BimCat.tmat
  have hbal := (D₁'.letter.bim).mul_balancing_of_balanced D₂'.letter.bim
    (cornerRefFrobenius hV).toSeparability (tensorMapB D₁' D₂' c₃' hc' passMul' pass')
    (tensorMap_hbal D₁' D₂' c₃' hc' passMul' pass')
  rw [← (BimCat.bc D₁'.letter D₂'.letter).range] at hbal
  rw [mat_openedHom' (D₁ := tensor D₁ D₂ c₃ hc passMul pass)
      (D₁' := tensor D₁' D₂' c₃' hc' passMul' pass') hfg, mat_openedHom' hf, mat_openedHom' hg,
    ]
  have h1 := congrArg (· * (BimCat.bc D₁.letter D₂.letter).E)
    (tensorMapB_natural c₃ hc passMul pass c₃' hc' passMul' pass' hf g)
  simp only at h1
  calc openMat (tensor D₁ D₂ c₃ hc passMul pass) (tensor D₁' D₂' c₃' hc' passMul' pass') (f ⊗ₖ g) *
        (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E)
      = openMat (tensor D₁ D₂ c₃ hc passMul pass) (tensor D₁' D₂' c₃' hc' passMul' pass') (f ⊗ₖ g) *
          tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E :=
        (Matrix.mul_assoc _ _ _).symm
    _ = tensorMapB D₁' D₂' c₃' hc' passMul' pass' * (openMat D₁ D₁' f ⊗ₖ openMat D₂ D₂' g) *
          (BimCat.bc D₁.letter D₂.letter).E := h1.symm
    _ = tensorMapB D₁' D₂' c₃' hc' passMul' pass' *
          ((BimCat.bc D₁'.letter D₂'.letter).E * (BimCat.bc D₁'.letter D₂'.letter).Eᴴ) *
          (openMat D₁ D₁' f ⊗ₖ openMat D₂ D₂' g) * (BimCat.bc D₁.letter D₂.letter).E := by
        rw [hbal]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        exact (Matrix.mul_assoc _ _ _).symm
