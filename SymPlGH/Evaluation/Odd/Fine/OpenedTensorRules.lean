module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorNat
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit

/-!
# The opened tensor comparison and maps of `K ⊗ Y` Lemma 13.25, Lemma 13.19

Lemma 13.25 (the tensor rule of opened maps: for `f ⊗ f'` on `YZ` split by `δ`, the second branch is moved
past `F(Y)` by `χ_Y`, and the two completions are applied in parallel),
Lemma 13.19.

At a passing component, maps of the openings are compressions `Wᴴ g W` of matrices `g` on `K ⊗ Y`
that commute with the left multiplications (and, for maps on the first factor, with the transported
right multiplications). The tensor comparison `Φ` intertwines

* `(Wᴴ g W) ▷ F(Z)` with the compression of `g ⊗ 1_Z` (`tensorIso_rtensor`);
* `F(Z) ◁ (Wᴴ g W)` with the compression of `g` carried past `Z` by the passage of the reference,
  `Πᴴ (1_Z ⊗ g) Π` (`tensorIso_ltensor`).

On the record: `jt_rtensor` (the multiplication map is natural for a matrix commuting with the
transported right multiplications) and `jt_ltensor` (for a left-linear matrix moved past the first
word by the passage).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Mats

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]

/-- `g ⊗ 1_Z` on `K ⊗ Y ⊗ Z`. -/
def rtensorMat (g : Matrix (X × Y') (X × Y) ℂ) (Z : Type) [DecidableEq Z] :
    Matrix (X × (Y' × Z)) (X × (Y × Z)) ℂ :=
  Matrix.of fun a b => g (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix Z Z ℂ) a.2.2 b.2.2

/-- The passage `c : K ⊗ Z → Z ⊗ K` of the reference past `Z`, on `K ⊗ Z ⊗ Y`. -/
def passInMat (c : Matrix (Z × X) (X × Z) ℂ) (Y : Type) [DecidableEq Y] :
    Matrix (Z × (X × Y)) (X × (Z × Y)) ℂ :=
  Matrix.of fun a b => c (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix Y Y ℂ) a.2.2 b.2.2

/-- `g` moved past `Z` by the passage: `Πᴴ (1_Z ⊗ g) Π`. -/
def ltensorMat (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) :
    Matrix (X × (Z × Y')) (X × (Z × Y)) ℂ :=
  (passInMat c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ g) * passInMat c Y

end Mats

section Record

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]

/-- **The multiplication map is natural for a matrix commuting with the transported right
multiplications** on the first factor. -/
theorem jt_rtensor (A : Record.RegAlgebra X ℂ) (P : Record.RefPassage X Y ℂ)
    (P' : Record.RefPassage X Y' ℂ) (g : Matrix (X × Y') (X × Y) ℂ)
    (hρ : ∀ z, g * Record.passRightAct A P z = Record.passRightAct A P' z * g) :
    rtensorMat g Z * Record.jt A P Z =
      Record.jt A P' Z * (g ⊗ₖ (1 : Matrix (X × Z) (X × Z) ℂ)) := by
  ext ⟨i, y', w⟩ ⟨⟨a, y⟩, ⟨t, w'⟩⟩
  have h := congrFun (congrFun (hρ (Pi.single t 1)) (i, y')) (a, y)
  have lhs : (rtensorMat g Z * Record.jt A P Z) (i, (y', w)) ((a, y), (t, w')) =
      (g * Record.passRightAct A P (Pi.single t 1)) (i, y') (a, y) *
        (1 : Matrix Z Z ℂ) w w' := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.sum_eq_single w]
    · simp only [rtensorMat, Record.jt, of_apply, Matrix.one_apply, ite_true]
      ring
    · intro w₂ _ hw
      simp [rtensorMat, Record.jt, Matrix.one_apply_ne (Ne.symm hw)]
    · simp
  have rhs : (Record.jt A P' Z * (g ⊗ₖ (1 : Matrix (X × Z) (X × Z) ℂ))) (i, (y', w)) ((a, y), (t, w')) =
      (Record.passRightAct A P' (Pi.single t 1) * g) (i, y') (a, y) *
        (1 : Matrix Z Z ℂ) w w' := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (t, w')]
    · simp only [Record.jt, of_apply, kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
        Matrix.one_apply]
      ring
    · rintro ⟨t₂, w₂⟩ _ hne
      simp only [kroneckerMap_apply, Matrix.one_apply_ne hne, mul_zero]
    · simp
  rw [lhs, rhs, h]

/-- The left multiplication `k ⊗ n ↦ (L_k ⊗ 1) n` on `K ⊗ (K ⊗ Y)`. -/
def leftMultMat (A : Record.RegAlgebra X ℂ) (Y : Type) [DecidableEq Y] :
    Matrix (X × Y) (X × (X × Y)) ℂ :=
  Matrix.of fun p q => A.mul p.1 (q.1, q.2.1) * (1 : Matrix Y Y ℂ) p.2 q.2.2

/-- The passage of the reference past `Z` on the first factor of `(K ⊗ Z) ⊗ (K ⊗ Y)`. -/
def passFirstMat (c : Matrix (Z × X) (X × Z) ℂ) (Y : Type) [DecidableEq Y] :
    Matrix (Z × (X × (X × Y))) ((X × Z) × (X × Y)) ℂ :=
  Matrix.of fun a b => c (a.1, a.2.1) b.1 * (1 : Matrix (X × Y) (X × Y) ℂ) a.2.2 b.2

/-- The passage matrix intertwines the left multiplication through `jt` with the first passage. -/
theorem passInMat_mul_jt (A : Record.RegAlgebra X ℂ) (P : Record.RefPassage X Z ℂ) :
    passInMat P.c Y * Record.jt A P Y =
      ((1 : Matrix Z Z ℂ) ⊗ₖ leftMultMat A Y) * passFirstMat P.c Y := by
  ext ⟨w, s, y⟩ ⟨⟨a, w₁⟩, ⟨t, y'⟩⟩
  have lhs : (passInMat P.c Y * Record.jt A P Y) (w, (s, y)) ((a, w₁), (t, y')) =
      (P.c * Record.passRightAct A P (Pi.single t 1)) (w, s) (a, w₁) * (1 : Matrix Y Y ℂ) y y' := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.sum_eq_single y]
    · simp only [passInMat, Record.jt, of_apply, Matrix.one_apply, ite_true]
      ring
    · intro y₂ _ hy
      simp [passInMat, Matrix.one_apply_ne (Ne.symm hy)]
    · simp
  rw [lhs, Record.passage_mul_passRightAct, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w (fun w₂ _ hw => Finset.sum_eq_zero fun _ _ => by
    simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hw)]) (by simp)]
  conv_rhs => rw [Finset.sum_eq_single w (fun w₂ _ hw => Finset.sum_eq_zero fun _ _ => by
    simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hw)]) (by simp)]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_eq_single (t, y)]
  · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, Record.rightMulR_single,
      leftMultMat, passFirstMat, of_apply, Prod.mk.injEq]
    by_cases hy : y = y' <;> simp [hy]
  · rintro ⟨t₂, y₂⟩ _ hne
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, leftMultMat,
      passFirstMat, of_apply]
    by_cases ht : t₂ = t
    · subst ht
      have hy : y₂ ≠ y := fun e => hne (by rw [e])
      simp [Ne.symm hy]
    · simp [ht]
  · simp

/-- **A left-linear matrix commutes with the left multiplication.** -/
theorem leftMultMat_natural (A : Record.RegAlgebra X ℂ) (g : Matrix (X × Y') (X × Y) ℂ)
    (hgl : ∀ s, g * (Record.leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (Record.leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * g) :
    g * leftMultMat A Y = leftMultMat A Y' * ((1 : Matrix X X ℂ) ⊗ₖ g) := by
  ext ⟨x, y'⟩ ⟨s, ⟨t, y⟩⟩
  have h := congrFun (congrFun (hgl s) (x, y')) (t, y)
  have l : (g * leftMultMat A Y) (x, y') (s, (t, y)) =
      (g * (Record.leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y Y ℂ))) (x, y') (t, y) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, leftMultMat, kroneckerMap_apply, of_apply,
      Record.leftMulR_single_apply]
  have r : (leftMultMat A Y' * ((1 : Matrix X X ℂ) ⊗ₖ g)) (x, y') (s, (t, y)) =
      ((Record.leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * g) (x, y') (t, y) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, leftMultMat, kroneckerMap_apply, of_apply,
      Record.leftMulR_single_apply, Matrix.one_apply]
    simp [ite_mul, mul_ite]
  rw [l, r, h]

/-- The first-pass matrix of `c` commutes with the identity tensored with `g`. -/
theorem passFirstMat_comm (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) :
    passFirstMat c Y' * ((1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ g) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ g)) * passFirstMat c Y := by
  ext ⟨w, s, n'⟩ ⟨⟨a, w₁⟩, n⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, passFirstMat, kroneckerMap_apply,
    Matrix.one_apply]
  ring

/-- The passage matrix of an isometric crossing is an isometry. -/
theorem passInMat_adj_mul (c : Matrix (Z × X) (X × Z) ℂ) (hc : cᴴ * c = 1) :
    (passInMat c Y)ᴴ * passInMat c Y = 1 := by
  ext ⟨i, w, y⟩ ⟨i', w', y'⟩
  have h := congrFun (congrFun hc (i, w)) (i', w')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, passInMat, of_apply, star_mul', Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq] at h ⊢
  by_cases hy : y = y'
  · subst hy
    simp only [and_true]
    rw [← h]
    refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y₂ _ hne; simp [hne]
    · simp
  · simp only [hy, and_false, ite_false]
    refine Finset.sum_eq_zero fun w₂ _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun y₂ _ => ?_
    by_cases h1 : y₂ = y
    · subst h1; simp [hy]
    · simp [h1]

/-- **The multiplication map is natural for a left-linear matrix moved past the first word by the
passage** (Lemma 13.25: the second branch is moved past `F(Y)` by `χ_Y`). -/
theorem jt_ltensor (A : Record.RegAlgebra X ℂ) (P : Record.RefPassage X Z ℂ) (hc : P.cᴴ * P.c = 1)
    (g : Matrix (X × Y') (X × Y) ℂ)
    (hgl : ∀ s, g * (Record.leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (Record.leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * g) :
    ltensorMat P.c g * Record.jt A P Y =
      Record.jt A P Y' * ((1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ g) := by
  unfold ltensorMat
  calc (passInMat P.c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ g) * passInMat P.c Y * Record.jt A P Y
      = (passInMat P.c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (g * leftMultMat A Y)) *
          passFirstMat P.c Y := by
        rw [Matrix.mul_assoc _ (passInMat P.c Y), passInMat_mul_jt, ← Matrix.mul_assoc,
          Matrix.mul_assoc _ ((1 : Matrix Z Z ℂ) ⊗ₖ g), ← mul_kronecker_mul, Matrix.one_mul]
    _ = (passInMat P.c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ leftMultMat A Y') *
          (((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ g)) * passFirstMat P.c Y) := by
        rw [leftMultMat_natural A g hgl, ← Matrix.one_mul (1 : Matrix Z Z ℂ), mul_kronecker_mul,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = (passInMat P.c Y')ᴴ * (passInMat P.c Y' * Record.jt A P Y') *
          ((1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ g) := by
        rw [← passFirstMat_comm, passInMat_mul_jt]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc, passInMat_adj_mul P.c hc, Matrix.one_mul]

end Record

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

include laws in
/-- Every vector of the reference is the point `T η` of an element `T`. -/
theorem exists_point (z : X → ℂ) : ∃ T ∈ regularAlg m laws, (fun g => (T * η) g ()) = z := by
  obtain ⟨T, hT⟩ := (regularAlg_bijective laws).2 z
  refine ⟨T, T.2, ?_⟩
  rw [← hT]
  funext g
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

namespace OpenedCarrierData

/-- A matrix commuting with the right actions commutes with the transported right
multiplications by every vector. -/
theorem passRight_comm_of {D₁ D₂ : OpenedCarrierData laws std hV hp}
    {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ}
    (hgr : ∀ T ∈ regularAlg m laws, g * openedRight m η D₁.c T = openedRight m η D₂.c T * g)
    (z : X → ℂ) :
    g * Record.passRightAct (refRegAlgebra laws) D₁.recPass z =
      Record.passRightAct (refRegAlgebra laws) D₂.recPass z * g := by
  obtain ⟨T, hT, rfl⟩ := exists_point (laws := laws) z
  rw [← openedRight_eq_passRight D₁.c D₁.cu D₁.cu', ← openedRight_eq_passRight D₂.c D₂.cu D₂.cu']
  exact hgr T hT

/-- A left-linear matrix commutes with the left multiplications by the coordinate vectors. -/
theorem leftMul_comm_of {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {g : Matrix (X × Y') (X × Y) ℂ}
    (hgl : ∀ A ∈ regularAlg m laws, g * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = (A ⊗ₖ (1 : Matrix Y' Y' ℂ)) * g)
    (s : X) :
    g * (Record.leftMulR (refRegAlgebra laws) (Pi.single s 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (Record.leftMulR (refRegAlgebra laws) (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * g := by
  obtain ⟨T, hT, hTz⟩ := exists_point (laws := laws) (Pi.single s 1)
  rw [← hTz, leftMulR_eq_of_mem hT]
  exact hgl T hT

/-- **Maps out of the tensor comparison from a Kronecker identity**: if `χ g = g' (φ ⊗ ψ)` for the
comparisons `g`, `g'`, then `Φ ≫ χ = (φ ⊗ ψ) ≫ Φ'`. -/
theorem tensorIso_comm_of_mat (D₁ D₂ D₁' D₂' : OpenedCarrierData laws std hV hp)
    (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ))
    (c₃' : Matrix ((D₁'.Y × D₂'.Y) × X) (X × (D₁'.Y × D₂'.Y)) ℂ)
    (hc' : c₃' = successiveCarrierPassage D₁'.c D₂'.c)
    (passMul' : ∀ y' v x y'' y, ∑ t, c₃' (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃' (y₁, s) (y'', y) * c₃' (y', t) (x, y₁) * m v (t, s))
    (pass' : PassesCarrier m η c₃' (V * Vᴴ))
    (φ : D₁.letter ⟶ D₁'.letter) (ψ : D₂.letter ⟶ D₂'.letter)
    (χ : (tensor D₁ D₂ c₃ hc passMul pass).letter ⟶ (tensor D₁' D₂' c₃' hc' passMul' pass').letter)
    (H : BimCat.mat χ * tensorMapB D₁ D₂ c₃ hc passMul pass =
      tensorMapB D₁' D₂' c₃' hc' passMul' pass' * (BimCat.mat φ ⊗ₖ BimCat.mat ψ)) :
    (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ χ =
      (φ ⊗ₘ ψ) ≫ (tensorIso D₁' D₂' c₃' hc' passMul' pass').hom := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_tensorHom', mat_tensorIso_hom,
    mat_tensorIso_hom]
  unfold BimCat.tmat
  have hbal := (D₁'.letter.bim).mul_balancing_of_balanced D₂'.letter.bim
    (cornerRefFrobenius hV).toSeparability (tensorMapB D₁' D₂' c₃' hc' passMul' pass')
    (tensorMap_hbal D₁' D₂' c₃' hc' passMul' pass')
  rw [← (BimCat.bc D₁'.letter D₂'.letter).range] at hbal
  calc BimCat.mat χ * (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E)
      = BimCat.mat χ * tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E :=
        (Matrix.mul_assoc _ _ _).symm
    _ = tensorMapB D₁' D₂' c₃' hc' passMul' pass' * (BimCat.mat φ ⊗ₖ BimCat.mat ψ) *
          (BimCat.bc D₁.letter D₂.letter).E := by rw [H]
    _ = tensorMapB D₁' D₂' c₃' hc' passMul' pass' *
          ((BimCat.bc D₁'.letter D₂'.letter).E * (BimCat.bc D₁'.letter D₂'.letter).Eᴴ) *
          (BimCat.mat φ ⊗ₖ BimCat.mat ψ) * (BimCat.bc D₁.letter D₂.letter).E := by
        rw [hbal]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        exact (Matrix.mul_assoc _ _ _).symm

section Rules

variable (D₁ D₁' D₂ D₂' : OpenedCarrierData laws std hV hp)

/-- The compression `Wᴴ g W` of a left-linear matrix is `Wᴴ g W` after the projection onto the
component: `g W = W Wᴴ g W`. -/
theorem left_linear_proj {g : Matrix (X × D₁'.Y) (X × D₁.Y) ℂ}
    (hgl : ∀ A ∈ regularAlg m laws, g * (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) =
      (A ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) * g) :
    D₁'.W * (D₁'.Wᴴ * g * D₁.W) = g * D₁.W := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, W_proj, ← hgl _ hp, Matrix.mul_assoc, proj_W]

/-- **The right tensor rule on the Kronecker spaces**: the compression of `g ⊗ 1` after the
comparison is the comparison after `(Wᴴ g W) ⊗ 1`. -/
theorem tensorMap_rtensor {g : Matrix (X × D₁'.Y) (X × D₁.Y) ℂ}
    (hgl : ∀ A ∈ regularAlg m laws, g * (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) =
      (A ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) * g)
    (hgr : ∀ T ∈ regularAlg m laws, g * openedRight m η D₁.c T = openedRight m η D₁'.c T * g) :
    (Vᴴ ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)) * rtensorMat g D₂.Y *
        (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * tensorMap D₁ D₂ =
      tensorMap D₁' D₂ * ((D₁'.Wᴴ * g * D₁.W) ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) := by
  have hJ := jt_rtensor (Z := D₂.Y) (refRegAlgebra laws) D₁.recPass D₁'.recPass g
    (passRight_comm_of hgr)
  have hW : (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
      ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) =
      jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) := by
    rw [← jMat_W D₁ D₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have hR : (D₁'.W ⊗ₖ D₂.W) * ((D₁'.Wᴴ * g * D₁.W) ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) * (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, left_linear_proj D₁ D₁' hgl, Matrix.mul_one,
      Matrix.one_mul]
  unfold tensorMap
  rw [Matrix.mul_assoc _ (V ⊗ₖ _), hW, Matrix.mul_assoc (Vᴴ ⊗ₖ _), ← Matrix.mul_assoc (rtensorMat g D₂.Y)]
  change (Vᴴ ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)) *
      (rtensorMat g D₂.Y * Record.jt (refRegAlgebra laws) D₁.recPass D₂.Y * (D₁.W ⊗ₖ D₂.W)) = _
  rw [hJ, Matrix.mul_assoc _ _ ((D₁'.Wᴴ * g * D₁.W) ⊗ₖ _), hR]
  simp only [Matrix.mul_assoc]

/-- **The left tensor rule on the Kronecker spaces**: the compression of `g` moved past `Y₁` after
the comparison is the comparison after `1 ⊗ (Wᴴ g W)`. -/
theorem tensorMap_ltensor {g : Matrix (X × D₂'.Y) (X × D₂.Y) ℂ}
    (hgl : ∀ A ∈ regularAlg m laws, g * (A ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) =
      (A ⊗ₖ (1 : Matrix D₂'.Y D₂'.Y ℂ)) * g) :
    (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)) * ltensorMat D₁.c g *
        (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * tensorMap D₁ D₂ =
      tensorMap D₁ D₂' * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂'.Wᴴ * g * D₂.W)) := by
  have hJ := jt_ltensor (Y := D₂.Y) (Y' := D₂'.Y) (refRegAlgebra laws) D₁.recPass D₁.cu g
    (leftMul_comm_of hgl)
  have hW : (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
      ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) =
      jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) := by
    rw [← jMat_W D₁ D₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have hR : (D₁.W ⊗ₖ D₂'.W) * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂'.Wᴴ * g * D₂.W)) =
      ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) * (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, left_linear_proj D₂ D₂' hgl, Matrix.mul_one,
      Matrix.one_mul]
  unfold tensorMap
  rw [Matrix.mul_assoc _ (V ⊗ₖ _), hW, Matrix.mul_assoc (Vᴴ ⊗ₖ _), ← Matrix.mul_assoc (ltensorMat D₁.c g)]
  change (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)) *
      (ltensorMat D₁.recPass.c g * Record.jt (refRegAlgebra laws) D₁.recPass D₂.Y *
        (D₁.W ⊗ₖ D₂.W)) = _
  rw [hJ, Matrix.mul_assoc _ _ ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ _), hR]
  simp only [Matrix.mul_assoc]

variable (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
  (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
  (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
  (pass : PassesCarrier m η c₃ (V * Vᴴ))

/-- **(Lemma 13.25), right whiskering**: the tensor comparison intertwines `F(g) ▷ F(Y₂)` with the
compression of `g ⊗ 1`, for a matrix `g` on `K ⊗ Y₁` commuting with the left multiplications and
the right actions. -/
theorem tensorIso_rtensor
    (c₃' : Matrix ((D₁'.Y × D₂.Y) × X) (X × (D₁'.Y × D₂.Y)) ℂ)
    (hc' : c₃' = successiveCarrierPassage D₁'.c D₂.c)
    (passMul' : ∀ y' v x y'' y, ∑ t, c₃' (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃' (y₁, s) (y'', y) * c₃' (y', t) (x, y₁) * m v (t, s))
    (pass' : PassesCarrier m η c₃' (V * Vᴴ))
    {g : Matrix (X × D₁'.Y) (X × D₁.Y) ℂ}
    (hgl : ∀ A ∈ regularAlg m laws, g * (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) =
      (A ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) * g)
    (hgr : ∀ T ∈ regularAlg m laws, g * openedRight m η D₁.c T = openedRight m η D₁'.c T * g)
    (φ : D₁.letter ⟶ D₁'.letter) (hφ : BimCat.mat φ = D₁'.Wᴴ * g * D₁.W)
    (χ : (tensor D₁ D₂ c₃ hc passMul pass).letter ⟶ (tensor D₁' D₂ c₃' hc' passMul' pass').letter)
    (hχ : BimCat.mat χ = (Vᴴ ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)) *
      rtensorMat g D₂.Y * (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))) :
    (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ χ =
      (φ ▷ D₂.letter) ≫ (tensorIso D₁' D₂ c₃' hc' passMul' pass').hom := by
  refine tensorIso_comm_of_mat D₁ D₂ D₁' D₂ c₃ hc passMul pass c₃' hc' passMul' pass' φ (𝟙 _) χ ?_
  rw [hχ, hφ, BimCat.mat_id]
  exact tensorMap_rtensor D₁ D₁' D₂ hgl hgr

/-- **(Lemma 13.25), left whiskering**: the tensor comparison intertwines `F(Y₁) ◁ F(g)` with the
compression of `g` moved past `Y₁` by the passage, for a matrix `g` on `K ⊗ Y₂` commuting with the
left multiplications. -/
theorem tensorIso_ltensor
    (c₃' : Matrix ((D₁.Y × D₂'.Y) × X) (X × (D₁.Y × D₂'.Y)) ℂ)
    (hc' : c₃' = successiveCarrierPassage D₁.c D₂'.c)
    (passMul' : ∀ y' v x y'' y, ∑ t, c₃' (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃' (y₁, s) (y'', y) * c₃' (y', t) (x, y₁) * m v (t, s))
    (pass' : PassesCarrier m η c₃' (V * Vᴴ))
    {g : Matrix (X × D₂'.Y) (X × D₂.Y) ℂ}
    (hgl : ∀ A ∈ regularAlg m laws, g * (A ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) =
      (A ⊗ₖ (1 : Matrix D₂'.Y D₂'.Y ℂ)) * g)
    (φ : D₂.letter ⟶ D₂'.letter) (hφ : BimCat.mat φ = D₂'.Wᴴ * g * D₂.W)
    (χ : (tensor D₁ D₂ c₃ hc passMul pass).letter ⟶ (tensor D₁ D₂' c₃' hc' passMul' pass').letter)
    (hχ : BimCat.mat χ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)) *
      ltensorMat D₁.c g * (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))) :
    (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ χ =
      (D₁.letter ◁ φ) ≫ (tensorIso D₁ D₂' c₃' hc' passMul' pass').hom := by
  refine tensorIso_comm_of_mat D₁ D₂ D₁ D₂' c₃ hc passMul pass c₃' hc' passMul' pass' (𝟙 _) φ χ ?_
  rw [hχ, hφ, BimCat.mat_id]
  exact tensorMap_ltensor D₁ D₂ D₂' hgl

end Rules

end OpenedCarrierData

section Resolution

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ}
  (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)
  {Y₁ Y₂ Z : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Z]
  [DecidableEq Z] {P : F.Carrier Y₁} {P' : F.Carrier Y₂} (Q : F.Carrier Z)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V' * V'ᴴ))
  (pP' : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P' sort R.ι) (V' * V'ᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V' * V'ᴴ))

/-- **(Lemma 13.25) on a slot resolution, right whiskering**: `Φ_(P,Q) ≫ (Wᴴ (g ⊗ 1) W) =
(Wᴴ g W ▷ F(Q)) ≫ Φ_(P',Q)` for a matrix `g` on `K ⊗ Y` commuting with the left multiplications and
the right actions. -/
theorem carrierTensorIso_rtensor
    (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι)
      (V' * V'ᴴ))
    (pP'Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P'.tensor Q) sort R.ι)
      (V' * V'ᴴ))
    {g : Matrix (Fin k × (carrierData R P' hV' hp' pP').Y) (Fin k × (carrierData R P hV' hp' pP).Y) ℂ}
    (hgl : ∀ A ∈ R.refAlg, g * (A ⊗ₖ (1 : Matrix (carrierData R P hV' hp' pP).Y
      (carrierData R P hV' hp' pP).Y ℂ)) =
      (A ⊗ₖ (1 : Matrix (carrierData R P' hV' hp' pP').Y (carrierData R P' hV' hp' pP').Y ℂ)) * g)
    (hgr : ∀ T ∈ R.refAlg, g * openedRight (F.compMulOf sort R.ι) R.unitCol
      (carrierData R P hV' hp' pP).c T =
      openedRight (F.compMulOf sort R.ι) R.unitCol (carrierData R P' hV' hp' pP').c T * g)
    (φ : (carrierData R P hV' hp' pP).letter ⟶ (carrierData R P' hV' hp' pP').letter)
    (hφ : BimCat.mat φ = (carrierData R P' hV' hp' pP').Wᴴ * g * (carrierData R P hV' hp' pP).W)
    (χ : (carrierData R (P.tensor Q) hV' hp' pPQ).letter ⟶ (carrierData R (P'.tensor Q) hV' hp' pP'Q).letter)
    (hχ : BimCat.mat χ = (V'ᴴ ⊗ₖ (1 : Matrix ((carrierData R P' hV' hp' pP').Y × Z)
      ((carrierData R P' hV' hp' pP').Y × Z) ℂ)) * rtensorMat g Z *
      (V' ⊗ₖ (1 : Matrix ((carrierData R P hV' hp' pP).Y × Z) ((carrierData R P hV' hp' pP).Y × Z) ℂ))) :
    (carrierTensorIso R P Q hV' hp' pP pQ pPQ).hom ≫ χ =
      (φ ▷ (carrierData R Q hV' hp' pQ).letter) ≫ (carrierTensorIso R P' Q hV' hp' pP' pQ pP'Q).hom :=
  OpenedCarrierData.tensorIso_rtensor (carrierData R P hV' hp' pP) (carrierData R P' hV' hp' pP')
    (carrierData R Q hV' hp' pQ) _ (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ
    _ (CodeFamily.compPass_tensor R P' Q) (R.compPass_mul' _) pP'Q hgl hgr φ hφ χ hχ

/-- **(Lemma 13.25) on a slot resolution, left whiskering**: `Φ_(Q,P) ≫ (Wᴴ Πᴴ (1 ⊗ g) Π W) =
(F(Q) ◁ Wᴴ g W) ≫ Φ_(Q,P')` for a matrix `g` on `K ⊗ Y` commuting with the left multiplications,
`Π` the passage of the reference past `Q`. -/
theorem carrierTensorIso_ltensor
    (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι)
      (V' * V'ᴴ))
    (pQP' : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P') sort R.ι)
      (V' * V'ᴴ))
    {g : Matrix (Fin k × (carrierData R P' hV' hp' pP').Y) (Fin k × (carrierData R P hV' hp' pP).Y) ℂ}
    (hgl : ∀ A ∈ R.refAlg, g * (A ⊗ₖ (1 : Matrix (carrierData R P hV' hp' pP).Y
      (carrierData R P hV' hp' pP).Y ℂ)) =
      (A ⊗ₖ (1 : Matrix (carrierData R P' hV' hp' pP').Y (carrierData R P' hV' hp' pP').Y ℂ)) * g)
    (φ : (carrierData R P hV' hp' pP).letter ⟶ (carrierData R P' hV' hp' pP').letter)
    (hφ : BimCat.mat φ = (carrierData R P' hV' hp' pP').Wᴴ * g * (carrierData R P hV' hp' pP).W)
    (χ : (carrierData R (Q.tensor P) hV' hp' pQP).letter ⟶ (carrierData R (Q.tensor P') hV' hp' pQP').letter)
    (hχ : BimCat.mat χ = (V'ᴴ ⊗ₖ (1 : Matrix (Z × (carrierData R P' hV' hp' pP').Y)
      (Z × (carrierData R P' hV' hp' pP').Y) ℂ)) * ltensorMat (F.compPass Q sort R.ι) g *
      (V' ⊗ₖ (1 : Matrix (Z × (carrierData R P hV' hp' pP).Y) (Z × (carrierData R P hV' hp' pP).Y) ℂ))) :
    (carrierTensorIso R Q P hV' hp' pQ pP pQP).hom ≫ χ =
      ((carrierData R Q hV' hp' pQ).letter ◁ φ) ≫ (carrierTensorIso R Q P' hV' hp' pQ pP' pQP').hom :=
  OpenedCarrierData.tensorIso_ltensor (carrierData R Q hV' hp' pQ) (carrierData R P hV' hp' pP)
    (carrierData R P' hV' hp' pP') _ (CodeFamily.compPass_tensor R Q P) (R.compPass_mul' _) pQP
    _ (CodeFamily.compPass_tensor R Q P') (R.compPass_mul' _) pQP' hgl φ hφ χ hχ

end Resolution

end SymPlGH.Evaluation.Odd.Fine
