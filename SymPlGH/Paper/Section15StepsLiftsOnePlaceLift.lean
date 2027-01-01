module

public import SymPlGH.Paper.Section15StepsLiftsOnePlacePhiSquare

/-!
# Section 15.11, Lemma 15.58 (c): the passage at one place is a lift

For lifts `X^♮`, `Y^♮` at a place, the lifts of the juxtapositions `X ⊗ Y` and `Y ⊗ X` with their identifications
`U`, `V` with the products over `𝒩` (`IsProductLift`), and a map `C : X^♮ ⊗_𝒩 Y^♮ → Y^♮ ⊗_𝒩 X^♮` whose square of
`φ` against `σ : X ⊗ Y → Y ⊗ X` holds (`crossPhi_eq`), `V^* C U` satisfies the clause of `φ` of a lift of
`k^* σ j`; as `φ` determines a lift, `V^* C U` is the lift of `k^* σ j` as soon as that map has a lift.

* `phiProdPlace`, `phiProdPlace_apply`: `(φ_X ⊗ 1)(1 ⊗ φ_Y)`, as in `IsProductLift`.
* `crossPhi_prod`: the square in the coordinates of the products.
* `isLiftOf_of_crossPhi`: the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- `(φ_X ⊗ 1)(1 ⊗ φ_Y) : X ⊗ Y ⊗ M → M ⊗ X^♮ ⊗ Y^♮`, the padding of a product of two lifts (`IsProductLift`). -/
def phiProdPlace (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) :
    Matrix (Gm × (Y₁.Λ.L × Y₂.Λ.L)) ((Xo × Yo) × Gm) ℂ :=
  (Y₁.Λ.φ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ Y₂.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

theorem phiProdPlace_apply (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (m : Gm) (l : Y₁.Λ.L) (u : Y₂.Λ.L) (x : Xo) (y : Yo)
    (m'' : Gm) :
    phiProdPlace Y₁ Y₂ (m, (l, u)) ((x, y), m'') = ∑ m', Y₁.Λ.φ (m, l) (x, m') * Y₂.Λ.φ (m', u) (y, m'') := by
  unfold phiProdPlace
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, id, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- A matrix after `B ⊗ 1`, entrywise. -/
theorem mul_kron_one_entry_lift {A B Z W : Type} [Fintype W] [Fintype B] [DecidableEq B] (K : Matrix A (W × B) ℂ)
    (Bm : Matrix W Z ℂ) (a : A) (z : Z) (b : B) :
    (K * (Bm ⊗ₖ (1 : Matrix B B ℂ))) a (z, b) = ∑ w, K a (w, b) * Bm w z := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The square in the coordinates of the products**: `(1 ⊗ C)(φ_X ⊗ 1)(1 ⊗ φ_Y) = (φ_Y ⊗ 1)(1 ⊗ φ_X)(σ ⊗ 1)`. -/
theorem crossPhi_prod (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ)
    (σ : Matrix (Yo × Xo) (Xo × Yo) ℂ) (h : crossPhiL Y₁ Y₂ c = crossPhiR Y₁ Y₂ σ) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ c) * phiProdPlace Y₁ Y₂ = phiProdPlace Y₂ Y₁ * (σ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  ext a b
  obtain ⟨m, u, l⟩ := a
  obtain ⟨⟨x, y⟩, m''⟩ := b
  have e := congrFun (congrFun h ((m, u), l)) ((x, y), m'')
  simp only [crossPhiL, crossPhiR, Matrix.of_apply] at e
  have hL : (((1 : Matrix Gm Gm ℂ) ⊗ₖ c) * phiProdPlace Y₁ Y₂) (m, u, l) ((x, y), m'') =
      ∑ l', ∑ u', c (u, l) (l', u') * phiProdPlace Y₁ Y₂ (m, (l', u')) ((x, y), m'') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m (fun b _ hb => by
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg (Ne.symm hb), zero_mul, Finset.sum_const_zero])
      (by simp)]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, one_mul]
  have hR : (phiProdPlace Y₂ Y₁ * (σ ⊗ₖ (1 : Matrix Gm Gm ℂ))) (m, u, l) ((x, y), m'') =
      ∑ y', ∑ x', phiProdPlace Y₂ Y₁ (m, (u, l)) ((y', x'), m'') * σ (y', x') (x, y) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single m'' (fun b _ hb => by
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg hb, mul_zero])
      (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, mul_one]
  rw [hL, hR]
  simp only [phiProdPlace_apply]
  convert e using 1
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The passage at one place is the lift** (Lemma 15.58 (c), last step): if `(1 ⊗ C)(φ_X ⊗ 1)(1 ⊗ φ_Y) =
(φ_Y ⊗ 1)(1 ⊗ φ_X)(σ ⊗ 1)` and `k^* σ j` has a lift between the lifts of the juxtapositions, then `V^* C U` is that
lift, `φ` determining a lift. -/
theorem isLiftOf_of_crossPhi (hpc : IsPlace M sort pc) {X3 X4 : Type} [Fintype X3] [DecidableEq X3] [Fintype X4]
    [DecidableEq X4]
    {c3 : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × X3)
      (X3 × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {c4 : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × X4)
      (X4 × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY)
    (Y₃ : PlaceLift (M := M) (sort := sort) (pc := pc) X3 c3) (Y₄ : PlaceLift (M := M) (sort := sort) (pc := pc) X4 c4)
    (j : Matrix (Xo × Yo) X3 ℂ) (k : Matrix (Yo × Xo) X4 ℂ) (hj : jᴴ * j = 1) (hk : kᴴ * k = 1) (hk' : k * kᴴ = 1)
    (U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₃.Λ.L ℂ) (V : Matrix (Y₂.Λ.L × Y₁.Λ.L) Y₄.Λ.L ℂ)
    (hU : IsProductLift Y₁ Y₂ Y₃ j U) (hV : IsProductLift Y₂ Y₁ Y₄ k V)
    (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) (σ : Matrix (Yo × Xo) (Xo × Yo) ℂ)
    (hsq : ((1 : Matrix Gm Gm ℂ) ⊗ₖ c) * phiProdPlace Y₁ Y₂ = phiProdPlace Y₂ Y₁ * (σ ⊗ₖ (1 : Matrix Gm Gm ℂ)))
    (Fl : Matrix Y₄.Λ.L Y₃.Λ.L ℂ) (hFl : IsLiftOf Y₃ Y₄ (kᴴ * σ * j) Fl) :
    IsLiftOf Y₃ Y₄ (kᴴ * σ * j) (Vᴴ * c * U) := by
  have hU3 : ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * Y₃.Λ.φ = phiProdPlace Y₁ Y₂ * (j ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    have e := hU.2.2.2.2.2.1
    rw [show phiProdPlace Y₁ Y₂ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * Y₃.Λ.φ * (jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) from e.symm,
      Matrix.mul_assoc _ (jᴴ ⊗ₖ _), ← Matrix.mul_kronecker_mul, hj, Matrix.mul_one, Matrix.one_kronecker_one,
      Matrix.mul_one]
  have hV4 : Y₄.Λ.φ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ Vᴴ) * phiProdPlace Y₂ Y₁ * (k ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    have e := hV.2.2.2.2.2.1
    rw [show phiProdPlace Y₂ Y₁ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ V) * Y₄.Λ.φ * (kᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) from e.symm]
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hV.1, Matrix.one_kronecker_one, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hk, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]
  have key : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Vᴴ * c * U)) * Y₃.Λ.φ =
      Y₄.Λ.φ * ((kᴴ * σ * j) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    rw [hV4]
    have e1 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (Vᴴ * c * U) =
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ Vᴴ) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ c) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    have e2 : (k ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((kᴴ * σ * j) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
        (σ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (j ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hk', Matrix.one_mul]
    rw [e1, Matrix.mul_assoc, hU3, ← Matrix.mul_assoc, Matrix.mul_assoc _ ((1 : Matrix Gm Gm ℂ) ⊗ₖ c), hsq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kᴴ σ j, e2]
  have hφ := hFl.2.1
  have heq : Fl = Vᴴ * c * U :=
    cancel_phi Y₃.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y₃) (by rw [← hφ, key])
  rw [← heq]
  exact hFl

end SymPlGH.Paper.Section15Steps
