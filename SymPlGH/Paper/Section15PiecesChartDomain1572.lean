module

public import SymPlGH.Algebra.SuperStar.Chart
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra
public import SymPlGH.Algebra.SuperStar.SeparabilityTensor
public import SymPlGH.Paper.Section15CentreProduct
public import SymPlGH.Paper.Section15FrobeniusOfSpecial
public import SymPlGH.Paper.Section15GradeZeroOnes
public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15BundlesWithProductsLaws
public import SymPlGH.Paper.Section15BundlesCentreProducts
public import SymPlGH.Paper.Section15CentreInPairsLaws
public import SymPlGH.Paper.Section15BundlesLiftedHoms
public import SymPlGH.Paper.Section15BundlesCodeHoms
public import SymPlGH.Paper.Section15BundlesObjectCarrier

/-!
# The domain of the chart of a piece, and the graded simplicity of its two summands (Lemma 15.72, Step 8)

The chart `ch` of a cut piece is defined on the product `𝖠` of the two numbered summands `𝔄_i` and `𝔄_j` of the
grade-zero algebra, the first with the opposite product. In signed coordinates `𝖠` is the graded tensor product of
two graded-simple algebras; Step 8 uses that it is graded-simple, and that an even idempotent of it whose two
multiplications agree is `0` or `1`.

* `gLeft B B' x y`, `gRight B B' x y`: the left and the right multiplication by `x ⊗ y` in the graded product of `B`
  with the super-opposite of `B'` (`GradedStarBimodule.gprod`), as matrices on the coordinates of `B ⊗ B'`
  (`gLeft_mulVec_vecTensor`, `gRight_mulVec_vecTensor`); `gParity B B'`, its parity `γ ⊗ γ'`.
* `IsGradedTensorIdeal`: a graded two-sided ideal of this product.
* `gradedTensor_gradedSimple`: **the graded product of two graded-simple algebras is graded-simple**: its graded
  two-sided ideals are `⊥` and `⊤`. The left and the graded right multiplications of a graded-simple algebra
  generate all its linear maps (the chart is onto), so those of the product generate all linear maps of the product.
* `gradedTensor_centralIdem`: **an even idempotent whose two multiplications agree is `0` or the unit**.

Paper: Lemma 15.72 (Step 8, the product of the two actions; Step 9, the chart is onto); Lemma 15.17 (Step C).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker

/-! ### The multiplications of a superalgebra as matrices -/

section Mats

variable {A : FinSuperStarAlgebra}

/-- The projection onto the even part, as a matrix. -/
def gEvMat (A : FinSuperStarAlgebra) : Matrix (Fin A.N) (Fin A.N) ℂ := (1 / 2 : ℂ) • (1 + A.γ)

/-- The projection onto the odd part, as a matrix. -/
def gOdMat (A : FinSuperStarAlgebra) : Matrix (Fin A.N) (Fin A.N) ℂ := (1 / 2 : ℂ) • (1 - A.γ)

theorem evMat_mulVec (x : Fin A.N → ℂ) : gEvMat A *ᵥ x = A.ev x := by
  simp only [gEvMat, ev, smul_mulVec, add_mulVec, one_mulVec]

theorem odMat_mulVec (x : Fin A.N → ℂ) : gOdMat A *ᵥ x = A.od x := by
  simp only [gOdMat, od, smul_mulVec, sub_mulVec, one_mulVec]

theorem evMat_add_odMat : gEvMat A + gOdMat A = 1 := by
  simp only [gEvMat, gOdMat, ← smul_add]
  rw [show (1 + A.γ) + (1 - A.γ) = (2 : ℂ) • (1 : Matrix (Fin A.N) (Fin A.N) ℂ) by
    rw [two_smul]; abel, smul_smul]
  norm_num

theorem evMat_sub_odMat : gEvMat A - gOdMat A = A.γ := by
  simp only [gEvMat, gOdMat, ← smul_sub]
  rw [show (1 + A.γ) - (1 - A.γ) = (2 : ℂ) • A.γ by rw [two_smul]; abel, smul_smul]
  norm_num

theorem gt_gam_gam : A.γ * A.γ = 1 := A.γ_invol

theorem gt_leftMat_rightMat_comm (x y : Fin A.N → ℂ) :
    A.leftMat x * A.rightMat y = A.rightMat y * A.leftMat x := (regular A).comm x y

theorem gt_gam_leftMat (x : Fin A.N → ℂ) : A.γ * A.leftMat x = A.leftMat (A.γ *ᵥ x) * A.γ :=
  GradedStarBimodule.Γ_left (Y := regular A) x

theorem gt_gam_rightMat (y : Fin A.N → ℂ) : A.γ * A.rightMat y = A.rightMat (A.γ *ᵥ y) * A.γ :=
  GradedStarBimodule.Γ_right (Y := regular A) y

theorem gt_rightMat_unit : A.rightMat A.u = 1 := (regular A).right_one

theorem gt_leftMat_unit : A.leftMat A.u = 1 := (regular A).left_one

theorem gt_gam_rightMat_ev (y : Fin A.N → ℂ) : A.γ * A.rightMat (A.ev y) = A.rightMat (A.ev y) * A.γ := by
  rw [gt_gam_rightMat, γ_ev]

theorem gt_gam_rightMat_od (y : Fin A.N → ℂ) : A.γ * A.rightMat (A.od y) = -(A.rightMat (A.od y) * A.γ) := by
  rw [gt_gam_rightMat, γ_od, map_neg, Matrix.neg_mul]

theorem gt_gam_leftMat_gam (b : Fin A.N → ℂ) : A.γ * A.leftMat (A.γ *ᵥ b) = A.leftMat b * A.γ := by
  rw [gt_gam_leftMat, γ_γ]

theorem gt_gam_rightMat_gam (b : Fin A.N → ℂ) : A.γ * A.rightMat (A.γ *ᵥ b) = A.rightMat b * A.γ := by
  rw [gt_gam_rightMat, γ_γ]

theorem gam_evMat : A.γ * gEvMat A = gEvMat A := by
  simp only [gEvMat, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, gt_gam_gam, add_comm]

theorem gam_odMat : A.γ * gOdMat A = -gOdMat A := by
  simp only [gOdMat, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, gt_gam_gam, ← smul_neg, neg_sub]

theorem evMat_R_ev (y : Fin A.N → ℂ) :
    gEvMat A * A.rightMat (A.ev y) = A.rightMat (A.ev y) * gEvMat A := by
  simp only [gEvMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, gt_gam_rightMat_ev]

theorem odMat_R_ev (y : Fin A.N → ℂ) :
    gOdMat A * A.rightMat (A.ev y) = A.rightMat (A.ev y) * gOdMat A := by
  simp only [gOdMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, gt_gam_rightMat_ev]

theorem evMat_R_od (y : Fin A.N → ℂ) :
    gEvMat A * A.rightMat (A.od y) = A.rightMat (A.od y) * gOdMat A := by
  rw [gEvMat, gOdMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, gt_gam_rightMat_od,
    Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]

theorem odMat_R_od (y : Fin A.N → ℂ) :
    gOdMat A * A.rightMat (A.od y) = A.rightMat (A.od y) * gEvMat A := by
  simp only [gEvMat, gOdMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, gt_gam_rightMat_od, sub_neg_eq_add]

theorem evMat_gam : gEvMat A * A.γ = gEvMat A := by
  simp only [gEvMat, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, gt_gam_gam, add_comm]

theorem odMat_gam : gOdMat A * A.γ = -gOdMat A := by
  simp only [gOdMat, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, gt_gam_gam, ← smul_neg, neg_sub]

end Mats

/-! ### The graded product of `B` with the super-opposite of `B'` -/

section GradedTensor

variable (B B' : FinSuperStarAlgebra)

/-- **The left multiplication by `x ⊗ y`** in the graded product of `B` with the super-opposite of `B'`, on the
coordinates of `B ⊗ B'`: `x' ⊗ y' ↦ x x' ⊗ y' (ev y) + x (γ x') ⊗ (γ y') (od y)` (`gLeft_mulVec_vecTensor`). -/
def gLeft (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ :=
  B.leftMat x ⊗ₖ B'.rightMat (gEvMat B' *ᵥ y) + (B.leftMat x * B.γ) ⊗ₖ (B'.rightMat (gOdMat B' *ᵥ y) * B'.γ)

/-- **The right multiplication by `x' ⊗ y'`** in the graded product of `B` with the super-opposite of `B'`:
`x ⊗ y ↦ x x' ⊗ y' (ev y) + x (γ x') ⊗ (γ y') (od y)` (`gRight_mulVec_vecTensor`). -/
def gRight (x' : Fin B.N → ℂ) (y' : Fin B'.N → ℂ) : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ :=
  B.rightMat x' ⊗ₖ (B'.leftMat y' * gEvMat B') + B.rightMat (B.γ *ᵥ x') ⊗ₖ (B'.leftMat (B'.γ *ᵥ y') * gOdMat B')

/-- **The parity of the graded product**, `γ ⊗ γ'`. -/
def gParity : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ := B.γ ⊗ₖ B'.γ

variable {B B'}

theorem gLeft_mulVec_vecTensor (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) (x' : Fin B.N → ℂ) (y' : Fin B'.N → ℂ) :
    gLeft B B' x y *ᵥ vecTensor x' y' = GradedStarBimodule.gprod B B' x y x' y' := by
  rw [gLeft, add_mulVec, kron_mulVec_vecTensor, kron_mulVec_vecTensor, ← mulVec_mulVec, ← mulVec_mulVec,
    leftMat_mulVec, rightMat_mulVec, leftMat_mulVec, rightMat_mulVec, evMat_mulVec, odMat_mulVec]
  rfl

theorem gRight_mulVec_vecTensor (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) (x' : Fin B.N → ℂ) (y' : Fin B'.N → ℂ) :
    gRight B B' x' y' *ᵥ vecTensor x y = GradedStarBimodule.gprod B B' x y x' y' := by
  rw [gRight, add_mulVec, kron_mulVec_vecTensor, kron_mulVec_vecTensor, ← mulVec_mulVec, ← mulVec_mulVec,
    rightMat_mulVec, leftMat_mulVec, rightMat_mulVec, leftMat_mulVec, evMat_mulVec, odMat_mulVec]
  rfl

/-- **The left and the right multiplications commute** (associativity of the graded product). -/
theorem gLeft_gRight_comm (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) (a : Fin B.N → ℂ) (b : Fin B'.N → ℂ) :
    gLeft B B' x y * gRight B B' a b = gRight B B' a b * gLeft B B' x y := by
  simp only [gLeft, gRight, evMat_mulVec, odMat_mulVec, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul]
  set L := B.leftMat x
  set Ra := B.rightMat a
  set Rg := B.rightMat (B.γ *ᵥ a)
  set Re := B'.rightMat (B'.ev y)
  set Ro := B'.rightMat (B'.od y)
  set Lb := B'.leftMat b
  set Lg := B'.leftMat (B'.γ *ᵥ b)
  have c1 : L * Ra = Ra * L := gt_leftMat_rightMat_comm x a
  have c2 : L * Rg = Rg * L := gt_leftMat_rightMat_comm x _
  have c3 : Re * Lb = Lb * Re := (gt_leftMat_rightMat_comm b _).symm
  have c4 : Ro * Lb = Lb * Ro := (gt_leftMat_rightMat_comm b _).symm
  have c3' : Re * Lg = Lg * Re := (gt_leftMat_rightMat_comm _ _).symm
  have c4' : Ro * Lg = Lg * Ro := (gt_leftMat_rightMat_comm _ _).symm
  have gRa : B.γ * Ra = Rg * B.γ := gt_gam_rightMat a
  have gRg : B.γ * Rg = Ra * B.γ := gt_gam_rightMat_gam a
  have gLb : B'.γ * Lb = Lg * B'.γ := gt_gam_leftMat b
  have gLg : B'.γ * Lg = Lb * B'.γ := gt_gam_leftMat_gam b
  have t1 : Re * (Lb * gEvMat B') = Lb * gEvMat B' * Re := by
    rw [← Matrix.mul_assoc, c3, Matrix.mul_assoc, Matrix.mul_assoc, evMat_R_ev]
  have t2 : Re * (Lg * gOdMat B') = Lg * gOdMat B' * Re := by
    rw [← Matrix.mul_assoc, c3', Matrix.mul_assoc, Matrix.mul_assoc, odMat_R_ev]
  have t3a : L * B.γ * Ra = Rg * (L * B.γ) := by
    rw [Matrix.mul_assoc, gRa, ← Matrix.mul_assoc, c2, Matrix.mul_assoc]
  have t3b : Ro * B'.γ * (Lb * gEvMat B') = Lg * gOdMat B' * (Ro * B'.γ) := by
    have l : Ro * B'.γ * (Lb * gEvMat B') = Lg * (Ro * gEvMat B') := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B'.γ, gLb, Matrix.mul_assoc, gam_evMat, ← Matrix.mul_assoc, c4',
        Matrix.mul_assoc]
    have r : Lg * gOdMat B' * (Ro * B'.γ) = Lg * (Ro * gEvMat B') := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gOdMat B'), odMat_R_od, Matrix.mul_assoc, evMat_gam]
    rw [l, r]
  have t4a : L * B.γ * Rg = Ra * (L * B.γ) := by
    rw [Matrix.mul_assoc, gRg, ← Matrix.mul_assoc, c1, Matrix.mul_assoc]
  have t4b : Ro * B'.γ * (Lg * gOdMat B') = Lb * gEvMat B' * (Ro * B'.γ) := by
    have l : Ro * B'.γ * (Lg * gOdMat B') = -(Lb * (Ro * gOdMat B')) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B'.γ, gLg, Matrix.mul_assoc, gam_odMat, Matrix.mul_neg,
        Matrix.mul_neg, ← Matrix.mul_assoc, c4, Matrix.mul_assoc]
    have r : Lb * gEvMat B' * (Ro * B'.γ) = -(Lb * (Ro * gOdMat B')) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gEvMat B'), evMat_R_od, Matrix.mul_assoc, odMat_gam,
        Matrix.mul_neg, Matrix.mul_neg]
    rw [l, r]
  rw [c1, c2, t1, t2, t3a, t3b, t4a, t4b]
  abel

/-- The parity conjugates the left multiplication by `x ⊗ y` into that by `γ x ⊗ γ y`. -/
theorem gParity_gLeft (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) :
    gParity B B' * gLeft B B' x y * gParity B B' = gLeft B B' (B.γ *ᵥ x) (B'.γ *ᵥ y) := by
  simp only [gParity, gLeft, evMat_mulVec, odMat_mulVec, ev_γ, od_γ, map_neg, Matrix.add_mul, Matrix.mul_add,
    ← mul_kronecker_mul]
  congr 1
  · rw [gt_gam_leftMat, Matrix.mul_assoc, gt_gam_gam, Matrix.mul_one, gt_gam_rightMat_ev, Matrix.mul_assoc, gt_gam_gam,
      Matrix.mul_one]
  · rw [← Matrix.mul_assoc B.γ, gt_gam_leftMat, Matrix.mul_assoc, Matrix.mul_assoc, gt_gam_gam, Matrix.mul_one,
      ← Matrix.mul_assoc B'.γ, gt_gam_rightMat_od, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      gt_gam_gam, Matrix.mul_one, Matrix.neg_mul]

/-! ### Graded ideals -/

/-- **A graded two-sided ideal** of the graded product of `B` with the super-opposite of `B'`: a subspace of the
coordinates of `B ⊗ B'` stable under the left and the right multiplications by every `x ⊗ y` and under the parity. -/
def IsGradedTensorIdeal (I : Submodule ℂ (Fin B.N × Fin B'.N → ℂ)) : Prop :=
  (∀ x y, ∀ w ∈ I, gLeft B B' x y *ᵥ w ∈ I) ∧ (∀ x y, ∀ w ∈ I, gRight B B' x y *ᵥ w ∈ I) ∧
    ∀ w ∈ I, gParity B B' *ᵥ w ∈ I

/-- The operators that keep a subspace. -/
def gt_stabAlg {ι : Type} [Fintype ι] [DecidableEq ι] (I : Submodule ℂ (ι → ℂ)) :
    Subalgebra ℂ (Matrix ι ι ℂ) where
  carrier := {X | ∀ w ∈ I, X *ᵥ w ∈ I}
  mul_mem' {X Y} hX hY w hw := by rw [← mulVec_mulVec]; exact hX _ (hY w hw)
  add_mem' {X Y} hX hY w hw := by rw [add_mulVec]; exact I.add_mem (hX w hw) (hY w hw)
  algebraMap_mem' c w hw := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact I.smul_mem c hw

theorem gt_kron_one_mul {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (X Y : Matrix m m ℂ) :
    (X * Y) ⊗ₖ (1 : Matrix n n ℂ) = (X ⊗ₖ 1) * (Y ⊗ₖ 1) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem gt_one_kron_mul {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] (X Y : Matrix n n ℂ) :
    (1 : Matrix m m ℂ) ⊗ₖ (X * Y) = (1 ⊗ₖ X) * (1 ⊗ₖ Y) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem gt_sum_kron {κ m n : Type} (s : Finset κ) (X : κ → Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (∑ i ∈ s, X i) ⊗ₖ Y = ∑ i ∈ s, X i ⊗ₖ Y := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

theorem gt_kron_sum {κ m n : Type} (s : Finset κ) (X : Matrix m m ℂ) (Y : κ → Matrix n n ℂ) :
    X ⊗ₖ (∑ i ∈ s, Y i) = ∑ i ∈ s, X ⊗ₖ Y i := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

theorem gt_kron_add_neg_kron {m n : Type} (X : Matrix m m ℂ) (P Q : Matrix n n ℂ) :
    X ⊗ₖ P + (-X) ⊗ₖ Q = X ⊗ₖ (P - Q) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.add_apply, kronecker_apply, Matrix.neg_apply, Matrix.sub_apply]
  ring

theorem gt_kron_add_kron_neg {m n : Type} (X : Matrix m m ℂ) (P Q : Matrix n n ℂ) :
    X ⊗ₖ P + X ⊗ₖ (-Q) = X ⊗ₖ (P - Q) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.add_apply, kronecker_apply, Matrix.neg_apply, Matrix.sub_apply]
  ring

/-- **The graded product of two graded-simple algebras is graded-simple** (Lemma 15.72, Step 9; Lemma 15.17,
Step C): the left and the graded right multiplications of each factor generate all its linear maps, so the
multiplications of the product and its parity generate all linear maps of the product, and a graded two-sided ideal
is `⊥` or `⊤`. -/
theorem gradedTensor_gradedSimple (hB : B.GradedSimple) (hB' : B'.GradedSimple)
    (I : Submodule ℂ (Fin B.N × Fin B'.N → ℂ)) (hI : IsGradedTensorIdeal I) : I = ⊥ ∨ I = ⊤ := by
  obtain ⟨hl, hr, hp⟩ := hI
  set S := gt_stabAlg I
  have hL : ∀ x y, gLeft B B' x y ∈ S := fun x y w hw => hl x y w hw
  have hR : ∀ x y, gRight B B' x y ∈ S := fun x y w hw => hr x y w hw
  have hG : gParity B B' ∈ S := fun w hw => hp w hw
  -- the first factor
  have hLx : ∀ x, B.leftMat x ⊗ₖ (1 : Matrix (Fin B'.N) (Fin B'.N) ℂ) ∈ S := by
    intro x
    have h := hL x B'.u
    simpa only [gLeft, evMat_mulVec, odMat_mulVec, ev_of_even γ_u, od_of_even γ_u, gt_rightMat_unit, map_zero,
      Matrix.zero_mul, kronecker_zero, add_zero] using h
  have hRe : ∀ a, B.rightMat (B.ev a) ⊗ₖ (1 : Matrix (Fin B'.N) (Fin B'.N) ℂ) ∈ S := by
    intro a
    have h := hR (B.ev a) B'.u
    simp only [gRight, γ_ev, γ_u, gt_leftMat_unit, Matrix.one_mul, ← kronecker_add, evMat_add_odMat] at h
    exact h
  have hRo : ∀ a, (B.rightMat (B.od a) * B.γ) ⊗ₖ (1 : Matrix (Fin B'.N) (Fin B'.N) ℂ) ∈ S := by
    intro a
    have h := hR (B.od a) B'.u
    simp only [gRight, γ_od, γ_u, gt_leftMat_unit, Matrix.one_mul, map_neg] at h
    rw [gt_kron_add_neg_kron, evMat_sub_odMat] at h
    have h2 := S.mul_mem h hG
    rwa [gParity, ← mul_kronecker_mul, gt_gam_gam] at h2
  have hΦ : ∀ x y, (regular B).Φ x y ⊗ₖ (1 : Matrix (Fin B'.N) (Fin B'.N) ℂ) ∈ S := by
    intro x y
    rw [regular_Φ, add_kronecker, gt_kron_one_mul, Matrix.mul_assoc, gt_kron_one_mul]
    exact S.add_mem (S.mul_mem (hLx x) (hRe y)) (S.mul_mem (hLx x) (hRo y))
  have hM : ∀ M : Matrix (Fin B.N) (Fin B.N) ℂ, M ⊗ₖ (1 : Matrix (Fin B'.N) (Fin B'.N) ℂ) ∈ S := by
    intro M
    obtain ⟨v, rfl⟩ := chart_surjective_of_supercentreScalar (supercentreScalar_of_gradedSimple hB) M
    rw [chart_apply, gt_sum_kron]
    exact S.sum_mem fun ij _ => by rw [smul_kronecker]; exact S.smul_mem (hΦ _ _) _
  -- the second factor
  have hΓ' : (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B'.γ ∈ S := by
    have h := S.mul_mem hG (hM B.γ)
    rwa [gParity, ← mul_kronecker_mul, gt_gam_gam, Matrix.mul_one] at h
  have hL'e : ∀ b, (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B'.leftMat (B'.ev b) ∈ S := by
    intro b
    have h := hR B.u (B'.ev b)
    simp only [gRight, γ_ev, γ_u, gt_rightMat_unit, ← Matrix.mul_add, ← kronecker_add, evMat_add_odMat,
      Matrix.mul_one] at h
    exact h
  have hL'o : ∀ b, (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B'.leftMat (B'.od b) ∈ S := by
    intro b
    have h := hR B.u (B'.od b)
    simp only [gRight, γ_od, γ_u, gt_rightMat_unit, map_neg, Matrix.neg_mul] at h
    rw [gt_kron_add_kron_neg, ← Matrix.mul_sub, evMat_sub_odMat] at h
    have h2 := S.mul_mem h hΓ'
    rw [← mul_kronecker_mul] at h2
    simpa only [Matrix.mul_assoc, gt_gam_gam, Matrix.one_mul, Matrix.mul_one] using h2
  have hL' : ∀ b, (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B'.leftMat b ∈ S := by
    intro b
    rw [← ev_add_od b, map_add, kronecker_add]
    exact S.add_mem (hL'e b) (hL'o b)
  have hR'e : ∀ c, (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B'.rightMat (B'.ev c) ∈ S := by
    intro c
    have h := hL B.u (B'.ev c)
    simpa only [gLeft, evMat_mulVec, odMat_mulVec, ev_ev, od_ev, gt_leftMat_unit, map_zero, Matrix.zero_mul,
      kronecker_zero, add_zero] using h
  have hR'o : ∀ c, (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B'.rightMat (B'.od c) ∈ S := by
    intro c
    have h := hL B.u (B'.od c)
    simp only [gLeft, evMat_mulVec, odMat_mulVec, ev_od, od_od, gt_leftMat_unit, map_zero, kronecker_zero,
      zero_add, Matrix.one_mul] at h
    have h2 := S.mul_mem (S.mul_mem (hM B.γ) h) hΓ'
    rw [← mul_kronecker_mul, ← mul_kronecker_mul] at h2
    simpa only [Matrix.mul_assoc, gt_gam_gam, Matrix.one_mul, Matrix.mul_one] using h2
  have hΦ' : ∀ x y, (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ (regular B').Φ x y ∈ S := by
    intro x y
    rw [regular_Φ, kronecker_add, gt_one_kron_mul, Matrix.mul_assoc, gt_one_kron_mul, gt_one_kron_mul]
    exact S.add_mem (S.mul_mem (hL' x) (hR'e y)) (S.mul_mem (hL' x) (S.mul_mem (hR'o y) hΓ'))
  have hN : ∀ N : Matrix (Fin B'.N) (Fin B'.N) ℂ, (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ N ∈ S := by
    intro N
    obtain ⟨v, rfl⟩ := chart_surjective_of_supercentreScalar (supercentreScalar_of_gradedSimple hB') N
    rw [chart_apply, gt_kron_sum]
    exact S.sum_mem fun ij _ => by rw [kronecker_smul]; exact S.smul_mem (hΦ' _ _) _
  -- every matrix
  have hAll : ∀ X : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ, X ∈ S := by
    intro X
    rw [matrix_eq_sum_single X]
    refine S.sum_mem fun p _ => S.sum_mem fun q _ => ?_
    have e : single p q (X p q) = X p q • (single p.1 q.1 (1 : ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ)) := by
      rw [single_kronecker_single, mul_one, smul_single, smul_eq_mul, mul_one]
    rw [e]
    refine S.smul_mem ?_ _
    have e2 : single p.1 q.1 (1 : ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ) =
        (single p.1 q.1 (1 : ℂ) ⊗ₖ (1 : Matrix (Fin B'.N) (Fin B'.N) ℂ)) *
          ((1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e2]
    exact S.mul_mem (hM _) (hN _)
  -- the ideal is `⊥` or `⊤`
  by_cases hI0 : I = ⊥
  · exact Or.inl hI0
  right
  obtain ⟨w, hwI, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw0 (funext hc)
  rw [eq_top_iff]
  intro t _
  let M : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ := Matrix.of fun i j => if j = k then t i / w k else 0
  have hMw : M *ᵥ w = t := by
    funext i
    simp only [M, mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp only [↓reduceIte]
    field_simp
  rw [← hMw]
  exact hAll M w hwI

/-! ### Even central idempotents -/

variable (B B') in
/-- **The left multiplication by an element `z`** of the graded product, by bilinearity. -/
def gMulL (z : Fin B.N × Fin B'.N → ℂ) : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ :=
  ∑ p, z p • gLeft B B' (Pi.single p.1 1) (Pi.single p.2 1)

variable (B B') in
/-- **The right multiplication by an element `z`** of the graded product, by bilinearity. -/
def gMulR (z : Fin B.N × Fin B'.N → ℂ) : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ :=
  ∑ p, z p • gRight B B' (Pi.single p.1 1) (Pi.single p.2 1)

variable (B B') in
/-- The left multiplication by `x ⊗ y`, bilinear in `x` and `y`. -/
def gLeftBil : (Fin B.N → ℂ) →ₗ[ℂ] (Fin B'.N → ℂ) →ₗ[ℂ] Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ :=
  LinearMap.mk₂ ℂ (gLeft B B')
    (fun x x' y => by simp only [gLeft, map_add, Matrix.add_mul, add_kronecker]; abel)
    (fun c x y => by simp only [gLeft, map_smul, Matrix.smul_mul, smul_kronecker, smul_add])
    (fun x y y' => by simp only [gLeft, mulVec_add, map_add, Matrix.add_mul, kronecker_add]; abel)
    (fun c x y => by simp only [gLeft, mulVec_smul, map_smul, Matrix.smul_mul, kronecker_smul, smul_add])

variable (B B') in
/-- The left multiplication by an element, linear in the element. -/
def gMulLLin : (Fin B.N × Fin B'.N → ℂ) →ₗ[ℂ] Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ where
  toFun := gMulL B B'
  map_add' z z' := by simp only [gMulL, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by simp only [gMulL, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Every vector of `B ⊗ B'` is the combination of the pure tensors of basis vectors. -/
theorem vec_eq_sum_vecTensor (z : Fin B.N × Fin B'.N → ℂ) :
    z = ∑ p, z p • vecTensor (Pi.single p.1 (1 : ℂ) : Fin B.N → ℂ) (Pi.single p.2 (1 : ℂ) : Fin B'.N → ℂ) := by
  funext q
  rw [Finset.sum_apply, Finset.sum_eq_single q (fun p _ hp => ?_) (by simp)]
  · simp [vecTensor]
  · have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
    simp only [Pi.smul_apply, vecTensor, Pi.single_apply, smul_eq_mul]
    by_cases h1 : q.1 = p.1
    · simp [h1, show ¬ q.2 = p.2 from fun h2 => hne ⟨h1, h2⟩]
    · simp [h1]

theorem gLeft_eq_sum (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) :
    gLeft B B' x y = ∑ i, ∑ j, (x i * y j) • gLeft B B' (Pi.single i 1) (Pi.single j 1) := by
  have e : gLeft B B' x y = gLeftBil B B' x y := rfl
  rw [e]
  conv_lhs => rw [vec_eq_sum_single x, vec_eq_sum_single y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

/-- The left multiplication by a pure tensor is `gLeft`. -/
theorem gMulL_vecTensor (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) : gMulL B B' (vecTensor x y) = gLeft B B' x y := by
  rw [gLeft_eq_sum, gMulL, Fintype.sum_prod_type]
  rfl

theorem gParity_mulVec_vecTensor (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) :
    gParity B B' *ᵥ vecTensor x y = vecTensor (B.γ *ᵥ x) (B'.γ *ᵥ y) := kron_mulVec_vecTensor _ _ _ _

theorem gParity_mul_self : gParity B B' * gParity B B' = 1 := by
  rw [gParity, ← mul_kronecker_mul, gt_gam_gam, gt_gam_gam, one_kronecker_one]

/-- The parity conjugates the left multiplication by `z` into that by its parity image. -/
theorem gParity_gMulL (z : Fin B.N × Fin B'.N → ℂ) :
    gParity B B' * gMulL B B' z * gParity B B' = gMulL B B' (gParity B B' *ᵥ z) := by
  have e : gMulL B B' (gParity B B' *ᵥ z) = gMulLLin B B' (gParity B B' *ᵥ z) := rfl
  conv_rhs => rw [e, vec_eq_sum_vecTensor z]
  simp only [mulVec_sum, mulVec_smul, gParity_mulVec_vecTensor, map_sum, map_smul]
  simp only [gMulL, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, gParity_gLeft]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = z p • gMulL B B' _
  rw [gMulL_vecTensor]

theorem gLeft_mulVec_unit (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) :
    gLeft B B' x y *ᵥ vecTensor B.u B'.u = vecTensor x y := by
  rw [gLeft_mulVec_vecTensor, GradedStarBimodule.gprod]
  simp only [γ_u, mul_one', one_mul']
  rw [← vecTensor_add_right, ev_add_od]

/-- The left multiplication by `z` sends the unit to `z`. -/
theorem gMulL_mulVec_unit (z : Fin B.N × Fin B'.N → ℂ) : gMulL B B' z *ᵥ vecTensor B.u B'.u = z := by
  rw [gMulL, sum_mulVec]
  simp only [smul_mulVec, gLeft_mulVec_unit]
  exact (vec_eq_sum_vecTensor z).symm

/-- **An even idempotent whose two multiplications agree is `0` or the unit** (Lemma 15.72, Step 8: the element
`z₁` of the product of the two summands): in a graded-simple algebra the elements whose left and right
multiplications agree are spanned by `1` (and, for a Clifford factor, the odd generator), and the even idempotents
among them are `0` and `1`. -/
theorem gradedTensor_centralIdem (hB : B.GradedSimple) (hB' : B'.GradedSimple) (z : Fin B.N × Fin B'.N → ℂ)
    (heven : gParity B B' *ᵥ z = z) (hc : gMulL B B' z = gMulR B B' z) (hzz : gMulL B B' z *ᵥ z = z) :
    z = 0 ∨ z = vecTensor B.u B'.u := by
  let I : Submodule ℂ (Fin B.N × Fin B'.N → ℂ) :=
    { carrier := {w | gMulL B B' z *ᵥ w = w}
      add_mem' := fun {w w'} hw hw' => by
        change gMulL B B' z *ᵥ (w + w') = w + w'
        rw [mulVec_add, hw, hw']
      zero_mem' := by
        change gMulL B B' z *ᵥ 0 = 0
        rw [mulVec_zero]
      smul_mem' := fun c w hw => by
        change gMulL B B' z *ᵥ (c • w) = c • w
        rw [mulVec_smul, hw] }
  have memI : ∀ w, w ∈ I ↔ gMulL B B' z *ᵥ w = w := fun w => Iff.rfl
  have cL : ∀ x y, gMulL B B' z * gLeft B B' x y = gLeft B B' x y * gMulL B B' z := by
    intro x y
    rw [hc, gMulR, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, gLeft_gRight_comm]
  have cR : ∀ x y, gMulL B B' z * gRight B B' x y = gRight B B' x y * gMulL B B' z := by
    intro x y
    rw [gMulL, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, gLeft_gRight_comm]
  have hconj : gParity B B' * gMulL B B' z * gParity B B' = gMulL B B' z := by
    rw [gParity_gMulL, heven]
  have cG : gMulL B B' z * gParity B B' = gParity B B' * gMulL B B' z := by
    calc gMulL B B' z * gParity B B' = gParity B B' * gMulL B B' z * gParity B B' * gParity B B' := by rw [hconj]
      _ = gParity B B' * gMulL B B' z := by rw [Matrix.mul_assoc _ (gParity B B'), gParity_mul_self, Matrix.mul_one]
  have hI : IsGradedTensorIdeal I := by
    refine ⟨fun x y w hw => ?_, fun x y w hw => ?_, fun w hw => ?_⟩
    · rw [memI] at hw ⊢
      rw [mulVec_mulVec, cL, ← mulVec_mulVec, hw]
    · rw [memI] at hw ⊢
      rw [mulVec_mulVec, cR, ← mulVec_mulVec, hw]
    · rw [memI] at hw ⊢
      rw [mulVec_mulVec, cG, ← mulVec_mulVec, hw]
  rcases gradedTensor_gradedSimple hB hB' I hI with h | h
  · left
    have hz : z ∈ I := hzz
    rw [h] at hz
    exact (Submodule.mem_bot ℂ).1 hz
  · right
    have hu : vecTensor B.u B'.u ∈ I := by rw [h]; exact Submodule.mem_top
    rw [memI] at hu
    rw [gMulL_mulVec_unit] at hu
    exact hu

end GradedTensor

/-! ### The grade-zero algebra as a special dagger Frobenius object -/

section ZeroAlg

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo] {ι : Matrix (stringWire d (loopWord b)) Xo ℂ}

theorem zeroAlg_mul_iso (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    gradeZeroProj d (loopWord b) * ι = ι := by
  rw [← hp, Matrix.mul_assoc, hι, Matrix.mul_one]

/-- **The grade-zero algebra is closed under the product**, on the isometry: `m (ι ⊗ ι) = ι m₀`. -/
theorem zeroAlgMul₀_intertwine (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    loopMul d b * (ι ⊗ₖ ι) = ι * centreMul₀ d b ι := by
  have hZι := zeroAlg_mul_iso hι hp
  refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
  have hfix : ∀ j : Xo, gradeZeroProj d (loopWord b) *ᵥ (ι *ᵥ Pi.single j 1) = ι *ᵥ Pi.single j 1 := fun j => by
    rw [Matrix.mulVec_mulVec, hZι]
  have e1 : (ι ⊗ₖ ι) *ᵥ Pi.single (a, c) 1 = tv (ι *ᵥ Pi.single a 1) (ι *ᵥ Pi.single c 1) := by
    rw [← tv_single, loop_kron_mulVec_tv]
  rw [← Matrix.mulVec_mulVec, e1, centreMul₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, gradeZero_mul_closed d b (hfix a) (hfix c)]

theorem zeroAlgMul₀_tv (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) (u v : Xo → ℂ) :
    ι *ᵥ (centreMul₀ d b ι *ᵥ tv u v) = loopMul d b *ᵥ tv (ι *ᵥ u) (ι *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← zeroAlgMul₀_intertwine hι hp, ← Matrix.mulVec_mulVec, loop_kron_mulVec_tv]

theorem zeroAlg_inj (hι : ιᴴ * ι = 1) (x y : Xo → ℂ) (h : ι *ᵥ x = ι *ᵥ y) : x = y := by
  have := congrArg (fun z => ιᴴ *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, hι, Matrix.one_mulVec] using this

/-- **The product of the grade-zero algebra is associative.** -/
theorem zeroAlgMul₀_assoc (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    centreMul₀ d b ι * multiplyFirstPair (centreMul₀ d b ι) =
      centreMul₀ d b ι * ((1 : Matrix Xo Xo ℂ) ⊗ₖ centreMul₀ d b ι) := by
  refine assoc_of_tv _ fun u v w => ?_
  apply zeroAlg_inj hι
  rw [zeroAlgMul₀_tv hι hp, zeroAlgMul₀_tv hι hp, zeroAlgMul₀_tv hι hp, zeroAlgMul₀_tv hι hp,
    assoc_vec (loopMul_assoc d b)]

theorem zeroAlgUnit₀_vec (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    ι *ᵥ (fun x => centreUnit₀ d b ι x ()) = fun _ => 1 := by
  have h1 := gradeZeroProj_ones d (loopWord b)
  funext w
  have e : (ι * centreUnit₀ d b ι) w () = 1 := by
    rw [centreUnit₀, ← Matrix.mul_assoc, hp]
    have := congrFun h1 w
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e

theorem zeroAlgMul₀_left_unit (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    centreMul₀ d b ι * insertLeftUnit (centreUnit₀ d b ι) = 1 := by
  refine loop_matrix_ext_mulVec fun j => ?_
  apply zeroAlg_inj hι
  rw [← Matrix.mulVec_mulVec, insertLeftUnit_mulVec, zeroAlgMul₀_tv hι hp, zeroAlgUnit₀_vec hι hp,
    loopMul_ones_left, Matrix.one_mulVec]

theorem zeroAlgMul₀_right_unit (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    centreMul₀ d b ι * insertRightUnit (centreUnit₀ d b ι) = 1 := by
  refine loop_matrix_ext_mulVec fun j => ?_
  apply zeroAlg_inj hι
  rw [← Matrix.mulVec_mulVec, insertRightUnit_mulVec, zeroAlgMul₀_tv hι hp, zeroAlgUnit₀_vec hι hp,
    loopMul_ones_right, Matrix.one_mulVec]

/-- **The Gram of the product of the grade-zero algebra** (Lemma 15.63): `m₀ m₀^* = s⁻¹`, `s = |F_b| |F_{!b}|` the
numbers of fine classes of the two sides. -/
theorem zeroAlgMul₀_gram (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    centreMul₀ d b ι * (centreMul₀ d b ι)ᴴ = (((fineCount d b * fineCount d (!b) : ℕ) : ℂ))⁻¹ • 1 := by
  rw [centreMul₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose]
  have e : ιᴴ * loopMul d b * (ι ⊗ₖ ι) * ((ιᴴ ⊗ₖ ιᴴ) * ((loopMul d b)ᴴ * ι)) =
      ιᴴ * (loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (loopMul d b)ᴴ) * ι := by
    rw [← hp, Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  rw [e, loopMul_gram, Matrix.mul_smul, Matrix.smul_mul, ← hp, ← Matrix.mul_assoc, hι, Matrix.one_mul, hι]

/-- **The normalised product and unit of the grade-zero algebra are a special dagger Frobenius algebra**:
`s^{1/2} m₀` with the unit `s^{-1/2} ι^* 𝟙`. -/
theorem zeroAlg_laws (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    SpecialDaggerFrobeniusMatrix
      ((((Real.sqrt ((fineCount d b * fineCount d (!b) : ℕ) : ℝ) : ℝ) : ℂ)) • centreMul₀ d b ι)
      ((((Real.sqrt ((fineCount d b * fineCount d (!b) : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ • centreUnit₀ d b ι) 1 := by
  set c : ℝ := ((fineCount d b * fineCount d (!b) : ℕ) : ℝ) with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    exact_mod_cast Nat.mul_pos (d.root b).pos (d.root (!b)).pos
  set s : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hss : s * star s * ((c : ℂ))⁻¹ = 1 := by
    rw [hs, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le,
      mul_inv_cancel₀ (by exact_mod_cast hc.ne')]
  have hg := zeroAlgMul₀_gram hι hp
  have hcc : (((fineCount d b * fineCount d (!b) : ℕ) : ℂ)) = (c : ℂ) := by rw [hcdef]; push_cast; ring
  rw [hcc] at hg
  refine specialDaggerFrobenius_of_assoc_unit_special _ _ ?_ ?_ ?_ ?_
  · rw [insertLeftUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul,
      zeroAlgMul₀_left_unit hι hp]
  · rw [insertRightUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul,
      zeroAlgMul₀_right_unit hι hp]
  · rw [multiplyFirstPair_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, zeroAlgMul₀_assoc hι hp]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul, smul_smul, hss, one_smul]

end ZeroAlg

/-! ### The regular action of a code -/

section Regular

open SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition

variable (K : FrobCode)

/-- The left unit, entry by entry, for a code on its whole space. -/
theorem frobCode_leftUnit_apply (hP : K.P = 1) (g v : K.H) :
    ∑ u, K.η u () * K.m g (u, v) = if g = v then 1 else 0 := by
  have e := congrFun (congrFun K.frob.leftUnit g) v
  rw [hP] at e
  simp only [insertLeftUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, kronecker_apply,
    Matrix.one_apply, id] at e
  simp only [mul_ite, mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at e
  rw [← e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **A code on its whole space acts on itself by its left multiplications** (the regular action): multiplicative by
associativity, unital by the left unit, and carrying the adjoint to the star by the Frobenius law. -/
theorem frobCode_regular_placeAction (hP : K.P = 1) : K.PlaceAction K.m where
  mul h h' := by
    ext y y''
    have e := congrFun (congrFun K.frob.assoc y) (h, (h', y''))
    simp only [multiplyFirstPair, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
      kronecker_apply, Matrix.one_apply, id, Equiv.prodAssoc_symm_apply] at e
    simp only [mul_ite, ite_mul, mul_one, one_mul, MulZeroClass.mul_zero, MulZeroClass.zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_self] at e
    simp only [placeSlice, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [← e]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unit := by
    ext y y'
    simp only [placeSlice, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, id, smul_eq_mul]
    rw [frobCode_leftUnit_apply K hP, Matrix.one_apply]
  dagger h := by
    ext y y''
    have hsa : K.mᴴ * K.m = ((1 : Matrix K.H K.H ℂ) ⊗ₖ K.m) * (multiplyFirstPair K.m)ᴴ := by
      have e := congrArg Matrix.conjTranspose K.frob.frobenius
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at e
      exact e
    have key : ∀ u, ∑ g, star (K.m g (h, y)) * K.m g (u, y'') = ∑ c, star (K.m u (h, c)) * K.m y (c, y'') := by
      intro u
      have e := congrFun (congrFun hsa (h, y)) (u, y'')
      simp only [multiplyFirstPair, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
        kronecker_apply, Matrix.one_apply, id, Matrix.conjTranspose_apply, Equiv.prodAssoc_symm_apply] at e
      simp only [star_mul', star_ite, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, MulZeroClass.mul_zero,
        MulZeroClass.zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_self] at e
      rw [e]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have lhs : star (K.m y'' (h, y)) = ∑ u, K.η u () * ∑ g, star (K.m g (h, y)) * K.m g (u, y'') := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ g, ∑ u, K.η u () * (star (K.m g (h, y)) * K.m g (u, y'')) =
          star (K.m g (h, y)) * (if g = y'' then 1 else 0) := by
        intro g
        rw [← frobCode_leftUnit_apply K hP g y'', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [this, mul_ite, mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [placeSlice, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, FrobCode.cup, Matrix.mul_apply]
    rw [lhs]
    simp only [key, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Regular


/-! ### Multiplicative unital actions and their opened projections -/

section MulUnit

open SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A multiplicative unital action of a code** on a strand, by its slices: `ρ_h ρ_h' = Σ_g m(g; h, h') ρ_g` and
`Σ_h η_h ρ_h = 1`. -/
structure IsMulUnitAction (K : FrobCode) (ρ : Matrix Y (K.H × Y) ℂ) : Prop where
  mul : ∀ h h', placeSlice ρ h * placeSlice ρ h' = ∑ g, K.m g (h, h') • placeSlice ρ g
  unit : ∑ h, K.η h () • placeSlice ρ h = 1

theorem FrobCode.PlaceAction.isMulUnit {K : FrobCode} {ρ : Matrix Y (K.H × Y) ℂ} (hρ : K.PlaceAction ρ) :
    IsMulUnitAction K ρ := ⟨hρ.mul, hρ.unit⟩

/-- The action reads its input on the code. -/
theorem IsMulUnitAction.sum_P_smul {K : FrobCode} {ρ : Matrix Y (K.H × Y) ℂ} (hρ : IsMulUnitAction K ρ)
    (g' : K.H) : ∑ g, K.P g g' • placeSlice ρ g = placeSlice ρ g' := by
  calc ∑ g, K.P g g' • placeSlice ρ g = ∑ g, (∑ a, K.m g (a, g') * K.unitV a) • placeSlice ρ g := by
        simp only [K.unit_left_apply]
    _ = ∑ a, K.η a () • ∑ g, K.m g (a, g') • placeSlice ρ g := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul, FrobCode.unitV]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => by rw [mul_comm]
    _ = (∑ a, K.η a () • placeSlice ρ a) * placeSlice ρ g' := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc, hρ.mul]
    _ = placeSlice ρ g' := by rw [hρ.unit, Matrix.one_mul]

/-- **A multiplicative unital action read through a homomorphism of codes** (products and units) is one. -/
theorem actionThrough_isMulUnit {K K' : FrobCode} {f : Matrix K'.H K.H ℂ} {ρ' : Matrix Y (K'.H × Y) ℂ}
    (hρ' : IsMulUnitAction K' ρ') (hm : f * K.m = K'.m * (f ⊗ₖ f)) (hη : f * K.η = K'.η) :
    IsMulUnitAction K (actionThrough f ρ') where
  mul h h' := by
    have e : ∀ h, placeSlice (actionThrough f ρ') h = sliceComb ρ' fun l => f l h := fun h =>
      placeSlice_actionThrough f ρ' h
    simp only [e]
    have hmul : ∀ c c' : K'.H → ℂ, sliceComb ρ' c * sliceComb ρ' c' =
        sliceComb ρ' fun g => ∑ a, ∑ b, K'.m g (a, b) * (c a * c' b) := by
      intro c c'
      unfold sliceComb
      calc (∑ a, c a • placeSlice ρ' a) * (∑ b, c' b • placeSlice ρ' b)
          = ∑ a, ∑ b, (c a * c' b) • (placeSlice ρ' a * placeSlice ρ' b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = ∑ a, ∑ b, ∑ g, (K'.m g (a, b) * (c a * c' b)) • placeSlice ρ' g := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hρ'.mul, Finset.smul_sum]
            exact Finset.sum_congr rfl fun g _ => by rw [smul_smul, mul_comm]
        _ = ∑ g, (∑ a, ∑ b, K'.m g (a, b) * (c a * c' b)) • placeSlice ρ' g := by
            simp only [Finset.sum_smul]
            rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
            exact Finset.sum_comm
    rw [hmul, sum_smul_sliceComb]
    refine sliceComb_congr ρ' fun l => ?_
    have := congrFun (congrFun hm l) (h, h')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply] at this
    rw [show ∑ g, K.m g (h, h') * f l g = ∑ g, f l g * K.m g (h, h') from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
  unit := by
    have e : ∀ h, placeSlice (actionThrough f ρ') h = sliceComb ρ' fun l => f l h := fun h =>
      placeSlice_actionThrough f ρ' h
    simp only [e]
    rw [sum_smul_sliceComb, ← hρ'.unit]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    have := congrFun (congrFun hη l) ()
    simp only [Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The opened projection of a place is idempotent** for a multiplicative unital action. -/
theorem openedProj_mul_self_of_mulUnit {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ}
    (hρ : IsMulUnitAction (F.code s) ρ) (x : C.X s) :
    R.openedProj s ρ x * R.openedProj s ρ x = R.openedProj s ρ x := by
  have hz : ∀ h h', (R.z s h x)ᴴ * (R.z s h' x)ᴴ = ∑ g, star ((F.code s).m g (h, h')) • (R.z s g x)ᴴ := by
    intro h h'
    rw [← Matrix.conjTranspose_mul, ← R.sum_mul_smul_z, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul]
  have hP : ∀ g g', ∑ h, ∑ h', (F.code s).m g' (h, h') * star ((F.code s).m g (h, h')) = (F.code s).P g' g := by
    intro g g'
    have e := congrFun (congrFun (F.code s).frob.special g') g
    rw [← e, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply]
  calc R.openedProj s ρ x * R.openedProj s ρ x
      = ∑ h, ∑ h', ((R.z s h x)ᴴ * (R.z s h' x)ᴴ) ⊗ₖ (placeSlice ρ h * placeSlice ρ h') := by
        unfold FrobCodeFamily.Coords.FrameResolution.openedProj
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h' _ => (Matrix.mul_kronecker_mul _ _ _ _).symm
    _ = ∑ h, ∑ h', ∑ g, ∑ g', (star ((F.code s).m g (h, h')) * (F.code s).m g' (h, h')) •
          ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g') := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        rw [hz, hρ.mul, sum_kronecker_place]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [kronecker_sum_place]
        exact Finset.sum_congr rfl fun g' _ => smul_kronecker_smul _ _ _ _
    _ = ∑ g, ∑ g', (∑ h, ∑ h', star ((F.code s).m g (h, h')) * (F.code s).m g' (h, h')) •
          ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g') := by
        refine (sum_comm₄ fun h h' g g' => (star ((F.code s).m g (h, h')) * (F.code s).m g' (h, h')) •
          ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g')).trans ?_
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_smul.symm
    _ = ∑ g, ∑ g', (F.code s).P g' g • ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g') := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
        rw [← hP g g']
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => mul_comm _ _
    _ = R.openedProj s ρ x := by
        unfold FrobCodeFamily.Coords.FrameResolution.openedProj
        refine Finset.sum_congr rfl fun g _ => ?_
        calc ∑ g', (F.code s).P g' g • ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g')
            = ∑ g', (R.z s g x)ᴴ ⊗ₖ ((F.code s).P g' g • placeSlice ρ g') :=
              Finset.sum_congr rfl fun g' _ => (Matrix.kronecker_smul _ _ _).symm
          _ = _ := by rw [← kronecker_sum_place, hρ.sum_P_smul]

end MulUnit

/-! ### The bundle of the grade-zero algebra as a code -/

section ZeroAlgBundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-- The range of the inclusion of the bundle of the grade-zero algebra is the part of grade zero of `𝖢 = F_R F_L`. -/
theorem zeroAlgBundle_range :
    (BA).X.incl * (BA).X.inclᴴ = gradeZeroProj d (loopWord true) :=
  (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2

theorem zeroAlgBundle_iso : (BA).X.inclᴴ * (BA).X.incl = 1 := (BA).X.iso

/-- The scale `s^{1/2}`, `s = |F_R| |F_L|`, of the product of the grade-zero algebra. -/
abbrev zeroAlgScale : ℂ := (((Real.sqrt ((fineCount d true * fineCount d (!true) : ℕ) : ℝ) : ℝ) : ℂ))

theorem zeroAlgScale_ne : zeroAlgScale M d ≠ 0 := by
  have hc : (0 : ℝ) < ((fineCount d true * fineCount d (!true) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (d.root true).pos (d.root (!true)).pos
  rw [zeroAlgScale]
  exact_mod_cast (Real.sqrt_pos.mpr hc).ne'

/-- **The product of the grade-zero algebra** (Lemma 15.63), normalised: `s^{1/2} ι^* m (ι ⊗ ι)`. -/
def zeroAlgMul : Matrix (BA).X.Xo ((BA).juxt (BA)).X.Xo ℂ :=
  zeroAlgScale M d • centreMul₀ d true (BA).X.incl

/-- **The unit of the grade-zero algebra**, normalised: `s^{-1/2} ι^* 𝟙`. -/
def zeroAlgUnit : Matrix (BA).X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ :=
  (zeroAlgScale M d)⁻¹ • centreUnit₀ d true (BA).X.incl

theorem zeroAlgBundle_laws :
    SpecialDaggerFrobeniusMatrix (zeroAlgMul M xfer roots conj keep positive d hpc)
      (zeroAlgUnit M xfer roots conj keep positive d hpc) 1 :=
  zeroAlg_laws (zeroAlgBundle_iso M xfer roots conj keep positive d hpc)
    (zeroAlgBundle_range M xfer roots conj keep positive d hpc)

theorem zeroAlgBundle_mul_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map ((BA).juxt (BA)).X (BA).X (c • zeroAlgMul M xfer roots conj keep positive d hpc) := by
  refine ⟨(zeroAlgScale M d)⁻¹, inv_ne_zero (zeroAlgScale_ne M d), ?_⟩
  unfold zeroAlgMul
  rw [smul_smul, inv_mul_cancel₀ (zeroAlgScale_ne M d), one_smul]
  have h := F0Map.of_raw xfer conj keep ((BA).juxt (BA)).X (BA).X (loopMulJ_fineMap true)
  refine (congrArg _ ?_).mpr h
  exact (compress_loopMulJ _).symm

theorem zeroAlgBundle_unit_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X (BA).X
      (c • zeroAlgUnit M xfer roots conj keep positive d hpc) := by
  refine ⟨zeroAlgScale M d, zeroAlgScale_ne M d, ?_⟩
  have h := F0Map.of_raw xfer conj keep (unitBundle M xfer roots conj keep positive d hpc).X (BA).X
    (loopOnes_fineMap true)
  refine (congrArg _ ?_).mpr h
  show zeroAlgScale M d • (zeroAlgScale M d)⁻¹ • centreUnit₀ d true (BA).X.incl =
    centreUnit₀ d true (BA).X.incl * (1 : Matrix Unit Unit ℂ)
  rw [Matrix.mul_one, smul_smul, mul_inv_cancel₀ (zeroAlgScale_ne M d), one_smul]

/-- The identification `U` of rule (L2) for `𝔄 ⊗ 𝔄`. -/
def zeroAlgU : Matrix ((BA).L × (BA).L) ((BA).juxt (BA)).L ℂ :=
  (BundleData.juxt_productLift M xfer roots conj keep positive d (BA) (BA)).choose

theorem zeroAlgU_spec : IsProductLift (BA).base (BA).base ((BA).juxt (BA)).base
    (1 : Matrix ((BA).X.Xo × (BA).X.Xo) ((BA).X.Xo × (BA).X.Xo) ℂ) (zeroAlgU M xfer roots conj keep positive d hpc) :=
  (BundleData.juxt_productLift M xfer roots conj keep positive d (BA) (BA)).choose_spec

/-- The lift of the product of the grade-zero algebra. -/
def zeroAlgMl : Matrix (BA).L ((BA).juxt (BA)).L ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc)).choose

theorem zeroAlgMl_spec : IsLiftOf ((BA).juxt (BA)).base (BA).base (zeroAlgMul M xfer roots conj keep positive d hpc)
    (zeroAlgMl M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc)).choose_spec

/-- The lift of the unit of the grade-zero algebra. -/
def zeroAlgFl : Matrix (BA).L (unitBundle M xfer roots conj keep positive d hpc).L ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (zeroAlgBundle_unit_F0 M xfer roots conj keep positive d hpc)).choose

theorem zeroAlgFl_spec : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base (BA).base
    (zeroAlgUnit M xfer roots conj keep positive d hpc) (zeroAlgFl M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (zeroAlgBundle_unit_F0 M xfer roots conj keep positive d hpc)).choose_spec

/-- **The bundle of the grade-zero algebra as a code** (Lemma 15.67, Lemma 15.72 Step 8): the bundled product
`m̲ = m^♮ U^*` and unit `u̲` of `𝔄`, a special dagger Frobenius algebra on the whole bundle. -/
abbrev zeroAlgCode : FrobCode where
  H := (BA).L
  P := 1
  m := bundleProductMap M xfer roots conj keep positive d hpc (BA) (zeroAlgU M xfer roots conj keep positive d hpc)
    (zeroAlgMl M xfer roots conj keep positive d hpc)
  η := bundleUnitVec M xfer roots conj keep positive d hpc (BA) (zeroAlgFl M xfer roots conj keep positive d hpc)
  idem := Matrix.mul_one 1
  adj := Matrix.conjTranspose_one
  supp := bundleProduct_supportedUnital M xfer roots conj keep positive d hpc (BA)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc) (zeroAlgMl_spec M xfer roots conj keep positive d hpc)
    (zeroAlgFl_spec M xfer roots conj keep positive d hpc) (zeroAlgBundle_laws M xfer roots conj keep positive d hpc)
  frob := bundleProduct_specialDaggerFrobenius M xfer roots conj keep positive d hpc (BA)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc) (zeroAlgMl_spec M xfer roots conj keep positive d hpc)
    (zeroAlgFl_spec M xfer roots conj keep positive d hpc) (zeroAlgBundle_laws M xfer roots conj keep positive d hpc)

/-- **The grade-zero algebra acts on its bundle by its left multiplications** (the regular action). -/
theorem zeroAlgCode_regular : (zeroAlgCode M xfer roots conj keep positive d hpc).PlaceAction
    (zeroAlgCode M xfer roots conj keep positive d hpc).m :=
  frobCode_regular_placeAction _ rfl

/-! ### The centre in the grade-zero algebra, lifted -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

/-- The scale `c^{1/2}` of the product of the centre. -/
abbrev centreRoot : ℂ := (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ))

/-- The inclusion of the grade-zero algebra, on the coordinates of `𝖢`. -/
abbrev zeroAlgIota : Matrix (stringWire d (loopWord true)) (BA).X.Xo ℂ := (BA).X.incl

/-- The inclusion of the centre, on the coordinates of `𝖢`. -/
abbrev centreIota : Matrix (stringWire d (loopWord true)) (ZW).B.X.Xo ℂ := (ZW).B.X.incl

theorem centreIota_iso : (centreIota M xfer roots conj keep positive d hpc)ᴴ *
    centreIota M xfer roots conj keep positive d hpc = 1 := (ZW).B.X.iso

theorem centreIota_range : centreIota M xfer roots conj keep positive d hpc *
    (centreIota M xfer roots conj keep positive d hpc)ᴴ = centreProj d true :=
  centreRange_range xfer conj keep

/-- **The inclusion of the centre in the grade-zero algebra** (Lemma 15.63), normalised to carry the product and the
unit of the centre to those of the grade-zero algebra: `(s c)^{-1/2} ι_𝔄^* ι_Z`. -/
def zeroAlgIncl : Matrix (BA).X.Xo (ZW).B.X.Xo ℂ :=
  (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc)⁻¹ •
    ((zeroAlgIota M xfer roots conj keep positive d hpc)ᴴ * centreIota M xfer roots conj keep positive d hpc)

theorem zeroAlg_centre_incl : zeroAlgIota M xfer roots conj keep positive d hpc *
    ((zeroAlgIota M xfer roots conj keep positive d hpc)ᴴ * centreIota M xfer roots conj keep positive d hpc) =
      centreIota M xfer roots conj keep positive d hpc := by
  rw [← Matrix.mul_assoc, zeroAlgIota, zeroAlgBundle_range]
  have hQZ : gradeZeroProj d (loopWord true) * centreProj d true = centreProj d true := (centreProj_spec d true).2.2.1
  rw [← centre_mul_iso (centreIota_iso M xfer roots conj keep positive d hpc)
    (centreIota_range M xfer roots conj keep positive d hpc), ← Matrix.mul_assoc, hQZ]

set_option maxHeartbeats 2000000 in
/-- **The inclusion of the centre is a homomorphism of the products**: `f m_Z = m_𝔄 (f ⊗ f)`. -/
theorem zeroAlgIncl_mul :
    zeroAlgIncl M xfer roots conj keep positive d hpc * (ZW).m =
      zeroAlgMul M xfer roots conj keep positive d hpc *
        (zeroAlgIncl M xfer roots conj keep positive d hpc ⊗ₖ zeroAlgIncl M xfer roots conj keep positive d hpc) := by
  set ιA := zeroAlgIota M xfer roots conj keep positive d hpc
  set ιZ := centreIota M xfer roots conj keep positive d hpc
  set σ := zeroAlgScale M d
  set r := centreRoot M xfer roots conj keep positive d hpc
  have hZ := centreMul₀_intertwine (centreIota_iso M xfer roots conj keep positive d hpc)
    (centreIota_range M xfer roots conj keep positive d hpc)
  have hAZ : ιA * (ιAᴴ * ιZ) = ιZ := zeroAlg_centre_incl M xfer roots conj keep positive d hpc
  have L : zeroAlgIncl M xfer roots conj keep positive d hpc * (ZW).m
      = ((σ * r)⁻¹ * r⁻¹) • (ιAᴴ * loopMul d true * (ιZ ⊗ₖ ιZ)) := by
    rw [centreWithProduct_m, zeroAlgIncl, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    change ιAᴴ * ιZ * centreMul₀ d true ιZ = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hZ]
  have R : zeroAlgMul M xfer roots conj keep positive d hpc *
      (zeroAlgIncl M xfer roots conj keep positive d hpc ⊗ₖ zeroAlgIncl M xfer roots conj keep positive d hpc) =
      (σ * ((σ * r)⁻¹ * (σ * r)⁻¹)) • (ιAᴴ * loopMul d true * (ιZ ⊗ₖ ιZ)) := by
    rw [zeroAlgMul, zeroAlgIncl, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    congr 1
    change ιAᴴ * loopMul d true * (ιA ⊗ₖ ιA) * ((ιAᴴ * ιZ) ⊗ₖ (ιAᴴ * ιZ)) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hAZ]
  rw [L, R]
  congr 1
  have hσ : σ ≠ 0 := zeroAlgScale_ne M d
  have hr : r ≠ 0 := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  field_simp

/-- **The inclusion of the centre carries the unit to the unit**: `f u_Z = u_𝔄`. -/
theorem zeroAlgIncl_unit :
    zeroAlgIncl M xfer roots conj keep positive d hpc * (ZW).u = zeroAlgUnit M xfer roots conj keep positive d hpc := by
  set ιA := zeroAlgIota M xfer roots conj keep positive d hpc
  set ιZ := centreIota M xfer roots conj keep positive d hpc
  have hσ : zeroAlgScale M d ≠ 0 := zeroAlgScale_ne M d
  have hr : centreRoot M xfer roots conj keep positive d hpc ≠ 0 :=
    centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have hu : ιZ * centreUnit₀ d true ιZ = loopOnes d true := by
    rw [centreUnit₀, ← Matrix.mul_assoc, centreIota_range]
    ext w u
    have := congrFun (centreProj_spec d true).2.2.2.2 w
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, loopOnes] using this
  rw [centreWithProduct_u, zeroAlgIncl, zeroAlgUnit, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change _ • (ιAᴴ * ιZ * centreUnit₀ d true ιZ) = _ • (ιAᴴ * loopOnes d true)
  rw [Matrix.mul_assoc, hu]
  congr 1
  field_simp

theorem zeroAlgIncl_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (ZW).B.X (BA).X (c • zeroAlgIncl M xfer roots conj keep positive d hpc) := by
  have hσ : zeroAlgScale M d ≠ 0 := zeroAlgScale_ne M d
  have hr : centreRoot M xfer roots conj keep positive d hpc ≠ 0 :=
    centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  refine ⟨zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc, mul_ne_zero hσ hr, ?_⟩
  have h := F0Map.of_raw xfer conj keep (ZW).B.X (BA).X (g := (1 : Matrix (stringWire d (loopWord true))
    (stringWire d (loopWord true)) ℂ)) (FineMap.id _)
  rw [Matrix.mul_one] at h
  rw [zeroAlgIncl, smul_smul, mul_inv_cancel₀ (mul_ne_zero hσ hr), one_smul]
  exact h

/-- **The lift of the inclusion of the centre** (rule (L2)). -/
def zeroAlgInclL : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H (ZW).code.H ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (zeroAlgIncl_F0 M xfer roots conj keep positive d hpc)).choose

theorem zeroAlgInclL_spec : IsLiftOf (ZW).B.base (BA).base (zeroAlgIncl M xfer roots conj keep positive d hpc)
    (zeroAlgInclL M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (zeroAlgIncl_F0 M xfer roots conj keep positive d hpc)).choose_spec

set_option maxHeartbeats 2000000 in
/-- **The lifted inclusion carries the bundled product of the centre to that of the grade-zero algebra.** -/
theorem zeroAlgInclL_mul :
    HMul.hMul (zeroAlgInclL M xfer roots conj keep positive d hpc) (ZW).code.m =
      HMul.hMul (zeroAlgCode M xfer roots conj keep positive d hpc).m
        (zeroAlgInclL M xfer roots conj keep positive d hpc ⊗ₖ zeroAlgInclL M xfer roots conj keep positive d hpc) := by
  kernel_exact liftedHom_mul hpc (ZW).hU (ZW).hml (zeroAlgU_spec M xfer roots conj keep positive d hpc)
    (zeroAlgMl_spec M xfer roots conj keep positive d hpc) (zeroAlgInclL_spec M xfer roots conj keep positive d hpc)
    (zeroAlgIncl_mul M xfer roots conj keep positive d hpc)

set_option maxHeartbeats 2000000 in
/-- **The lifted inclusion carries the bundled unit of the centre to that of the grade-zero algebra.** -/
theorem zeroAlgInclL_unit :
    HMul.hMul (zeroAlgInclL M xfer roots conj keep positive d hpc) (ZW).code.η =
      (zeroAlgCode M xfer roots conj keep positive d hpc).η := by
  rw [code_eta_eq (W := ZW), ← Matrix.mul_assoc, liftedHom_unit hpc (ZW).hfl
    (zeroAlgFl_spec M xfer roots conj keep positive d hpc) (zeroAlgInclL_spec M xfer roots conj keep positive d hpc)
    (zeroAlgIncl_unit M xfer roots conj keep positive d hpc)]
  ext x u
  simp only [zeroAlgCode, bundleUnitVec, Matrix.of_apply, Matrix.mul_apply, ← Matrix.mulVec_mulVec]
  rfl


/-- **The centre acts on the bundle of the grade-zero algebra** by the left multiplications of the lifted inclusion:
`ρ_t = L(ι̲ e_t)`, a multiplicative unital action of the bundled code of the centre. -/
def centreZeroAlgAct : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
    ((ZW).code.H × (zeroAlgCode M xfer roots conj keep positive d hpc).H) ℂ :=
  actionThrough (K := (ZW).code) (K' := zeroAlgCode M xfer roots conj keep positive d hpc)
    (zeroAlgInclL M xfer roots conj keep positive d hpc) (zeroAlgCode M xfer roots conj keep positive d hpc).m

theorem centreZeroAlgAct_isMulUnit :
    IsMulUnitAction (ZW).code (centreZeroAlgAct M xfer roots conj keep positive d hpc) :=
  actionThrough_isMulUnit (FrobCode.PlaceAction.isMulUnit (zeroAlgCode_regular M xfer roots conj keep positive d hpc))
    (zeroAlgInclL_mul M xfer roots conj keep positive d hpc) (zeroAlgInclL_unit M xfer roots conj keep positive d hpc)

end ZeroAlgBundle


/-! ### The numbered summands at the printed family -/

section Printed

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- The sort of the bundle of the centre in the family of Lemma 15.67(a). -/
abbrev centreSortJ : Bool ⊕ PartCIndex := Sum.inr (Sum.inr (Sum.inl ()))

/-- The action of the centre on the bundle of the grade-zero algebra, read as an action of the code of the family. -/
abbrev centreZeroAlgActF : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
    (((Fp).code centreSortJ).H × (zeroAlgCode M xfer roots conj keep positive d hpc).H) ℂ :=
  centreZeroAlgAct M xfer roots conj keep positive d hpc

theorem centreZeroAlgActF_isMulUnit :
    IsMulUnitAction ((Fp).code centreSortJ) (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) :=
  centreZeroAlgAct_isMulUnit M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered summand `𝔭_i` of the bundle of the grade-zero algebra** (Lemma 15.72, Step 8): the opened
projection, on `𝒩 ⊗ 𝔄̲`, of the numbered label `i` of the bundle of the centre acting by its multiplication on the
grade-zero algebra. -/
def zeroAlgSummand (i : Cs.X centreSortJ) :
    Matrix (Fin k × (zeroAlgCode M xfer roots conj keep positive d hpc).H)
      (Fin k × (zeroAlgCode M xfer roots conj keep positive d hpc).H) ℂ :=
  R.openedProj centreSortJ (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) i

/-- **The numbered summand is idempotent.** -/
theorem zeroAlgSummand_idem (i : Cs.X centreSortJ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
      zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i =
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i :=
  openedProj_mul_self_of_mulUnit R (centreZeroAlgActF_isMulUnit M xfer roots conj keep positive d lxfer hpc) i


/-- The coordinates of `𝒩 ⊗ 𝔄̲ ⊗ 𝔄̲` as `(𝒩 ⊗ 𝔄̲) ⊗ 𝔄̲`. -/
abbrev zeroAlgPairSplit :
    Fin k × ((zeroAlgCode M xfer roots conj keep positive d hpc).H × (zeroAlgCode M xfer roots conj keep positive d hpc).H) ≃
      (Fin k × (zeroAlgCode M xfer roots conj keep positive d hpc).H) × (zeroAlgCode M xfer roots conj keep positive d hpc).H :=
  (Equiv.prodAssoc _ _ _).symm

/-- **The two numbered summands, cut by `e`, on `𝒩 ⊗ 𝔄̲ ⊗ 𝔄̲`**: `(L_e ⊗ 1)(𝔭_i ⊗ 1)` on the first factor, and `𝔭_j`
on the second, carried past the first by the passage of `𝒩` through `𝔄̲`. -/
def zeroAlgPairCut (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    Matrix ((Fin k × (zeroAlgCode M xfer roots conj keep positive d hpc).H) × (zeroAlgCode M xfer roots conj keep positive d hpc).H)
      ((Fin k × (zeroAlgCode M xfer roots conj keep positive d hpc).H) × (zeroAlgCode M xfer roots conj keep positive d hpc).H) ℂ :=
  ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
      (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ)) *
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) ⊗ₖ
      (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ) *
    afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j)

/-- **The projection onto the domain `𝖠` of the chart** (Lemma 15.72, Step 8), on `𝒩 ⊗ 𝖠₀^♮`: the two numbered
summands cut by `e`, read on the bundle of `𝖠₀ = 𝔄 ⊗ 𝔄` through the identification `U` of its bundle with
`𝔄̲ ⊗_𝒪 𝔄̲`. -/
def chartDomainProj (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    Matrix (Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L)
      (Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)ᴴ *
    (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
      (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

/-- **The domain `𝖠` of the chart** (Lemma 15.72, Step 8): the part of `e (𝒩 ⊗ 𝖠₀^♮)` at the two numbered summands
`i` and `j` of the grade-zero algebra, as a subspace of the coefficients `a : 𝒩 ⊗ 𝖠₀^♮` of the chart. -/
def chartDomain (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    Submodule ℂ (Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :=
  LinearMap.range (Matrix.toLin' (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j))

end Printed

end SymPlGH.Paper.Section15Steps
