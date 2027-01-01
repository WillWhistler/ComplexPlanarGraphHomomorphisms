module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GenMulFactors
public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg

/-!
# Grade readers commute with the multiplications by vectors of the unit grade

See Lemma 17.16. When the coupon
of a generated product adds the grades of its outputs, the left multiplication by a vector of the unit grade commutes
with every grade reader (`leftMulMat_genMul_grade_comm`): the matrix form of `leftMul_genMul_grade_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.RegularFermionFibre (shapeAt_cons_zero_mulVec shapeAt_cons_succ_mulVec)
open scoped Matrix

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (P : PlainPalette R line neutral evenSort reader) {n : ℕ} (σ : Fin n → L) (x : Fin n)
  (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [x, x]) (c' : F.homSpan (ofList σ w₁) (ofList σ w₂))

include hw₁ hw₂ in
/-- **The left multiplication by a vector of the unit grade commutes with the grade readers** when the coupon adds
the grades of its outputs. -/
theorem leftMulMat_genMul_grade_comm {G : Type} [Fintype G] [_root_.Group G]
    (Pg : G → ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)
    (hherm : ∀ g y a b, (Pg g y a b)ᴴ = Pg g y a b) (hsum : ∀ y a b, ∑ g, Pg g y a b = 1)
    (hc : ∀ (g g₁ g₂ : G) a b, g ≠ g₂ * g₁ → shapeAt P.fibre σ (Pg g₁) w₂ 0 a b *
      shapeAt P.fibre σ (Pg g₂) w₂ 1 a b * R.map c' a b * shapeAt P.fibre σ (Pg g) w₁ 0 a b = 0)
    (g : G) {a : Lab} (y : R.Idx (.letter (σ x)) a a → ℂ) (hy : Pg 1 x a a *ᵥ y = y) (b : Lab) :
    Pg g x a b * R.leftMulMat (genMul σ w₁ w₂ x hw₁ hw₂ c') y b =
      R.leftMulMat (genMul σ w₁ w₂ x hw₁ hw₂ c') y b * Pg g x a b := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, RegularFibre.leftMulMat_mulVec, RegularFibre.leftMulMat_mulVec,
    leftMul_genMul_grade_of P σ x w₁ w₂ hw₁ hw₂ c' Pg hherm hsum hc g y hy v]

section Left

variable (c : F.homSpan (ofList σ [x]) (ofList σ [x, x]))

/-- **Grade readers pass the product with a vector of the unit grade on the left factor** when the coupon adds the
grades of its outputs: `μ(P_g y ⊗ v) = P_g μ(y ⊗ v)` for `v` of the unit grade. -/
theorem leftMul_genMul_grade_left {G : Type} [Fintype G] [_root_.Group G]
    (Pg : G → ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)
    (hherm : ∀ g y a b, (Pg g y a b)ᴴ = Pg g y a b) (hsum : ∀ y a b, ∑ g, Pg g y a b = 1)
    (hc : ∀ (g g₁ g₂ : G) a b, g ≠ g₂ * g₁ → shapeAt P.fibre σ (Pg g₁) [x, x] 0 a b *
      shapeAt P.fibre σ (Pg g₂) [x, x] 1 a b * R.map c a b * shapeAt P.fibre σ (Pg g) [x] 0 a b = 0)
    (g : G) {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (v : R.Idx (.letter (σ x)) m b → ℂ)
    (hv : Pg 1 x m b *ᵥ v = v) :
    R.leftMul (genMul σ [x] [x, x] x rfl rfl c) (Pg g x a m *ᵥ y) b v =
      Pg g x a b *ᵥ R.leftMul (genMul σ [x] [x, x] x rfl rfl c) y b v := by
  have hP : ∀ h : G, (fun y a b => (Pg h y a b)ᴴ) = Pg h := fun h =>
    funext fun y => funext fun a => funext fun b => hherm h y a b
  -- the adjoint of the grade law
  have hd : ∀ (g' g₁ g₂ : G) a b, g' ≠ g₂ * g₁ →
      shapeAt P.fibre σ (Pg g') [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg g₂) [x, x] 1 a b *
        shapeAt P.fibre σ (Pg g₁) [x, x] 0 a b = 0 := fun g' g₁ g₂ a b h => by
    have e := congrArg Matrix.conjTranspose (hc g' g₁ g₂ a b h)
    simp only [conjTranspose_mul, conjTranspose_zero, shapeAt_adjoint P σ, hP, Matrix.mul_assoc] at e
    simpa only [Matrix.mul_assoc] using e
  -- the right factor is of the unit grade
  have hw : ∀ y' : R.Idx (.letter (σ x)) a m → ℂ,
      shapeAt P.fibre σ (Pg 1) [x, x] 1 a b *ᵥ (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
        relTensorVec (I₁ := fun k => R.Idx (.letter (σ x)) a k) (I₂ := fun k => R.Idx (ofList σ [x]) k b) m y'
          ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)) =
      R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
        relTensorVec (I₁ := fun k => R.Idx (.letter (σ x)) a k) (I₂ := fun k => R.Idx (ofList σ [x]) k b) m y'
          ((R.map (oneRead σ x) m b)ᴴ *ᵥ v) := fun y' => by
    have hs := shapeAt_cons_succ_mulVec P.fibre σ (Pg 1) x [x] 0 a b m y' ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)
    have hv' : shapeAt P.fibre σ (Pg 1) [x] 0 m b *ᵥ ((R.map (oneRead σ x) m b)ᴴ *ᵥ v) =
        (R.map (oneRead σ x) m b)ᴴ *ᵥ v := by
      rw [mulVec_mulVec, shapeAt_map_oneRead_adj P σ x (Pg 1) m b, ← mulVec_mulVec, hv]
    erw [hs, hv']
  set w := R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
    relTensorVec (I₁ := fun k => R.Idx (.letter (σ x)) a k) (I₂ := fun k => R.Idx (ofList σ [x]) k b) m y
      ((R.map (oneRead σ x) m b)ᴴ *ᵥ v) with hwdef
  have h0 : shapeAt P.fibre σ (Pg g) [x, x] 0 a b *ᵥ w =
      R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
        relTensorVec (I₁ := fun k => R.Idx (.letter (σ x)) a k) (I₂ := fun k => R.Idx (ofList σ [x]) k b) m
          (Pg g x a m *ᵥ y) ((R.map (oneRead σ x) m b)ᴴ *ᵥ v) :=
    shapeAt_cons_zero_mulVec P.fibre σ (Pg g) x [x] a b m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)
  have hww : shapeAt P.fibre σ (Pg 1) [x, x] 1 a b *ᵥ w = w := by
    rw [hwdef]
    exact hw y
  have hS0 : ∑ h, shapeAt P.fibre σ (Pg h) [x, x] 0 a b = 1 :=
    sum_shapeAt_eq_one P σ Pg hsum [x, x] 0 (by simp) a b
  have hT : ∑ h, shapeAt P.fibre σ (Pg h) [x] 0 a b = 1 := sum_shapeAt_eq_one P σ Pg hsum [x] 0 (by simp) a b
  have key : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ (Pg g) [x, x] 0 a b *ᵥ w) =
      shapeAt P.fibre σ (Pg g) [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ w) := by
    have e1 : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ (Pg g) [x, x] 0 a b *ᵥ w) =
        (shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg 1) [x, x] 1 a b *
          shapeAt P.fibre σ (Pg g) [x, x] 0 a b) *ᵥ w := by
      have hu : shapeAt P.fibre σ (Pg 1) [x, x] 1 a b *ᵥ (shapeAt P.fibre σ (Pg g) [x, x] 0 a b *ᵥ w) =
          shapeAt P.fibre σ (Pg g) [x, x] 0 a b *ᵥ w := by
        rw [h0]
        exact hw _
      have : (R.map c a b)ᴴ = ∑ h, shapeAt P.fibre σ (Pg h) [x] 0 a b * (R.map c a b)ᴴ := by
        rw [← Matrix.sum_mul, hT, Matrix.one_mul]
      conv_lhs => rw [← hu, this]
      rw [Matrix.sum_mulVec, Finset.sum_eq_single g]
      · simp only [mulVec_mulVec, Matrix.mul_assoc]
      · intro h _ hh
        have h0' := hd h g 1 a b (by rwa [one_mul])
        simp only [Matrix.mul_assoc] at h0'
        simp only [mulVec_mulVec, Matrix.mul_assoc, h0', Matrix.zero_mulVec]
      · simp
    have e2 : shapeAt P.fibre σ (Pg g) [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ w) =
        (shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg 1) [x, x] 1 a b *
          shapeAt P.fibre σ (Pg g) [x, x] 0 a b) *ᵥ w := by
      have : shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg 1) [x, x] 1 a b =
          ∑ h, shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg 1) [x, x] 1 a b *
            shapeAt P.fibre σ (Pg h) [x, x] 0 a b := by
        rw [← Matrix.mul_sum, hS0, Matrix.mul_one]
      conv_lhs => rw [← hww, mulVec_mulVec, mulVec_mulVec, this]
      rw [Matrix.sum_mulVec, Finset.sum_eq_single g]
      · intro h _ hh
        have h0' := hd g h 1 a b (by rw [one_mul]; exact Ne.symm hh)
        simp only [Matrix.mul_assoc] at h0'
        simp only [Matrix.mul_assoc, h0', Matrix.zero_mulVec]
      · simp
    rw [e1, e2]
  rw [leftMul_genMul, leftMul_genMul]
  rw [hwdef] at h0
  rw [← h0]
  rw [key, Matrix.mulVec_mulVec (M := R.map (oneRead σ x) a b), map_oneRead_shapeAt P σ x (Pg g) a b,
    ← mulVec_mulVec]

/-- **The right multiplication by a vector of the unit grade commutes with the grade readers** when the coupon adds
the grades of its outputs. -/
theorem rightMulMat_genMul_grade_comm {G : Type} [Fintype G] [_root_.Group G]
    (Pg : G → ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)
    (hherm : ∀ g y a b, (Pg g y a b)ᴴ = Pg g y a b) (hsum : ∀ y a b, ∑ g, Pg g y a b = 1)
    (hc : ∀ (g g₁ g₂ : G) a b, g ≠ g₂ * g₁ → shapeAt P.fibre σ (Pg g₁) [x, x] 0 a b *
      shapeAt P.fibre σ (Pg g₂) [x, x] 1 a b * R.map c a b * shapeAt P.fibre σ (Pg g) [x] 0 a b = 0)
    (g : G) {b : Lab} (z : R.Idx (.letter (σ x)) b b → ℂ) (hz : Pg 1 x b b *ᵥ z = z) (a : Lab) :
    Pg g x a b * R.rightMulMat (genMul σ [x] [x, x] x rfl rfl c) z a =
      R.rightMulMat (genMul σ [x] [x, x] x rfl rfl c) z a * Pg g x a b := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, RegularFibre.rightMulMat_mulVec, RegularFibre.rightMulMat_mulVec]
  exact (leftMul_genMul_grade_left P σ x c Pg hherm hsum hc g v z hz).symm

end Left

include hw₁ hw₂ in
/-- **The right multiplication by a vector of the unit grade commutes with the grade readers**, on words identified
with `[x]` and `[x, x]`. -/
theorem rightMulMat_genMul_grade_comm_of {G : Type} [Fintype G] [_root_.Group G]
    (Pg : G → ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)
    (hherm : ∀ g y a b, (Pg g y a b)ᴴ = Pg g y a b) (hsum : ∀ y a b, ∑ g, Pg g y a b = 1)
    (hc : ∀ (g g₁ g₂ : G) a b, g ≠ g₂ * g₁ → shapeAt P.fibre σ (Pg g₁) w₂ 0 a b *
      shapeAt P.fibre σ (Pg g₂) w₂ 1 a b * R.map c' a b * shapeAt P.fibre σ (Pg g) w₁ 0 a b = 0)
    (g : G) {b : Lab} (z : R.Idx (.letter (σ x)) b b → ℂ) (hz : Pg 1 x b b *ᵥ z = z) (a : Lab) :
    Pg g x a b * R.rightMulMat (genMul σ w₁ w₂ x hw₁ hw₂ c') z a =
      R.rightMulMat (genMul σ w₁ w₂ x hw₁ hw₂ c') z a * Pg g x a b := by
  subst hw₁ hw₂
  exact rightMulMat_genMul_grade_comm P σ x c' Pg hherm hsum hc g z hz a

section Span

variable {N A : Word L} (μ : F.homSpan (.tensor N A) A)

end Span

end SymPlGH.Evaluation.Ordinary.TypedRecord
