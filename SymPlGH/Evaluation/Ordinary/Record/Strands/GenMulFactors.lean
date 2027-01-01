module

public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProduct
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairShape
public import SymPlGH.Evaluation.Ordinary.FermionPairOdd

/-!
# The factors of the generated product of a coupon

Lemma 17.27 (the
units act on the left and on the right factors), Lemma 17.16.

The generated product of a coupon `c` on the words `[x]`, `[x, x]` (`genMul`) is the adjoint of the coupon between the
right unitors. In the fibre the right unitor of a word of one letter is unitary (`map_oneRead_unitary`), its adjoint
joins a vector with the unit point (`map_oneRead_adj_mulVec`), and it carries the operator at the position of the
letter to the operator on the letter (`map_oneRead_shapeAt`). So the product of two vectors is the coupon's adjoint on
the joined vectors (`leftMul_genMul`). When the coupon carries an operator on its input to the operator at the second
position of its output, the adjoint operator passes the product on the right factor (`leftMul_genMul_right`); at the
first position, on the left factor (`leftMul_genMul_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.RegularFermionFibre (ofEquiv_unitary shapeAt_cons_zero_mulVec shapeAt_cons_succ_mulVec)
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (P : PlainPalette R line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **An operator at a position of a word, adjoint**, is the operator of the adjoint blocks. -/
theorem shapeAt_adjoint
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) :
    ∀ (w : List (Fin n)) (k : ℕ) (a c : Lab),
      (shapeAt P.fibre σ H w k a c)ᴴ = shapeAt P.fibre σ (fun x a b => (H x a b)ᴴ) w k a c
  | [], _, _, _ => conjTranspose_one
  | x :: u, 0, a, c => by
    simp only [shapeAt, relKron, conjTranspose_mul, conjTranspose_conjTranspose, blockDiagonal'_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  | x :: u, m + 1, a, c => by
    simp only [shapeAt, relKron, conjTranspose_mul, conjTranspose_conjTranspose, blockDiagonal'_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, shapeAt_adjoint H u m]

variable (x : Fin n)

/-- **The right unitor of a word of one letter is unitary in the fibre.** -/
theorem map_oneRead_unitary (a b : Lab) :
    (R.map (oneRead σ x) a b)ᴴ * R.map (oneRead σ x) a b = 1 ∧
      R.map (oneRead σ x) a b * (R.map (oneRead σ x) a b)ᴴ = 1 := by
  constructor
  · rw [← R.map_adjoint, ← R.map_comp, ← R.map_one (ofList σ [x]) a b]
    congr 1
    exact Subtype.ext (ofEquiv_unitary _).1
  · rw [← R.map_adjoint, ← R.map_comp, ← R.map_one (.letter (σ x)) a b]
    congr 1
    exact Subtype.ext (ofEquiv_unitary _).2

/-- **The adjoint of the right unitor joins a vector with the unit point.** -/
theorem map_oneRead_adj_mulVec (a b : Lab) (v : R.Idx (.letter (σ x)) a b → ℂ) :
    (R.map (oneRead σ x) a b)ᴴ *ᵥ v =
      R.J (.letter (σ x)) .empty a b *ᵥ relTensorVec (I₁ := fun m => R.Idx (.letter (σ x)) a m)
        (I₂ := fun m => R.Idx .empty m b) b v (Pi.single (R.unitPt b) 1) := by
  have h := R.J_unitR (.letter (σ x)) a b v
  conv_lhs => rw [← h]
  rw [Matrix.mulVec_mulVec]
  exact (congrArg (· *ᵥ _) (map_oneRead_unitary σ x a b).1).trans (one_mulVec _)

variable (H : ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)

/-- **The right unitor carries the operator at the position of the letter to the operator on the letter.** -/
theorem map_oneRead_shapeAt (a b : Lab) :
    R.map (oneRead σ x) a b * shapeAt P.fibre σ H [x] 0 a b = H x a b * R.map (oneRead σ x) a b := by
  set M := R.map (oneRead σ x) a b
  have key : M * shapeAt P.fibre σ H [x] 0 a b * Mᴴ = H x a b := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, map_oneRead_adj_mulVec σ x a b]
    have hs := shapeAt_cons_zero_mulVec P.fibre σ H x [] a b b (Pi.single j 1) (Pi.single (R.unitPt b) 1)
    erw [hs]
    exact R.J_unitR (.letter (σ x)) a b _
  calc M * shapeAt P.fibre σ H [x] 0 a b = M * shapeAt P.fibre σ H [x] 0 a b * (Mᴴ * M) := by
        rw [(map_oneRead_unitary σ x a b).1, Matrix.mul_one]
    _ = H x a b * M := by rw [← Matrix.mul_assoc, key]

/-- The shape on a one-letter word commutes past the adjoint one-letter reading. -/
theorem shapeAt_map_oneRead_adj (a b : Lab) :
    shapeAt P.fibre σ H [x] 0 a b * (R.map (oneRead σ x) a b)ᴴ = (R.map (oneRead σ x) a b)ᴴ * H x a b := by
  set M := R.map (oneRead σ x) a b
  calc shapeAt P.fibre σ H [x] 0 a b * Mᴴ = Mᴴ * (M * shapeAt P.fibre σ H [x] 0 a b) * Mᴴ := by
        rw [← Matrix.mul_assoc Mᴴ, (map_oneRead_unitary σ x a b).1, Matrix.one_mul]
    _ = Mᴴ * H x a b := by
        rw [map_oneRead_shapeAt P σ x H, Matrix.mul_assoc, Matrix.mul_assoc, (map_oneRead_unitary σ x a b).2,
          Matrix.mul_one]

/-! ## The generated product on joined vectors -/

variable (c : F.homSpan (ofList σ [x]) (ofList σ [x, x]))

/-- **The generated product of a coupon on two vectors** is the adjoint of the coupon on the first vector joined with
the second joined with the unit point. -/
theorem leftMul_genMul {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (v : R.Idx (.letter (σ x)) m b → ℂ) :
    R.leftMul (genMul σ [x] [x, x] x rfl rfl c) y b v =
      R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
        relTensorVec (I₁ := fun k => R.Idx (.letter (σ x)) a k) (I₂ := fun k => R.Idx (ofList σ [x]) k b) m y
          ((R.map (oneRead σ x) m b)ᴴ *ᵥ v))) := by
  have hn := R.j_natural ⟨1, F.one_mem (.letter (σ x))⟩ ⟨(oneRead σ x).1ᴴ, F.adjoint_mem (oneRead σ x).2⟩ a b m y v
  rw [R.map_one, one_mulVec, R.map_adjoint] at hn
  have e1 := R.map_comp (⟨(1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (oneRead σ x).1ᴴ,
      F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ x).2)⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.letter (σ x))) (ofList σ [x, x])) ⟨c.1ᴴ, F.adjoint_mem c.2⟩ a b
  have e2 := R.map_comp (⟨c.1ᴴ * ((1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (oneRead σ x).1ᴴ),
      F.comp_mem (F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ x).2)) (F.adjoint_mem c.2)⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.letter (σ x))) (ofList σ [x])) (oneRead σ x) a b
  rw [R.map_adjoint] at e1
  simp only [RegularFibre.leftMul, genMul]
  erw [e2, e1]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  erw [hn]

/-- **An operator the coupon carries to the second position of its output passes the product on the right factor**,
adjoint. -/
theorem leftMul_genMul_right
    (hc : ∀ a b, shapeAt P.fibre σ H [x, x] 1 a b * R.map c a b = R.map c a b * shapeAt P.fibre σ H [x] 0 a b)
    {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (v : R.Idx (.letter (σ x)) m b → ℂ) :
    R.leftMul (genMul σ [x] [x, x] x rfl rfl c) y b ((H x m b)ᴴ *ᵥ v) =
      (H x a b)ᴴ *ᵥ R.leftMul (genMul σ [x] [x, x] x rfl rfl c) y b v := by
  set Hd : ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ :=
    fun y a b => (H y a b)ᴴ
  have hcd : (R.map c a b)ᴴ * shapeAt P.fibre σ Hd [x, x] 1 a b =
      shapeAt P.fibre σ Hd [x] 0 a b * (R.map c a b)ᴴ := by
    have e := congrArg Matrix.conjTranspose (hc a b)
    simp only [conjTranspose_mul, shapeAt_adjoint P σ H] at e
    exact e
  have h1 : (R.map (oneRead σ x) m b)ᴴ *ᵥ (Hd x m b *ᵥ v) =
      shapeAt P.fibre σ Hd [x] 0 m b *ᵥ ((R.map (oneRead σ x) m b)ᴴ *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, shapeAt_map_oneRead_adj P σ x Hd m b]
  have h2 := shapeAt_cons_succ_mulVec P.fibre σ Hd x [x] 0 a b m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)
  have h3 : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ Hd [x, x] 1 a b *ᵥ
      (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ relTensorVec m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v))) =
      shapeAt P.fibre σ Hd [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ
        (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ relTensorVec m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v))) := by
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hcd]
  have h4 : ∀ w, R.map (oneRead σ x) a b *ᵥ (shapeAt P.fibre σ Hd [x] 0 a b *ᵥ w) =
      Hd x a b *ᵥ (R.map (oneRead σ x) a b *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, map_oneRead_shapeAt P σ x Hd a b]
  rw [leftMul_genMul, leftMul_genMul]
  change R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
    relTensorVec m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ (Hd x m b *ᵥ v)))) = Hd x a b *ᵥ _
  rw [h1]
  erw [← h2]
  rw [h3, h4]

/-- **An operator the coupon carries to the first position of its output passes the product on the left factor**,
adjoint. -/
theorem leftMul_genMul_left
    (hc : ∀ a b, shapeAt P.fibre σ H [x, x] 0 a b * R.map c a b = R.map c a b * shapeAt P.fibre σ H [x] 0 a b)
    {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (v : R.Idx (.letter (σ x)) m b → ℂ) :
    R.leftMul (genMul σ [x] [x, x] x rfl rfl c) ((H x a m)ᴴ *ᵥ y) b v =
      (H x a b)ᴴ *ᵥ R.leftMul (genMul σ [x] [x, x] x rfl rfl c) y b v := by
  set Hd : ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ :=
    fun y a b => (H y a b)ᴴ
  have hcd : (R.map c a b)ᴴ * shapeAt P.fibre σ Hd [x, x] 0 a b =
      shapeAt P.fibre σ Hd [x] 0 a b * (R.map c a b)ᴴ := by
    have e := congrArg Matrix.conjTranspose (hc a b)
    simp only [conjTranspose_mul, shapeAt_adjoint P σ H] at e
    exact e
  have h2 := shapeAt_cons_zero_mulVec P.fibre σ Hd x [x] a b m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)
  have h3 : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ Hd [x, x] 0 a b *ᵥ
      (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ relTensorVec m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v))) =
      shapeAt P.fibre σ Hd [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ
        (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ relTensorVec m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v))) := by
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hcd]
  have h4 : ∀ w, R.map (oneRead σ x) a b *ᵥ (shapeAt P.fibre σ Hd [x] 0 a b *ᵥ w) =
      Hd x a b *ᵥ (R.map (oneRead σ x) a b *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, map_oneRead_shapeAt P σ x Hd a b]
  rw [leftMul_genMul, leftMul_genMul]
  change R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
    relTensorVec m (Hd x a m *ᵥ y) ((R.map (oneRead σ x) m b)ᴴ *ᵥ v))) = Hd x a b *ᵥ _
  erw [← h2]
  rw [h3, h4]

/-! ## Grade readers of a coupon adding the grades -/

section Sums

variable {ι : Type} [Fintype ι]

/-- The relative Kronecker product is additive in its left factor. -/
theorem relKron_sum_left {X Y X' Y' : Word L} (A : ι → ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ)
    (B : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ) (a c : Lab) :
    relKron P.fibre (fun a b => ∑ g, A g a b) B a c = ∑ g, relKron P.fibre (A g) B a c := by
  ext ⟨b, i, j⟩ ⟨b', i', j'⟩
  simp only [relKron, Matrix.sum_apply, blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  · simp

/-- The relative Kronecker product is additive in its right factor. -/
theorem relKron_sum_right {X Y X' Y' : Word L} (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ)
    (B : ι → ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ) (a c : Lab) :
    relKron P.fibre A (fun a b => ∑ g, B g a b) a c = ∑ g, relKron P.fibre A (B g) a c := by
  ext ⟨b, i, j⟩ ⟨b', i', j'⟩
  simp only [relKron, Matrix.sum_apply, blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
  · simp

/-- **Operators at a position of a word whose blocks resolve the identity resolve the identity.** -/
theorem sum_shapeAt_eq_one
    (H : ι → ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)
    (hH : ∀ y a b, ∑ g, H g y a b = 1) :
    ∀ (w : List (Fin n)) (k : ℕ), k < w.length → ∀ a c, ∑ g, shapeAt P.fibre σ (H g) w k a c = 1
  | [], _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | y :: u, 0, _, a, c => by
    simp only [shapeAt]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← relKron_sum_left P]
    simp only [hH]
    have e : relKron P.fibre (fun a b => (1 : Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ))
        (fun a b => (1 : Matrix (R.Idx (ofList σ u) a b) (R.Idx (ofList σ u) a b) ℂ)) a c = 1 := by
      simp only [relKron, one_kronecker_one]
      exact Matrix.blockDiagonal'_one
    erw [e]
    rw [Matrix.mul_one, (R.j_unitary _ _ a c).2]
  | y :: u, m + 1, hk, a, c => by
    simp only [shapeAt]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← relKron_sum_right P]
    have ih : (fun a b => ∑ g, shapeAt P.fibre σ (H g) u m a b) = fun a b => 1 :=
      funext fun a => funext fun b => sum_shapeAt_eq_one H hH u m (by simp at hk; omega) a b
    erw [ih]
    have e : relKron P.fibre (fun a b => (1 : Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ))
        (fun a b => (1 : Matrix (R.Idx (ofList σ u) a b) (R.Idx (ofList σ u) a b) ℂ)) a c = 1 := by
      simp only [relKron, one_kronecker_one]
      exact Matrix.blockDiagonal'_one
    erw [e]
    rw [Matrix.mul_one, (R.j_unitary _ _ a c).2]

end Sums

section Grades

variable {G : Type} [Fintype G] [_root_.Group G]
  (Pg : G → ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)

/-- **Grade readers pass the product of a vector of the unit grade on the right factor** when the coupon adds the
grades of its outputs: `P_{g₁} ⊗ P_{g₂} c P_g = 0` off `g = g₂ g₁`. -/
theorem leftMul_genMul_grade (hherm : ∀ g y a b, (Pg g y a b)ᴴ = Pg g y a b)
    (hsum : ∀ y a b, ∑ g, Pg g y a b = 1)
    (hc : ∀ (g g₁ g₂ : G) a b, g ≠ g₂ * g₁ → shapeAt P.fibre σ (Pg g₁) [x, x] 0 a b *
      shapeAt P.fibre σ (Pg g₂) [x, x] 1 a b * R.map c a b * shapeAt P.fibre σ (Pg g) [x] 0 a b = 0)
    (g : G) {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (hy : Pg 1 x a m *ᵥ y = y)
    (v : R.Idx (.letter (σ x)) m b → ℂ) :
    R.leftMul (genMul σ [x] [x, x] x rfl rfl c) y b (Pg g x m b *ᵥ v) =
      Pg g x a b *ᵥ R.leftMul (genMul σ [x] [x, x] x rfl rfl c) y b v := by
  have hP : ∀ h : G, (fun y a b => (Pg h y a b)ᴴ) = Pg h := fun h =>
    funext fun y => funext fun a => funext fun b => hherm h y a b
  -- the adjoint of the grade law
  have hd : ∀ (g₂ : G) a b, g ≠ g₂ →
      shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg g₂) [x, x] 1 a b *
        shapeAt P.fibre σ (Pg 1) [x, x] 0 a b = 0 := fun g₂ a b h => by
    have e := congrArg Matrix.conjTranspose (hc g 1 g₂ a b (by rwa [mul_one]))
    simp only [conjTranspose_mul, conjTranspose_zero, shapeAt_adjoint P σ, hP, Matrix.mul_assoc] at e
    simpa only [Matrix.mul_assoc] using e
  have hd' : ∀ (g' : G) a b, g' ≠ g →
      shapeAt P.fibre σ (Pg g') [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg g) [x, x] 1 a b *
        shapeAt P.fibre σ (Pg 1) [x, x] 0 a b = 0 := fun g' a b h => by
    have e := congrArg Matrix.conjTranspose (hc g' 1 g a b (by rwa [mul_one]))
    simp only [conjTranspose_mul, conjTranspose_zero, shapeAt_adjoint P σ, hP, Matrix.mul_assoc] at e
    simpa only [Matrix.mul_assoc] using e
  set w := R.J (.letter (σ x)) (ofList σ [x]) a b *ᵥ
    relTensorVec (I₁ := fun k => R.Idx (.letter (σ x)) a k) (I₂ := fun k => R.Idx (ofList σ [x]) k b) m y
      ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)
  have hw : shapeAt P.fibre σ (Pg 1) [x, x] 0 a b *ᵥ w = w := by
    have hs := shapeAt_cons_zero_mulVec P.fibre σ (Pg 1) x [x] a b m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)
    erw [hs, hy]
  have hS1 : ∑ h, shapeAt P.fibre σ (Pg h) [x, x] 1 a b = 1 := sum_shapeAt_eq_one P σ Pg hsum [x, x] 1 (by simp) a b
  have hT : ∑ h, shapeAt P.fibre σ (Pg h) [x] 0 a b = 1 := sum_shapeAt_eq_one P σ Pg hsum [x] 0 (by simp) a b
  -- the two sides at the joined vector
  have key : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ (Pg g) [x, x] 1 a b *ᵥ w) =
      shapeAt P.fibre σ (Pg g) [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ w) := by
    have e1 : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ (Pg g) [x, x] 1 a b *ᵥ w) =
        (shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg g) [x, x] 1 a b *
          shapeAt P.fibre σ (Pg 1) [x, x] 0 a b) *ᵥ w := by
      have : (R.map c a b)ᴴ = ∑ h, shapeAt P.fibre σ (Pg h) [x] 0 a b * (R.map c a b)ᴴ := by
        rw [← Matrix.sum_mul, hT, Matrix.one_mul]
      conv_lhs => rw [← hw, this]
      rw [Matrix.sum_mulVec, Finset.sum_eq_single g]
      · simp only [mulVec_mulVec, Matrix.mul_assoc]
      · intro h _ hh
        have h0 := hd' h a b hh
        simp only [Matrix.mul_assoc] at h0
        simp only [mulVec_mulVec, Matrix.mul_assoc, h0, Matrix.zero_mulVec]
      · simp
    have e2 : shapeAt P.fibre σ (Pg g) [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ w) =
        (shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg g) [x, x] 1 a b *
          shapeAt P.fibre σ (Pg 1) [x, x] 0 a b) *ᵥ w := by
      have : shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ =
          ∑ h, shapeAt P.fibre σ (Pg g) [x] 0 a b * (R.map c a b)ᴴ * shapeAt P.fibre σ (Pg h) [x, x] 1 a b := by
        rw [← Matrix.mul_sum, hS1, Matrix.mul_one]
      conv_lhs => rw [← hw, mulVec_mulVec, this]
      rw [Matrix.sum_mulVec, Finset.sum_eq_single g]
      · simp only [mulVec_mulVec, Matrix.mul_assoc]
      · intro h _ hh
        have h0 := hd h a b (Ne.symm hh)
        simp only [Matrix.mul_assoc] at h0
        simp only [mulVec_mulVec, Matrix.mul_assoc, h0, Matrix.zero_mulVec]
      · simp
    rw [e1, e2]
  have h1 : (R.map (oneRead σ x) m b)ᴴ *ᵥ (Pg g x m b *ᵥ v) =
      shapeAt P.fibre σ (Pg g) [x] 0 m b *ᵥ ((R.map (oneRead σ x) m b)ᴴ *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, shapeAt_map_oneRead_adj P σ x (Pg g) m b]
  have h2 := shapeAt_cons_succ_mulVec P.fibre σ (Pg g) x [x] 0 a b m y ((R.map (oneRead σ x) m b)ᴴ *ᵥ v)
  rw [leftMul_genMul, leftMul_genMul, h1]
  erw [← h2]
  rw [key, Matrix.mulVec_mulVec (M := R.map (oneRead σ x) a b), map_oneRead_shapeAt P σ x (Pg g) a b,
    ← mulVec_mulVec]

end Grades

/-! ## On words identified with `[x]` and `[x, x]` -/

section Words

variable (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [x, x]) (c' : F.homSpan (ofList σ w₁) (ofList σ w₂))

include hw₁ hw₂ in
/-- Left multiplication by a generated product, at the right factor. -/
theorem leftMul_genMul_right_of
    (hc : ∀ a b, shapeAt P.fibre σ H w₂ 1 a b * R.map c' a b = R.map c' a b * shapeAt P.fibre σ H w₁ 0 a b)
    {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (v : R.Idx (.letter (σ x)) m b → ℂ) :
    R.leftMul (genMul σ w₁ w₂ x hw₁ hw₂ c') y b ((H x m b)ᴴ *ᵥ v) =
      (H x a b)ᴴ *ᵥ R.leftMul (genMul σ w₁ w₂ x hw₁ hw₂ c') y b v := by
  subst hw₁ hw₂
  exact leftMul_genMul_right P σ x H c' hc y v

include hw₁ hw₂ in
/-- Left multiplication by a generated product, at the left factor. -/
theorem leftMul_genMul_left_of
    (hc : ∀ a b, shapeAt P.fibre σ H w₂ 0 a b * R.map c' a b = R.map c' a b * shapeAt P.fibre σ H w₁ 0 a b)
    {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (v : R.Idx (.letter (σ x)) m b → ℂ) :
    R.leftMul (genMul σ w₁ w₂ x hw₁ hw₂ c') ((H x a m)ᴴ *ᵥ y) b v =
      (H x a b)ᴴ *ᵥ R.leftMul (genMul σ w₁ w₂ x hw₁ hw₂ c') y b v := by
  subst hw₁ hw₂
  exact leftMul_genMul_left P σ x H c' hc y v

include hw₁ hw₂ in
/-- Left multiplication by a generated product respects the grades. -/
theorem leftMul_genMul_grade_of {G : Type} [Fintype G] [_root_.Group G]
    (Pg : G → ∀ y : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ y)) a b) (R.Idx (.letter (σ y)) a b) ℂ)
    (hherm : ∀ g y a b, (Pg g y a b)ᴴ = Pg g y a b) (hsum : ∀ y a b, ∑ g, Pg g y a b = 1)
    (hc : ∀ (g g₁ g₂ : G) a b, g ≠ g₂ * g₁ → shapeAt P.fibre σ (Pg g₁) w₂ 0 a b *
      shapeAt P.fibre σ (Pg g₂) w₂ 1 a b * R.map c' a b * shapeAt P.fibre σ (Pg g) w₁ 0 a b = 0)
    (g : G) {a m b : Lab} (y : R.Idx (.letter (σ x)) a m → ℂ) (hy : Pg 1 x a m *ᵥ y = y)
    (v : R.Idx (.letter (σ x)) m b → ℂ) :
    R.leftMul (genMul σ w₁ w₂ x hw₁ hw₂ c') y b (Pg g x m b *ᵥ v) =
      Pg g x a b *ᵥ R.leftMul (genMul σ w₁ w₂ x hw₁ hw₂ c') y b v := by
  subst hw₁ hw₂
  exact leftMul_genMul_grade P σ x c' Pg hherm hsum hc g y hy v

end Words

end SymPlGH.Evaluation.Ordinary.TypedRecord
