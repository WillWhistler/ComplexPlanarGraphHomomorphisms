module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GenMulFactors
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedAdjoint

/-!
# The factors of the adjoint of a coupon from one letter to two

Section 17 (the units act on the left and on the right factors),
Lemma 17.7 (the right action on the odd letter through the split).

The adjoint `adj12` of a coupon `c` from the word `[x]` to `[x, y]` between the right unitors is a map from two letters
to one. In the fibre its right multiplication by a vector of `y` is the adjoint of the coupon on the joined vectors
(`rightMul_adj12`). When the coupon carries an operator on its input to the operator at the first position of its
output, the adjoint operator passes the right multiplication on the left factor (`rightMul_adj12_left`); at the second
position, on the right factor (`rightMul_adj12_right`); and an operator at the first position of the output equal on
the image of the coupon to one at the second moves from the left factor to the right (`rightMul_adj12_mid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.RegularFermionFibre (shapeAt_cons_zero_mulVec shapeAt_cons_succ_mulVec)
open scoped Kronecker

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (P : PlainPalette R line neutral evenSort reader) {n : ℕ} (σ : Fin n → L) (x y : Fin n)
  (c : F.homSpan (ofList σ [x]) (ofList σ [x, y]))

/-- **The right multiplication through the adjoint of a coupon from one letter to two**: the adjoint of the coupon on
the first vector joined with the second joined with the unit point. -/
theorem rightMul_adj12 {a m b : Lab} (v : R.Idx (.letter (σ x)) a m → ℂ) (w : R.Idx (.letter (σ y)) m b → ℂ) :
    R.rightMul (adj12 σ [x] [x, y] x x y rfl rfl c) w a v =
      R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ
        relTensorVec (I₁ := fun k => R.Idx (.letter (σ x)) a k) (I₂ := fun k => R.Idx (ofList σ [y]) k b) m v
          ((R.map (oneRead σ y) m b)ᴴ *ᵥ w))) := by
  have hn := R.j_natural ⟨1, F.one_mem (.letter (σ x))⟩ ⟨(oneRead σ y).1ᴴ, F.adjoint_mem (oneRead σ y).2⟩ a b m v w
  rw [R.map_one, one_mulVec, R.map_adjoint] at hn
  have e1 := R.map_comp (⟨(1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (oneRead σ y).1ᴴ,
      F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ y).2)⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.letter (σ y))) (ofList σ [x, y])) ⟨c.1ᴴ, F.adjoint_mem c.2⟩ a b
  have e2 := R.map_comp (⟨c.1ᴴ * ((1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (oneRead σ y).1ᴴ),
      F.comp_mem (F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ y).2)) (F.adjoint_mem c.2)⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.letter (σ y))) (ofList σ [x])) (oneRead σ x) a b
  rw [R.map_adjoint] at e1
  simp only [RegularFibre.rightMul, adj12]
  erw [e2, e1]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  erw [hn]

variable (H : ∀ t : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ t)) a b) (R.Idx (.letter (σ t)) a b) ℂ)

/-- **An operator the coupon carries to the first position of its output passes the right multiplication on the left
factor**, adjoint. -/
theorem rightMul_adj12_left
    (hc : ∀ a b, shapeAt P.fibre σ H [x, y] 0 a b * R.map c a b = R.map c a b * shapeAt P.fibre σ H [x] 0 a b)
    {a m b : Lab} (v : R.Idx (.letter (σ x)) a m → ℂ) (w : R.Idx (.letter (σ y)) m b → ℂ) :
    R.rightMul (adj12 σ [x] [x, y] x x y rfl rfl c) w a ((H x a m)ᴴ *ᵥ v) =
      (H x a b)ᴴ *ᵥ R.rightMul (adj12 σ [x] [x, y] x x y rfl rfl c) w a v := by
  set Hd : ∀ t : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ t)) a b) (R.Idx (.letter (σ t)) a b) ℂ :=
    fun t a b => (H t a b)ᴴ
  have hcd : (R.map c a b)ᴴ * shapeAt P.fibre σ Hd [x, y] 0 a b =
      shapeAt P.fibre σ Hd [x] 0 a b * (R.map c a b)ᴴ := by
    have e := congrArg Matrix.conjTranspose (hc a b)
    simp only [conjTranspose_mul, shapeAt_adjoint P σ H] at e
    exact e
  have h2 := shapeAt_cons_zero_mulVec P.fibre σ Hd x [y] a b m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w)
  have h3 : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ Hd [x, y] 0 a b *ᵥ
      (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ relTensorVec m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w))) =
      shapeAt P.fibre σ Hd [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ
        (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ relTensorVec m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w))) := by
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hcd]
  have h4 : ∀ t, R.map (oneRead σ x) a b *ᵥ (shapeAt P.fibre σ Hd [x] 0 a b *ᵥ t) =
      Hd x a b *ᵥ (R.map (oneRead σ x) a b *ᵥ t) := fun t => by
    rw [mulVec_mulVec, mulVec_mulVec, map_oneRead_shapeAt P σ x Hd a b]
  rw [rightMul_adj12, rightMul_adj12]
  change R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ
    relTensorVec m (Hd x a m *ᵥ v) ((R.map (oneRead σ y) m b)ᴴ *ᵥ w))) = Hd x a b *ᵥ _
  erw [← h2]
  rw [h3, h4]

/-- **An operator the coupon carries to the second position of its output passes the right multiplication on the
right factor**, adjoint. -/
theorem rightMul_adj12_right
    (hc : ∀ a b, shapeAt P.fibre σ H [x, y] 1 a b * R.map c a b = R.map c a b * shapeAt P.fibre σ H [x] 0 a b)
    {a m b : Lab} (v : R.Idx (.letter (σ x)) a m → ℂ) (w : R.Idx (.letter (σ y)) m b → ℂ) :
    R.rightMul (adj12 σ [x] [x, y] x x y rfl rfl c) ((H y m b)ᴴ *ᵥ w) a v =
      (H x a b)ᴴ *ᵥ R.rightMul (adj12 σ [x] [x, y] x x y rfl rfl c) w a v := by
  set Hd : ∀ t : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ t)) a b) (R.Idx (.letter (σ t)) a b) ℂ :=
    fun t a b => (H t a b)ᴴ
  have hcd : (R.map c a b)ᴴ * shapeAt P.fibre σ Hd [x, y] 1 a b =
      shapeAt P.fibre σ Hd [x] 0 a b * (R.map c a b)ᴴ := by
    have e := congrArg Matrix.conjTranspose (hc a b)
    simp only [conjTranspose_mul, shapeAt_adjoint P σ H] at e
    exact e
  have h1 : (R.map (oneRead σ y) m b)ᴴ *ᵥ (Hd y m b *ᵥ w) =
      shapeAt P.fibre σ Hd [y] 0 m b *ᵥ ((R.map (oneRead σ y) m b)ᴴ *ᵥ w) := by
    rw [mulVec_mulVec, mulVec_mulVec, shapeAt_map_oneRead_adj P σ y Hd m b]
  have h2 := shapeAt_cons_succ_mulVec P.fibre σ Hd x [y] 0 a b m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w)
  have h3 : (R.map c a b)ᴴ *ᵥ (shapeAt P.fibre σ Hd [x, y] 1 a b *ᵥ
      (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ relTensorVec m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w))) =
      shapeAt P.fibre σ Hd [x] 0 a b *ᵥ ((R.map c a b)ᴴ *ᵥ
        (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ relTensorVec m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w))) := by
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hcd]
  have h4 : ∀ t, R.map (oneRead σ x) a b *ᵥ (shapeAt P.fibre σ Hd [x] 0 a b *ᵥ t) =
      Hd x a b *ᵥ (R.map (oneRead σ x) a b *ᵥ t) := fun t => by
    rw [mulVec_mulVec, mulVec_mulVec, map_oneRead_shapeAt P σ x Hd a b]
  rw [rightMul_adj12, rightMul_adj12]
  change R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ
    relTensorVec m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ (Hd y m b *ᵥ w)))) = Hd x a b *ᵥ _
  rw [h1]
  erw [← h2]
  rw [h3, h4]

/-- **An operator at the first position of the output equal on the image of the coupon to one at the second moves
from the left factor of the right multiplication to the right factor**, adjoint. -/
theorem rightMul_adj12_mid
    (H' : ∀ t : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ t)) a b) (R.Idx (.letter (σ t)) a b) ℂ)
    (hc : ∀ a b, shapeAt P.fibre σ H [x, y] 0 a b * R.map c a b = shapeAt P.fibre σ H' [x, y] 1 a b * R.map c a b)
    {a m b : Lab} (v : R.Idx (.letter (σ x)) a m → ℂ) (w : R.Idx (.letter (σ y)) m b → ℂ) :
    R.rightMul (adj12 σ [x] [x, y] x x y rfl rfl c) w a ((H x a m)ᴴ *ᵥ v) =
      R.rightMul (adj12 σ [x] [x, y] x x y rfl rfl c) ((H' y m b)ᴴ *ᵥ w) a v := by
  set Hd : ∀ t : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ t)) a b) (R.Idx (.letter (σ t)) a b) ℂ :=
    fun t a b => (H t a b)ᴴ
  set Hd' : ∀ t : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ t)) a b) (R.Idx (.letter (σ t)) a b) ℂ :=
    fun t a b => (H' t a b)ᴴ
  have hcd : (R.map c a b)ᴴ * shapeAt P.fibre σ Hd [x, y] 0 a b =
      (R.map c a b)ᴴ * shapeAt P.fibre σ Hd' [x, y] 1 a b := by
    have e := congrArg Matrix.conjTranspose (hc a b)
    simp only [conjTranspose_mul, shapeAt_adjoint P σ H, shapeAt_adjoint P σ H'] at e
    exact e
  have h1 : (R.map (oneRead σ y) m b)ᴴ *ᵥ (Hd' y m b *ᵥ w) =
      shapeAt P.fibre σ Hd' [y] 0 m b *ᵥ ((R.map (oneRead σ y) m b)ᴴ *ᵥ w) := by
    rw [mulVec_mulVec, mulVec_mulVec, shapeAt_map_oneRead_adj P σ y Hd' m b]
  have h2 := shapeAt_cons_succ_mulVec P.fibre σ Hd' x [y] 0 a b m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w)
  have h2' := shapeAt_cons_zero_mulVec P.fibre σ Hd x [y] a b m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ w)
  rw [rightMul_adj12, rightMul_adj12]
  change R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ
    relTensorVec m (Hd x a m *ᵥ v) ((R.map (oneRead σ y) m b)ᴴ *ᵥ w))) =
    R.map (oneRead σ x) a b *ᵥ ((R.map c a b)ᴴ *ᵥ (R.J (.letter (σ x)) (ofList σ [y]) a b *ᵥ
    relTensorVec m v ((R.map (oneRead σ y) m b)ᴴ *ᵥ (Hd' y m b *ᵥ w))))
  rw [h1]
  erw [← h2, ← h2']
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hcd]

/-! ## On words identified with `[x]` and `[x, y]` -/

section Words

variable (w₁ w₂ : List (Fin n)) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [x, y]) (c' : F.homSpan (ofList σ w₁) (ofList σ w₂))

include hw₁ hw₂ in
/-- Right multiplication by the adjoint of a one-to-two coupon, at the left factor. -/
theorem rightMul_adj12_left_of
    (hc : ∀ a b, shapeAt P.fibre σ H w₂ 0 a b * R.map c' a b = R.map c' a b * shapeAt P.fibre σ H w₁ 0 a b)
    {a m b : Lab} (v : R.Idx (.letter (σ x)) a m → ℂ) (w : R.Idx (.letter (σ y)) m b → ℂ) :
    R.rightMul (adj12 σ w₁ w₂ x x y hw₁ hw₂ c') w a ((H x a m)ᴴ *ᵥ v) =
      (H x a b)ᴴ *ᵥ R.rightMul (adj12 σ w₁ w₂ x x y hw₁ hw₂ c') w a v := by
  subst hw₁ hw₂
  exact rightMul_adj12_left P σ x y c' H hc v w

include hw₁ hw₂ in
/-- Right multiplication by the adjoint of a one-to-two coupon, at the right factor. -/
theorem rightMul_adj12_right_of
    (hc : ∀ a b, shapeAt P.fibre σ H w₂ 1 a b * R.map c' a b = R.map c' a b * shapeAt P.fibre σ H w₁ 0 a b)
    {a m b : Lab} (v : R.Idx (.letter (σ x)) a m → ℂ) (w : R.Idx (.letter (σ y)) m b → ℂ) :
    R.rightMul (adj12 σ w₁ w₂ x x y hw₁ hw₂ c') ((H y m b)ᴴ *ᵥ w) a v =
      (H x a b)ᴴ *ᵥ R.rightMul (adj12 σ w₁ w₂ x x y hw₁ hw₂ c') w a v := by
  subst hw₁ hw₂
  exact rightMul_adj12_right P σ x y c' H hc v w

include hw₁ hw₂ in
/-- Right multiplication by the adjoint of a one-to-two coupon, through the middle. -/
theorem rightMul_adj12_mid_of
    (H' : ∀ t : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ t)) a b) (R.Idx (.letter (σ t)) a b) ℂ)
    (hc : ∀ a b, shapeAt P.fibre σ H w₂ 0 a b * R.map c' a b = shapeAt P.fibre σ H' w₂ 1 a b * R.map c' a b)
    {a m b : Lab} (v : R.Idx (.letter (σ x)) a m → ℂ) (w : R.Idx (.letter (σ y)) m b → ℂ) :
    R.rightMul (adj12 σ w₁ w₂ x x y hw₁ hw₂ c') w a ((H x a m)ᴴ *ᵥ v) =
      R.rightMul (adj12 σ w₁ w₂ x x y hw₁ hw₂ c') ((H' y m b)ᴴ *ᵥ w) a v := by
  subst hw₁ hw₂
  exact rightMul_adj12_mid P σ x y c' H H' hc v w

end Words

end SymPlGH.Evaluation.Ordinary.TypedRecord
