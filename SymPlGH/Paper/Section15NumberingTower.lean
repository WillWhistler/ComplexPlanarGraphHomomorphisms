module

public import SymPlGH.Paper.Section15ReferenceExtension
public import SymPlGH.Paper.Section15FrobeniusTraceForm

/-!
# Central elements passed by the algebra, along an extension of a reference

Let `E` be a passed algebra of a reference `(X, m, η)` with passage `ρ`, and `X ⋈ N` the extension. An element
`x` of the reference is **passed unchanged** by the algebra when `ρ (x ⊗ n) = n ⊗ x`
(`MatrixPassNatural unitCarrierPassage ρ x`, as for the unit). Then:

* `transparent_apply`: the inverse passage moves the algebra past `x` unchanged;
* `ext_rightAction_extK`: **the right multiplication by `x ⊗ η_N` is `R(x) ⊗ 1`**;
* `ext_central_extK`: so if `x` is central (`L(x) = R(x)`), so is `x ⊗ η_N`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

namespace PassedAlgebra

variable (E : PassedAlgebra m η)

/-- An element passed unchanged by the algebra is passed unchanged by the inverse passage. -/
theorem transparent_apply {x : Matrix X Unit ℂ} (hx : MatrixPassNatural unitCarrierPassage E.ρ x)
    (s : X) (y y₁ : E.N) : ∑ g, E.ρᴴ (s, y) (y₁, g) * x g () = if y = y₁ then x s () else 0 := by
  have h2 : x ⊗ₖ (1 : Matrix E.N E.N ℂ) = E.ρᴴ * (((1 : Matrix E.N E.N ℂ) ⊗ₖ x) *
      (unitCarrierPassage : Matrix (E.N × Unit) (Unit × E.N) ℂ)) := by
    unfold MatrixPassNatural at hx
    rw [← hx, ← Matrix.mul_assoc, E.ρu, Matrix.one_mul]
  have h := congrFun (congrFun h2 (s, y)) ((), y₁)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitCarrierPassage, Matrix.submatrix_apply, Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at h
  rw [h, Fintype.sum_eq_single y₁ fun a ha => Finset.sum_eq_zero fun _ _ => if_neg ha]
  simp

/-- **The right multiplication by `x ⊗ η_N`** for an element passed unchanged by the algebra is `R(x) ⊗ 1`. -/
theorem ext_rightAction_extK {x : Matrix X Unit ℂ} (hx : MatrixPassNatural unitCarrierPassage E.ρ x) :
    frobeniusRightAction E.extMul (E.extK * x) = frobeniusRightAction m x ⊗ₖ (1 : Matrix E.N E.N ℂ) := by
  ext ⟨g, y⟩ ⟨g₁, y₁⟩
  rw [rightAction_apply, extK_mul_col, Matrix.kroneckerMap_apply, rightAction_apply]
  simp only [extMul, openedMul, Matrix.of_apply, Fintype.sum_prod_type, columnTensor_apply, Matrix.one_apply]
  have hu := unit_right_apply E.lawsN
  calc ∑ g₂, ∑ y₂, (∑ s, ∑ y', m g (g₁, s) * E.ρᴴ (s, y') (y₁, g₂) * E.mN y (y', y₂)) * (x g₂ () * E.ηN y₂ ())
      = ∑ s, ∑ y', m g (g₁, s) * (∑ g₂, E.ρᴴ (s, y') (y₁, g₂) * x g₂ ()) *
          (∑ y₂, E.mN y (y', y₂) * E.ηN y₂ ()) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum_perm4]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [E.transparent_apply hx, hu, mul_ite, mul_zero, mul_one, ite_mul, zero_mul]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        split_ifs <;> simp

/-- **A central element passed unchanged by the algebra stays central** in the extension. -/
theorem ext_central_extK {x : Matrix X Unit ℂ} (hx : MatrixPassNatural unitCarrierPassage E.ρ x)
    (hc : frobeniusLeftAction m x = frobeniusRightAction m x) :
    frobeniusLeftAction E.extMul (E.extK * x) = frobeniusRightAction E.extMul (E.extK * x) := by
  rw [ext_leftAction_extK, E.ext_rightAction_extK hx, hc]

/-- An element passed unchanged by the algebra, with the unit of the algebra beside it, is passed unchanged by a
further passage through the extension. -/
theorem extK_transparent {x : Matrix X Unit ℂ} (hx : MatrixPassNatural unitCarrierPassage E.ρ x)
    {σ : Matrix (E.N × E.N) (E.N × E.N) ℂ} (hσ : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    MatrixPassNatural unitCarrierPassage (extLetterPass E.ρ σ) (E.extK * x) := by
  rw [extK_mul_col]
  exact MatrixPassNatural.joint_transparent_point E.ρ σ x E.ηN hx hσ

end PassedAlgebra

section LeftHom

variable {G : Type} [Fintype G] [DecidableEq G] {M : Matrix G (G × G) ℂ} {u : Matrix G Unit ℂ}

/-- **Left multiplication is multiplicative**: `L(L(a) b) = L(a) L(b)`. -/
theorem leftAction_leftAction (laws : SpecialDaggerFrobeniusMatrix M u 1) (a b : Matrix G Unit ℂ) :
    frobeniusLeftAction M (frobeniusLeftAction M a * b) = frobeniusLeftAction M a * frobeniusLeftAction M b := by
  have hi : IntertwinesRightProduct M (frobeniusLeftAction M a * frobeniusLeftAction M b) := by
    have ha := frobeniusLeftAction_intertwines M a laws.assoc
    have hb := frobeniusLeftAction_intertwines M b laws.assoc
    change _ * M = M * (_ ⊗ₖ (1 : Matrix G G ℂ)) at ha hb ⊢
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have h := IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) hi
  rw [Matrix.mul_assoc, frobeniusLeftAction_at_unit M b u 1 laws.rightUnit, Matrix.one_mul] at h
  exact h.symm

end LeftHom

section CupLetter

variable {N Y : Type} [Fintype N] [DecidableEq N] [Fintype Y] [DecidableEq Y] {mN : Matrix N (N × N) ℂ}
  {ηN : Matrix N Unit ℂ} {c : Matrix (Y × N) (N × Y) ℂ}

/-- **A letter passing the coproduct and the unit passes the cup**, on entries. -/
theorem cup_passes_letter_apply (natMul : MatrixPassNatural c (successiveCablePassage c c) mNᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage c ηN) (y₀ : Y) (u s : N) (y : Y) :
    ∑ g₁, ∑ y₁, ∑ t, c (y₀, u) (g₁, t) * c (t, s) (y₁, y) * algCup mN ηN (g₁, y₁) () =
      if y₀ = y then algCup mN ηN (u, s) () else 0 := by
  have hP : MatrixPassNatural unitCarrierPassage (successiveCablePassage c c) (algCup mN ηN) :=
    natMul.mul natUnit
  have h := congrFun (congrFun hP (y₀, (u, s))) ((), y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, successiveCablePassage, passageBlock, unitCarrierPassage, Matrix.submatrix_apply,
    Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul] at h
  rw [← h]

end CupLetter

section NewWire

variable (E : PassedAlgebra m η) {σ : Matrix (E.N × E.N) (E.N × E.N) ℂ}

/-- The cup of the algebra with the unit of the reference beside it, `η ⊗ mNᴴ ηN`. -/
def unitCup : Matrix ((X × E.N) × E.N) Unit ℂ :=
  Matrix.of fun xab _ => η xab.1.1 () * algCup E.mN E.ηN (xab.1.2, xab.2) ()

theorem newWire_leftAction_raw (g : X) (y z : E.N) (g₁ : X) (y₁ z₁ : E.N) :
    frobeniusLeftAction (openedMul E.extMul (extLetterPass E.ρ σ)ᴴ E.mN) (unitCup E) ((g, y), z) ((g₁, y₁), z₁) =
      ∑ y', ∑ t', ∑ s₂, ∑ z',
        (∑ y₂, ∑ z₂, ∑ s₁, ∑ t, ∑ g₂, m g (g₂, t) * η g₂ () * star (E.ρ (y₂, s₁) (t, y')) *
            star (E.ρ (z₂, g₁) (s₁, t')) * algCup E.mN E.ηN (y₂, z₂) ()) *
          (E.mN y (y', s₂) * star (σ (t', y₁) (s₂, z')) * E.mN z (z', z₁)) := by
  rw [leftAction_apply]
  simp only [openedMul, PassedAlgebra.extMul, Matrix.of_apply, Fintype.sum_prod_type, unitCup,
    Matrix.conjTranspose_apply, extLetterPass, successiveCablePassage, passageBlock, Matrix.mul_apply,
    star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun ⟨g₂, y₂, z₂, s₁, s₂, z', t', t, y'⟩ => ⟨y', t', s₂, z', y₂, z₂, s₁, t, g₂⟩
      invFun := fun ⟨y', t', s₂, z', y₂, z₂, s₁, t, g₂⟩ => ⟨g₂, y₂, z₂, s₁, s₂, z', t', t, y'⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
        simp only [Equiv.coe_fn_mk]; ring)

theorem newWire_rightAction_raw (g : X) (y z : E.N) (g₁ : X) (y₁ z₁ : E.N) :
    frobeniusRightAction (openedMul E.extMul (extLetterPass E.ρ σ)ᴴ E.mN) (unitCup E) ((g, y), z) ((g₁, y₁), z₁) =
      ∑ s₂, ∑ z', ∑ y₂, ∑ z₂,
        (∑ t, ∑ y', ∑ s₁, ∑ t', ∑ g₂, m g (g₁, t) * star (E.ρ (y₁, s₁) (t, y')) * E.mN y (y', s₂) *
            (star (E.ρ (z₁, g₂) (s₁, t')) * star (σ (t', y₂) (s₂, z'))) * η g₂ ()) *
          E.mN z (z', z₂) * algCup E.mN E.ηN (y₂, z₂) () := by
  rw [rightAction_apply]
  simp only [openedMul, PassedAlgebra.extMul, Matrix.of_apply, Fintype.sum_prod_type, unitCup,
    Matrix.conjTranspose_apply, extLetterPass, successiveCablePassage, passageBlock, Matrix.mul_apply,
    star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun ⟨g₂, y₂, z₂, s₁, s₂, z', t', t, y'⟩ => ⟨s₂, z', y₂, z₂, t, y', s₁, t', g₂⟩
      invFun := fun ⟨s₂, z', y₂, z₂, t, y', s₁, t', g₂⟩ => ⟨g₂, y₂, z₂, s₁, s₂, z', t', t, y'⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
        simp only [Equiv.coe_fn_mk]; ring)

variable {E} in
/-- **Left multiplication by the cup beside the unit of the reference** is `1 ⊗ mNᴴ mN`: the cup passes the
reference along both legs, and on the two copies of the algebra it acts as on `N ⋈ N`. -/
theorem newWire_leftAction (laws : SpecialDaggerFrobeniusMatrix m η 1) (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (hcomm : E.mN * σ = E.mN) (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    frobeniusLeftAction (openedMul E.extMul (extLetterPass E.ρ σ)ᴴ E.mN) (unitCup E) =
      Matrix.of fun p q => if p.1.1 = q.1.1 then (E.mNᴴ * E.mN) (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  ext ⟨⟨g, y⟩, z⟩ ⟨⟨g₁, y₁⟩, z₁⟩
  rw [newWire_leftAction_raw, Matrix.of_apply]
  have hJ : ∀ y' t', (∑ y₂, ∑ z₂, ∑ s₁, ∑ t, ∑ g₂, m g (g₂, t) * η g₂ () * star (E.ρ (y₂, s₁) (t, y')) *
      star (E.ρ (z₂, g₁) (s₁, t')) * algCup E.mN E.ηN (y₂, z₂) ()) =
      if g = g₁ then algCup E.mN E.ηN (y', t') () else 0 := fun y' t' => by
    have hu : ∀ t, ∑ g₂, m g (g₂, t) * η g₂ () = if g = t then 1 else 0 := unit_left_apply laws g
    have e1 : ∀ y₂ z₂ s₁, (∑ t, ∑ g₂, m g (g₂, t) * η g₂ () * star (E.ρ (y₂, s₁) (t, y')) *
        star (E.ρ (z₂, g₁) (s₁, t')) * algCup E.mN E.ηN (y₂, z₂) ()) =
        E.ρᴴ (g, y') (y₂, s₁) * E.ρᴴ (s₁, t') (z₂, g₁) * algCup E.mN E.ηN (y₂, z₂) () := fun y₂ z₂ s₁ => by
      have : ∀ t, (∑ g₂, m g (g₂, t) * η g₂ () * star (E.ρ (y₂, s₁) (t, y')) *
          star (E.ρ (z₂, g₁) (s₁, t')) * algCup E.mN E.ηN (y₂, z₂) ()) =
          (∑ g₂, m g (g₂, t) * η g₂ ()) * (star (E.ρ (y₂, s₁) (t, y')) *
            star (E.ρ (z₂, g₁) (s₁, t')) * algCup E.mN E.ηN (y₂, z₂) ()) := fun t => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [this, hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Matrix.conjTranspose_apply]
    simp only [e1]
    rw [← cup_passes_letter_apply E.natMul E.natUnit g y' t' g₁]
  simp only [hJ, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with hg
  · have hL := congrFun (congrFun (cup_leftAction E.lawsN hσ hσh hcomm σMul σUnit) (y, z)) (y₁, z₁)
    rw [← hL, leftAction_apply, hσh]
    simp only [openedMul, Matrix.of_apply, Fintype.sum_prod_type]
    have hc : ∀ a b c d : E.N, star (σ (a, b) (c, d)) = σ (c, d) (a, b) := fun a b c d => by
      have := congrFun (congrFun hσh (c, d)) (a, b)
      rw [Matrix.conjTranspose_apply] at this
      exact this
    simp only [hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · rfl

variable {E} in
/-- **Right multiplication by the cup beside the unit of the reference** is `1 ⊗ mNᴴ mN`. -/
theorem newWire_rightAction (laws : SpecialDaggerFrobeniusMatrix m η 1) (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (hcomm : E.mN * σ = E.mN) (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    frobeniusRightAction (openedMul E.extMul (extLetterPass E.ρ σ)ᴴ E.mN) (unitCup E) =
      Matrix.of fun p q => if p.1.1 = q.1.1 then (E.mNᴴ * E.mN) (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  ext ⟨⟨g, y⟩, z⟩ ⟨⟨g₁, y₁⟩, z₁⟩
  rw [newWire_rightAction_raw, Matrix.of_apply]
  have hI : ∀ s₂ z' y₂, (∑ t, ∑ y', ∑ s₁, ∑ t', ∑ g₂, m g (g₁, t) * star (E.ρ (y₁, s₁) (t, y')) *
      E.mN y (y', s₂) * (star (E.ρ (z₁, g₂) (s₁, t')) * star (σ (t', y₂) (s₂, z'))) * η g₂ ()) =
      if g = g₁ then E.mN y (y₁, s₂) * star (σ (z₁, y₂) (s₂, z')) else 0 := fun s₂ z' y₂ => by
    have h1 : ∀ t y' s₁ t', (∑ g₂, m g (g₁, t) * star (E.ρ (y₁, s₁) (t, y')) *
        E.mN y (y', s₂) * (star (E.ρ (z₁, g₂) (s₁, t')) * star (σ (t', y₂) (s₂, z'))) * η g₂ ()) =
        m g (g₁, t) * star (E.ρ (y₁, s₁) (t, y')) * E.mN y (y', s₂) * star (σ (t', y₂) (s₂, z')) *
          (∑ g₂, E.ρᴴ (s₁, t') (z₁, g₂) * η g₂ ()) := fun t y' s₁ t' => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.conjTranspose_apply]; ring
    simp only [h1, E.transparent_apply E.refUnit, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have h2 : ∀ t y', (∑ s₁, m g (g₁, t) * star (E.ρ (y₁, s₁) (t, y')) * E.mN y (y', s₂) *
        star (σ (z₁, y₂) (s₂, z')) * η s₁ ()) =
        m g (g₁, t) * E.mN y (y', s₂) * star (σ (z₁, y₂) (s₂, z')) *
          (∑ s₁, E.ρᴴ (t, y') (y₁, s₁) * η s₁ ()) := fun t y' => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.conjTranspose_apply]; ring
    simp only [h2, E.transparent_apply E.refUnit, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have h3 := unit_right_apply laws g g₁
    calc ∑ t, m g (g₁, t) * E.mN y (y₁, s₂) * star (σ (z₁, y₂) (s₂, z')) * η t ()
        = (∑ t, m g (g₁, t) * η t ()) * (E.mN y (y₁, s₂) * star (σ (z₁, y₂) (s₂, z'))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h3]; split_ifs <;> simp
  simp only [hI, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with hg
  · have hR := congrFun (congrFun (cup_rightAction E.lawsN hσ hσh hcomm σMul σUnit) (y, z)) (y₁, z₁)
    rw [← hR, rightAction_apply, hσh]
    simp only [openedMul, Matrix.of_apply, Fintype.sum_prod_type]
    have hc : ∀ a b c d : E.N, star (σ (a, b) (c, d)) = σ (c, d) (a, b) := fun a b c d => by
      have := congrFun (congrFun hσh (c, d)) (a, b)
      rw [Matrix.conjTranspose_apply] at this
      exact this
    simp only [hc, Finset.sum_mul]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun ⟨a, b, c, d⟩ => ⟨c, d, a, b⟩
        invFun := fun ⟨c, d, a, b⟩ => ⟨a, b, c, d⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by simp only [Equiv.coe_fn_mk])
  · rfl

end NewWire

section MapLift

variable {X' N : Type} [Fintype X'] [DecidableEq X'] [Fintype N] [DecidableEq N] {m' : Matrix X' (X' × X') ℂ}
  {μ : Matrix N (N × N) ℂ} {ρ : Matrix (N × X) (X × N) ℂ} {ρ' : Matrix (N × X') (X' × N) ℂ}

/-- **A multiplicative map passed like the reference extends multiplicatively**: if `φ m = m' (φ ⊗ φ)` and the
algebra passes `φ(x)` as it passes `x` (`ρ' (φ ⊗ 1) = (1 ⊗ φ) ρ`), then `φ ⊗ 1` is multiplicative between the
extensions. -/
theorem ext_map_mul (φ : Matrix X' X ℂ) (hφ : φ * m = m' * (φ ⊗ₖ φ)) (hpc : MatrixPassNatural ρ ρ' φ)
    (hρ : ρ * ρᴴ = 1) (hρ' : ρ'ᴴ * ρ' = 1) :
    (φ ⊗ₖ (1 : Matrix N N ℂ)) * openedMul m ρᴴ μ =
      openedMul m' ρ'ᴴ μ * ((φ ⊗ₖ (1 : Matrix N N ℂ)) ⊗ₖ (φ ⊗ₖ (1 : Matrix N N ℂ))) := by
  have hpc' : ρ'ᴴ * ((1 : Matrix N N ℂ) ⊗ₖ φ) = (φ ⊗ₖ (1 : Matrix N N ℂ)) * ρᴴ := by
    unfold MatrixPassNatural at hpc
    calc ρ'ᴴ * ((1 : Matrix N N ℂ) ⊗ₖ φ) = ρ'ᴴ * ((1 : Matrix N N ℂ) ⊗ₖ φ) * (ρ * ρᴴ) := by
          rw [hρ, Matrix.mul_one]
      _ = ρ'ᴴ * (((1 : Matrix N N ℂ) ⊗ₖ φ) * ρ) * ρᴴ := by simp only [Matrix.mul_assoc]
      _ = ρ'ᴴ * (ρ' * (φ ⊗ₖ (1 : Matrix N N ℂ))) * ρᴴ := by rw [hpc]
      _ = _ := by rw [← Matrix.mul_assoc, hρ', Matrix.one_mul]
  have e1 : ∀ s y' y₁ g₂, ∑ g₂', ρ'ᴴ (s, y') (y₁, g₂') * φ g₂' g₂ = ∑ x, φ s x * ρᴴ (x, y') (y₁, g₂) :=
    fun s y' y₁ g₂ => by
      have := congrFun (congrFun hpc' (s, y')) (y₁, g₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at this
      rw [Fintype.sum_eq_single y₁ fun a ha => Finset.sum_eq_zero fun _ _ => if_neg ha] at this
      simpa using this
  have e2 : ∀ x' g₁ s, ∑ g₁', ∑ s', m' x' (g₁', s') * (φ g₁' g₁ * φ s' s) = ∑ x, φ x' x * m x (g₁, s) :=
    fun x' g₁ s => by
      have := congrFun (congrFun hφ x') (g₁, s)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at this
      exact this.symm
  ext ⟨x', y⟩ ⟨⟨g₁, y₁⟩, ⟨g₂, y₂⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, openedMul, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hr : ∀ x : X', (∑ x₁ : N, ∑ x₂ : X', if x₁ = y₁ then
      (∑ x₃, ∑ x₄, m' x' (x, x₃) * ρ'ᴴ (x₃, x₄) (x₁, x₂) * μ y (x₄, y₂)) * (φ x g₁ * φ x₂ g₂) else 0) =
      ∑ x₂ : X', (∑ x₃, ∑ x₄, m' x' (x, x₃) * ρ'ᴴ (x₃, x₄) (y₁, x₂) * μ y (x₄, y₂)) * (φ x g₁ * φ x₂ g₂) :=
    fun x => by
      rw [Fintype.sum_eq_single y₁ fun a ha => Finset.sum_eq_zero fun _ _ => if_neg ha]
      simp
  simp only [hr]
  symm
  calc ∑ x : X', ∑ x₂ : X', (∑ x₃, ∑ x₄, m' x' (x, x₃) * ρ'ᴴ (x₃, x₄) (y₁, x₂) * μ y (x₄, y₂)) *
        (φ x g₁ * φ x₂ g₂)
      = ∑ x₃, ∑ x₄, ∑ x : X', m' x' (x, x₃) * φ x g₁ * μ y (x₄, y₂) *
          ∑ x₂ : X', ρ'ᴴ (x₃, x₄) (y₁, x₂) * φ x₂ g₂ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x, x₂, x₃, x₄⟩ => ⟨x₃, x₄, x, x₂⟩
            invFun := fun ⟨x₃, x₄, x, x₂⟩ => ⟨x, x₂, x₃, x₄⟩
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ x₃, ∑ x₄, ∑ x : X', m' x' (x, x₃) * φ x g₁ * μ y (x₄, y₂) *
          ∑ z, φ x₃ z * ρᴴ (z, x₄) (y₁, g₂) := by simp only [e1]
    _ = ∑ x₄, ∑ z, (∑ x : X', ∑ x₃, m' x' (x, x₃) * (φ x g₁ * φ x₃ z)) * ρᴴ (z, x₄) (y₁, g₂) *
          μ y (x₄, y₂) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x₃, x₄, x, z⟩ => ⟨x₄, z, x, x₃⟩
            invFun := fun ⟨x₄, z, x, x₃⟩ => ⟨x₃, x₄, x, z⟩
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [e2, Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x₄, z, x⟩ => ⟨x, z, x₄⟩
            invFun := fun ⟨x, z, x₄⟩ => ⟨x₄, z, x⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)

end MapLift

theorem sum_ite_eq_outer {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (u : α) (f : α → β → ℂ) :
    ∑ a, ∑ b, (if a = u then f a b else 0) = ∑ b, f u b := by
  rw [Fintype.sum_eq_single u fun a ha => Finset.sum_eq_zero fun _ _ => if_neg ha]
  simp

section Positional

variable {N : Type} [Fintype N] [DecidableEq N]

/-- **A positional map of the algebra into a reference**: a multiplicative unital map `γ : N → X` that the
algebra passes as it passes itself (`ρ (γ ⊗ 1) = (1 ⊗ γ) σ`) and that commutes with the reference up to the
passage, `m (γ ⊗ 1) = m (1 ⊗ γ) ρᴴ`: the copy of the algebra at one position of a stage. -/
structure PosMap (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) (mN : Matrix N (N × N) ℂ)
    (ηN : Matrix N Unit ℂ) (ρ : Matrix (N × X) (X × N) ℂ) (σ : Matrix (N × N) (N × N) ℂ) where
  γ : Matrix X N ℂ
  mul : γ * mN = m * (γ ⊗ₖ γ)
  unit : γ * ηN = η
  pass : MatrixPassNatural σ ρ γ
  braid : m * (γ ⊗ₖ (1 : Matrix X X ℂ)) = m * ((1 : Matrix X X ℂ) ⊗ₖ γ) * ρᴴ

/-- The cup at a position and the free leg, `(γ ⊗ 1) mNᴴ ηN`. -/
def posWire (γ : Matrix X N ℂ) (mN : Matrix N (N × N) ℂ) (ηN : Matrix N Unit ℂ) : Matrix (X × N) Unit ℂ :=
  (γ ⊗ₖ (1 : Matrix N N ℂ)) * algCup mN ηN

namespace PassedAlgebra

variable (E : PassedAlgebra m η) {σ : Matrix (E.N × E.N) (E.N × E.N) ℂ}

/-- **The wire at a position commutes with the reference**: `w (x ⊗ ηN) = (x ⊗ ηN) w`, because the reference
passes the cup along both legs and the position commutes with the reference up to the passage. -/
theorem posWire_apply (γ : Matrix X E.N ℂ) (a : X) (b : E.N) :
    posWire γ E.mN E.ηN (a, b) () = ∑ k, γ a k * algCup E.mN E.ηN (k, b) () := by
  rw [posWire, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single b fun c hc => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg (Ne.symm hc), mul_zero, zero_mul]]
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, if_pos rfl, mul_one]

theorem extK_apply (x : Matrix X Unit ℂ) (a : X) (b : E.N) : (E.extK * x) (a, b) () = x a () * E.ηN b () := by
  rw [extK_mul_col, columnTensor_apply]

/-- **The wire at a position commutes with the reference**: `w (x ⊗ ηN) = (x ⊗ ηN) w`, because the reference
passes the cup along both legs and the position commutes with the reference up to the passage. -/
theorem posWire_comm_extK (P : PosMap m η E.mN E.ηN E.ρ σ) (x : Matrix X Unit ℂ) :
    frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) * (E.extK * x) =
      frobeniusLeftAction E.extMul (E.extK * x) * posWire P.γ E.mN E.ηN := by
  have hu := unit_right_apply E.lawsN
  have hbc : ∀ g k s, ∑ g₁, m g (g₁, s) * P.γ g₁ k =
      ∑ a, ∑ b, (∑ c, m g (a, c) * P.γ c b) * E.ρᴴ (a, b) (k, s) := fun g k s => by
    have := congrFun (congrFun P.braid g) (k, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at this
    rw [this]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sum_ite_eq_outer]
  have hJ := cup_passes_letter_apply (mN := E.mN) (ηN := E.ηN) E.natMul E.natUnit
  rw [E.ext_leftAction_extK]
  ext ⟨g, y⟩ u
  obtain rfl : u = () := rfl
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [leftAction_apply, extK_apply, posWire_apply, extMul, openedMul, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  calc _ = ∑ g₂, ∑ g₁, ∑ y₁, ∑ s, ∑ k, ∑ y', (m g (g₁, s) * E.ρᴴ (s, y') (y₁, g₂) * P.γ g₁ k * algCup E.mN E.ηN (k, y₁) () *
        x g₂ ()) * (∑ y₂, E.mN y (y', y₂) * E.ηN y₂ ()) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨g₂, y₂, g₁, y₁, k, s, y'⟩ => ⟨g₂, g₁, y₁, s, k, y', y₂⟩
            invFun := fun ⟨g₂, g₁, y₁, s, k, y', y₂⟩ => ⟨g₂, y₂, g₁, y₁, k, s, y'⟩
            left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ s, ∑ k, ∑ y₁, ∑ g₂, (∑ g₁, m g (g₁, s) * P.γ g₁ k) * (E.ρᴴ (s, y) (y₁, g₂) * algCup E.mN E.ηN (k, y₁) () *
        x g₂ ()) := by
        simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨g₂, g₁, y₁, s, k⟩ => ⟨s, k, y₁, g₂, g₁⟩
            invFun := fun ⟨s, k, y₁, g₂, g₁⟩ => ⟨g₂, g₁, y₁, s, k⟩
            left_inv := fun ⟨_, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ a, ∑ b, ∑ c, ∑ g₂, (m g (a, c) * P.γ c b * x g₂ ()) *
        (∑ k, ∑ y₁, ∑ t, E.ρᴴ (a, b) (k, t) * E.ρᴴ (t, y) (y₁, g₂) * algCup E.mN E.ηN (k, y₁) ()) := by
        simp only [hbc, Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨s, k, y₁, g₂, a, b, c⟩ => ⟨a, b, c, g₂, k, y₁, s⟩
            invFun := fun ⟨a, b, c, g₂, k, y₁, s⟩ => ⟨s, k, y₁, g₂, a, b, c⟩
            left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [hJ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp only [mul_one, Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨a, b, c⟩ => ⟨c, b, a⟩
            invFun := fun ⟨c, b, a⟩ => ⟨a, b, c⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)

end PassedAlgebra

section Columns

variable {G H' : Type} [Fintype G] [DecidableEq G] [Fintype H'] [DecidableEq H']

theorem insertLeftUnit_mul_col (a b : Matrix G Unit ℂ) : insertLeftUnit a * b = columnTensor a b := by
  ext ⟨i, j⟩ u
  rw [Matrix.mul_apply, Fintype.sum_eq_single j fun k hk => by
    simp [insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hk]]
  simp [insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem insertRightUnit_mul_col (a b : Matrix G Unit ℂ) : insertRightUnit a * b = columnTensor b a := by
  ext ⟨i, j⟩ u
  rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => by
    simp [insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hk]]
  simp [insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

theorem rightAction_mul_eq (M : Matrix G (G × G) ℂ) (a b : Matrix G Unit ℂ) :
    frobeniusRightAction M a * b = frobeniusLeftAction M b * a := by
  rw [frobeniusRightAction, frobeniusLeftAction, Matrix.mul_assoc, Matrix.mul_assoc, insertRightUnit_mul_col,
    insertLeftUnit_mul_col]

end Columns

section CentralIdem

variable {G : Type} [Fintype G] [DecidableEq G] {M : Matrix G (G × G) ℂ} {u : Matrix G Unit ℂ}

/-- A normal idempotent matrix is self-adjoint. -/
theorem normal_idem_herm {P : Matrix G G ℂ} (hi : P * P = P) (hn : P * Pᴴ = Pᴴ * P) : Pᴴ = P := by
  have hpp : Pᴴ * Pᴴ = Pᴴ := by rw [← Matrix.conjTranspose_mul, hi]
  have hQ : (P - Pᴴ * P)ᴴ * (P - Pᴴ * P) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have e1 : Pᴴ * P * (Pᴴ * P) = Pᴴ * P := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hn, Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hpp]
    simp only [Matrix.sub_mul, Matrix.mul_sub, e1]
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hpp]
    abel
  have h0 := Matrix.conjTranspose_mul_self_eq_zero.mp hQ
  have hP : P = Pᴴ * P := sub_eq_zero.mp h0
  calc Pᴴ = (Pᴴ * P)ᴴ := by rw [← hP]
    _ = Pᴴ * P := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = P := hP.symm

/-- **The left multiplication by a central idempotent element is a projection.** -/
theorem central_idem_proj (laws : SpecialDaggerFrobeniusMatrix M u 1) {e : Matrix G Unit ℂ}
    (hc : frobeniusLeftAction M e = frobeniusRightAction M e) (hi : frobeniusLeftAction M e * e = e) :
    (frobeniusLeftAction M e)ᴴ = frobeniusLeftAction M e ∧
      frobeniusLeftAction M e * frobeniusLeftAction M e = frobeniusLeftAction M e := by
  have hii : frobeniusLeftAction M e * frobeniusLeftAction M e = frobeniusLeftAction M e := by
    rw [← leftAction_leftAction laws, hi]
  refine ⟨normal_idem_herm hii ?_, hii⟩
  have hadj := frobeniusLeftAction_adjoint_point e laws Matrix.conjTranspose_one (Matrix.one_mul M)
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
  rw [← hadj, ← leftAction_leftAction laws, ← leftAction_leftAction laws]
  congr 1
  rw [hc, rightAction_mul_eq]

end CentralIdem

section MapElem

variable {X' N : Type} [Fintype X'] [DecidableEq X'] [Fintype N] [DecidableEq N] {m' : Matrix X' (X' × X') ℂ}
  {μ : Matrix N (N × N) ℂ} {ρ : Matrix (N × X) (X × N) ℂ} {ρ' : Matrix (N × X') (X' × N) ℂ}

/-- The extended map is multiplicative on elements. -/
theorem ext_map_elem (φ : Matrix X' X ℂ) (hφ : φ * m = m' * (φ ⊗ₖ φ)) (hpc : MatrixPassNatural ρ ρ' φ)
    (hρ : ρ * ρᴴ = 1) (hρ' : ρ'ᴴ * ρ' = 1) (u v : Matrix (X × N) Unit ℂ) :
    frobeniusLeftAction (openedMul m' ρ'ᴴ μ) ((φ ⊗ₖ (1 : Matrix N N ℂ)) * u) * ((φ ⊗ₖ (1 : Matrix N N ℂ)) * v) =
      (φ ⊗ₖ (1 : Matrix N N ℂ)) * (frobeniusLeftAction (openedMul m ρᴴ μ) u * v) := by
  unfold frobeniusLeftAction
  rw [Matrix.mul_assoc, insertLeftUnit_mul_col, Matrix.mul_assoc, insertLeftUnit_mul_col,
    ← kronecker_mul_columnTensor, ← Matrix.mul_assoc, ← ext_map_mul φ hφ hpc hρ hρ', Matrix.mul_assoc]

end MapElem

namespace PassedAlgebra

variable (E : PassedAlgebra m η) {σ : Matrix (E.N × E.N) (E.N × E.N) ℂ}

theorem extK_mul_unitCol (laws : SpecialDaggerFrobeniusMatrix m η 1) (x : Matrix X Unit ℂ) (y : Matrix E.N Unit ℂ) :
    frobeniusLeftAction E.extMul (E.extK * x) * columnTensor η y = columnTensor x y := by
  rw [E.ext_leftAction_extK, kronecker_mul_columnTensor, Matrix.one_mul,
    frobeniusLeftAction_at_unit m x η 1 laws.rightUnit, Matrix.one_mul]

/-- **The wire at a position is central** in the extension. -/
theorem posWire_central (laws : SpecialDaggerFrobeniusMatrix m η 1) (P : PosMap m η E.mN E.ηN E.ρ σ)
    (hσ : σ * σ = 1) (hσh : σᴴ = σ) (hcomm : E.mN * σ = E.mN)
    (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) =
      frobeniusRightAction E.extMul (posWire P.γ E.mN E.ηN) := by
  set w := posWire P.γ E.mN E.ηN with hw
  have lawsB := E.ext_laws laws
  have hσu : σ * σᴴ = 1 := by rw [hσh]; exact hσ
  have hρu : E.ρᴴ * E.ρ = 1 := E.ρu
  -- the cup is central in `N ⋈ N`
  have hK : ∀ v, frobeniusLeftAction (openedMul E.mN σᴴ E.mN) (algCup E.mN E.ηN) * v =
      frobeniusLeftAction (openedMul E.mN σᴴ E.mN) v * algCup E.mN E.ηN := fun v => by
    rw [cup_leftAction E.lawsN hσ hσh hcomm σMul σUnit, ← cup_rightAction E.lawsN hσ hσh hcomm σMul σUnit,
      rightAction_mul_eq]
  have hw2 : ∀ y, frobeniusLeftAction E.extMul w * columnTensor η y =
      frobeniusLeftAction E.extMul (columnTensor η y) * w := fun y => by
    have hy : columnTensor η y = (P.γ ⊗ₖ (1 : Matrix E.N E.N ℂ)) * columnTensor E.ηN y := by
      rw [kronecker_mul_columnTensor, P.unit, Matrix.one_mul]
    rw [hy, hw, posWire, show E.extMul = openedMul m E.ρᴴ E.mN from rfl]
    rw [ext_map_elem P.γ P.mul P.pass hσu hρu, ext_map_elem P.γ P.mul P.pass hσu hρu, hK]
  have hw1 : ∀ x : Matrix X Unit ℂ, frobeniusLeftAction E.extMul w * (E.extK * x) =
      frobeniusLeftAction E.extMul (E.extK * x) * w := fun x => E.posWire_comm_extK P x
  have hcol : ∀ (x : Matrix X Unit ℂ) (y : Matrix E.N Unit ℂ), frobeniusLeftAction E.extMul w * columnTensor x y =
      frobeniusLeftAction E.extMul (columnTensor x y) * w := fun x y => by
    rw [← E.extK_mul_unitCol laws x y]
    calc frobeniusLeftAction E.extMul w * (frobeniusLeftAction E.extMul (E.extK * x) * columnTensor η y)
        = frobeniusLeftAction E.extMul (frobeniusLeftAction E.extMul w * (E.extK * x)) * columnTensor η y := by
          rw [leftAction_leftAction lawsB, Matrix.mul_assoc]
      _ = frobeniusLeftAction E.extMul (E.extK * x) * (frobeniusLeftAction E.extMul w * columnTensor η y) := by
          rw [hw1, leftAction_leftAction lawsB, Matrix.mul_assoc]
      _ = _ := by
          rw [hw2, ← Matrix.mul_assoc, ← leftAction_leftAction lawsB]
  ext p ⟨a, b⟩
  have h0 := (hcol (Matrix.of fun r _ => if r = a then 1 else 0)
    (Matrix.of fun r _ => if r = b then 1 else 0)).trans (rightAction_mul_eq _ w _).symm
  have h := congrFun (congrFun h0 p) ()
  simp only [Matrix.mul_apply, columnTensor_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- The wire at a position is an idempotent element. -/
theorem posWire_idem (P : PosMap m η E.mN E.ηN E.ρ σ)
    (hσ : σ * σ = 1) (hσh : σᴴ = σ) (hcomm : E.mN * σ = E.mN)
    (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) * posWire P.γ E.mN E.ηN = posWire P.γ E.mN E.ηN := by
  have hσu : σ * σᴴ = 1 := by rw [hσh]; exact hσ
  rw [posWire, show E.extMul = openedMul m E.ρᴴ E.mN from rfl, ext_map_elem P.γ P.mul P.pass hσu E.ρu,
    cup_leftAction E.lawsN hσ hσh hcomm σMul σUnit, algCup, Matrix.mul_assoc, ← Matrix.mul_assoc E.mN,
    E.lawsN.special, Matrix.one_mul]

/-- **Left multiplication by the wire at a position is a projection, central in the extension.** -/
theorem posWire_proj (laws : SpecialDaggerFrobeniusMatrix m η 1) (P : PosMap m η E.mN E.ηN E.ρ σ)
    (hσ : σ * σ = 1) (hσh : σᴴ = σ) (hcomm : E.mN * σ = E.mN)
    (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    (frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN))ᴴ = frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) ∧
      frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) * frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) =
        frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) :=
  central_idem_proj (E.ext_laws laws) (E.posWire_central laws P hσ hσh hcomm σMul σUnit)
    (E.posWire_idem P hσ hσh hcomm σMul σUnit)

/-- **The wire at a position is passed unchanged by the next copy of the algebra**, which passes the cup along both
legs and the position as it passes itself. -/
theorem posWire_transparent (P : PosMap m η E.mN E.ηN E.ρ σ)
    (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    MatrixPassNatural unitCarrierPassage (extLetterPass E.ρ σ) (posWire P.γ E.mN E.ηN) :=
  (P.pass.kronecker (MatrixPassNatural.one σ)).mul (σMul.mul σUnit)

/-- **The wire at a position is passed unchanged by a letter** that passes the cup along both legs and passes the
position as it passes the algebra. -/
theorem posWire_transparent_letter {Y : Type} [Fintype Y] [DecidableEq Y] (γ : Matrix X E.N ℂ)
    {c : Matrix (Y × X) (X × Y) ℂ} {cN : Matrix (Y × E.N) (E.N × Y) ℂ} (hγ : MatrixPassNatural cN c γ)
    (cNMul : MatrixPassNatural cN (successiveCablePassage cN cN) E.mNᴴ)
    (cNUnit : MatrixPassNatural unitCarrierPassage cN E.ηN) :
    MatrixPassNatural unitCarrierPassage (extLetterPass c cN) (posWire γ E.mN E.ηN) :=
  (hγ.kronecker (MatrixPassNatural.one cN)).mul (cNMul.mul cNUnit)

/-- **The column map of the extension is passed like the reference** by a letter whose passage through the
algebra fixes its unit. -/
theorem extK_pass {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
    {cN : Matrix (Y × E.N) (E.N × Y) ℂ} (cNUnit : MatrixPassNatural unitCarrierPassage cN E.ηN) :
    MatrixPassNatural c (extLetterPass c cN) E.extK := by
  have hu : ∀ t a y', ∑ b, cN (t, a) (b, y') * E.ηN b () = if t = y' then E.ηN a () else 0 := fun t a y' => by
    have := congrFun (congrFun cNUnit (t, a)) ((), y')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      unitCarrierPassage, Matrix.submatrix_apply, Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at this
    rw [← this]
  unfold MatrixPassNatural
  ext ⟨y, ⟨x, a⟩⟩ ⟨x', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, extK,
    Matrix.of_apply, extLetterPass, successiveCablePassage, passageBlock, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_ite_eq_outer]
  have e : ∀ x₂, (∑ x₃, c (y, x) (x', x₃) * cN (x₃, a) (x₂, y')) * E.ηN x₂ () =
      ∑ x₃, c (y, x) (x', x₃) * (cN (x₃, a) (x₂, y') * E.ηN x₂ ()) := fun x₂ => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hu, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem extK_γ_apply (γ : Matrix X E.N ℂ) (g : X) (y a : E.N) : (E.extK * γ) (g, y) a = E.ηN y () * γ g a := by
  simp only [Matrix.mul_apply, extK, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem natUnit_apply (s : X) (y' y₁ : E.N) (x : X) :
    ∑ n, E.ρᴴ (s, y') (n, x) * E.ηN n () = if s = x then E.ηN y' () else 0 := by
  have := congrFun (congrFun E.natUnit (s, y')) ((), x)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitCarrierPassage, Matrix.submatrix_apply, Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  rw [← this]

/-- **The braided commutation of a position lifts along the extension.** -/
theorem posMap_braid_lift (P : PosMap m η E.mN E.ηN E.ρ σ) (hσ : σ * σ = 1) (hσh : σᴴ = σ) :
    E.extMul * ((E.extK * P.γ) ⊗ₖ (1 : Matrix (X × E.N) (X × E.N) ℂ)) =
      E.extMul * ((1 : Matrix (X × E.N) (X × E.N) ℂ) ⊗ₖ (E.extK * P.γ)) * (extLetterPass E.ρ σ)ᴴ := by
  have hu := unit_right_apply E.lawsN
  ext ⟨g, y⟩ ⟨a, ⟨x, b⟩⟩
  -- the left side
  have hL : (E.extMul * ((E.extK * P.γ) ⊗ₖ (1 : Matrix (X × E.N) (X × E.N) ℂ))) (g, y) (a, (x, b)) =
      if y = b then ∑ g₁, m g (g₁, x) * P.γ g₁ a else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Fintype.sum_prod_type, extK_γ_apply, extMul, openedMul, Matrix.of_apply]
    calc ∑ g₁, ∑ y₁, (∑ s, ∑ y', m g (g₁, s) * E.ρᴴ (s, y') (y₁, x) * E.mN y (y', b)) *
          (E.ηN y₁ () * P.γ g₁ a)
        = ∑ g₁, ∑ s, ∑ y', m g (g₁, s) * P.γ g₁ a * E.mN y (y', b) *
            (∑ y₁, E.ρᴴ (s, y') (y₁, x) * E.ηN y₁ ()) := by
          refine Finset.sum_congr rfl fun g₁ _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          simp only [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            { toFun := fun ⟨y₁, s, y'⟩ => ⟨s, y', y₁⟩
              invFun := fun ⟨s, y', y₁⟩ => ⟨y₁, s, y'⟩
              left_inv := fun ⟨_, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
                simp only [Equiv.coe_fn_mk]; ring)
      _ = _ := by
          simp only [E.natUnit_apply _ _ y, mul_ite, mul_zero]
          have hl := unit_left_apply E.lawsN y b
          calc _ = ∑ g₁, m g (g₁, x) * P.γ g₁ a * ∑ y', E.mN y (y', b) * E.ηN y' () := by
                refine Finset.sum_congr rfl fun g₁ _ => ?_
                rw [Fintype.sum_eq_single x fun s hs => Finset.sum_eq_zero fun _ _ => if_neg hs]
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by rw [if_pos rfl]; ring
            _ = _ := by
                rw [hl]; split_ifs <;> simp
  have hpc' : E.ρᴴ * ((1 : Matrix E.N E.N ℂ) ⊗ₖ P.γ) = (P.γ ⊗ₖ (1 : Matrix E.N E.N ℂ)) * σᴴ := by
    have hpc := P.pass
    unfold MatrixPassNatural at hpc
    have hσu : σ * σᴴ = 1 := by rw [hσh]; exact hσ
    calc E.ρᴴ * ((1 : Matrix E.N E.N ℂ) ⊗ₖ P.γ) = E.ρᴴ * ((1 : Matrix E.N E.N ℂ) ⊗ₖ P.γ) * (σ * σᴴ) := by
          rw [hσu, Matrix.mul_one]
      _ = E.ρᴴ * (((1 : Matrix E.N E.N ℂ) ⊗ₖ P.γ) * σ) * σᴴ := by simp only [Matrix.mul_assoc]
      _ = E.ρᴴ * (E.ρ * (P.γ ⊗ₖ (1 : Matrix E.N E.N ℂ))) * σᴴ := by rw [hpc]
      _ = _ := by rw [← Matrix.mul_assoc, E.ρu, Matrix.one_mul]
  have h2 : ∀ s y b₂ a', ∑ g₃, E.ρᴴ (s, y) (b₂, g₃) * P.γ g₃ a' = ∑ c, P.γ s c * σᴴ (c, y) (b₂, a') :=
    fun s y b₂ a' => by
      have := congrFun (congrFun hpc' (s, y)) (b₂, a')
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at this
      rw [Fintype.sum_eq_single b₂ fun z hz => Finset.sum_eq_zero fun _ _ => if_neg hz] at this
      simpa using this
  have hσσ : ∀ c y t b, ∑ b₂, ∑ a', σᴴ (c, y) (b₂, a') * star (σ (t, b) (b₂, a')) =
      if c = t ∧ y = b then 1 else 0 := fun c y t b => by
    have hh : σᴴ * σᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hσ, Matrix.conjTranspose_one]
    have := congrFun (congrFun hh (c, y)) (t, b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq,
      Matrix.conjTranspose_apply] at this
    simp only [Matrix.conjTranspose_apply]
    rw [← this]
  have h1 : ∀ x₂ b₂ a', (E.extMul * ((1 : Matrix (X × E.N) (X × E.N) ℂ) ⊗ₖ (E.extK * P.γ))) (g, y) ((x₂, b₂), a') =
      ∑ s, m g (x₂, s) * ∑ g₃, E.ρᴴ (s, y) (b₂, g₃) * P.γ g₃ a' := fun x₂ b₂ a' => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Prod.mk.injEq]
    simp only [mul_ite, mul_zero]
    rw [Fintype.sum_eq_single (x₂, b₂) fun q hq => Finset.sum_eq_zero fun _ _ => if_neg hq]
    simp only [ite_true, Fintype.sum_prod_type, extK_γ_apply, extMul, openedMul, Matrix.of_apply]
    have hl := unit_right_apply E.lawsN
    calc ∑ g₃, ∑ y₃, (∑ s, ∑ y', m g (x₂, s) * E.ρᴴ (s, y') (b₂, g₃) * E.mN y (y', y₃)) *
          (E.ηN y₃ () * P.γ g₃ a')
        = ∑ s, ∑ g₃, ∑ y', m g (x₂, s) * E.ρᴴ (s, y') (b₂, g₃) * P.γ g₃ a' *
            (∑ y₃, E.mN y (y', y₃) * E.ηN y₃ ()) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          simp only [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            { toFun := fun ⟨g₃, y₃, s, y'⟩ => ⟨s, g₃, y', y₃⟩
              invFun := fun ⟨s, g₃, y', y₃⟩ => ⟨g₃, y₃, s, y'⟩
              left_inv := fun ⟨_, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by
                simp only [Equiv.coe_fn_mk]; ring)
      _ = _ := by
          simp only [hl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [h1, h2]
  simp only [Matrix.conjTranspose_apply, extLetterPass, successiveCablePassage, passageBlock, Matrix.mul_apply,
    star_sum, star_mul']
  simp only [Matrix.conjTranspose_apply] at hσσ
  have hb := congrFun (congrFun P.braid g) (a, x)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hb
  simp only [sum_ite_eq_outer] at hb
  have hR : ∑ x₂, ∑ b₂, ∑ a', (∑ s, m g (x₂, s) * ∑ c, P.γ s c * star (σ (b₂, a') (c, y))) *
        ∑ t, star (E.ρ (a, x) (x₂, t)) * star (σ (t, b) (b₂, a')) =
      ∑ x₂, ∑ s, ∑ c, ∑ t, (m g (x₂, s) * P.γ s c * star (E.ρ (a, x) (x₂, t))) *
        (∑ b₂, ∑ a', star (σ (b₂, a') (c, y)) * star (σ (t, b) (b₂, a'))) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun ⟨x₂, b₂, a', t, s, c⟩ => ⟨x₂, s, c, t, b₂, a'⟩
        invFun := fun ⟨x₂, s, c, t, b₂, a'⟩ => ⟨x₂, b₂, a', t, s, c⟩
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _⟩ => by
          simp only [Equiv.coe_fn_mk]; ring)
  rw [hR]
  simp only [hσσ]
  by_cases hyb : y = b
  · simp only [hyb, and_true, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [hb]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
  · simp [hyb]

/-- Two matrices on a tensor square agree when they agree on the tensors of two columns. -/
theorem mat_ext_columnTensor {Z G H' : Type} [Fintype G] [DecidableEq G] [Fintype H'] [DecidableEq H']
    {A B : Matrix Z (G × H') ℂ}
    (h : ∀ (a : Matrix G Unit ℂ) (b : Matrix H' Unit ℂ),
      (A * columnTensor a b : Matrix Z Unit ℂ) = B * columnTensor a b) : A = B := by
  ext z ⟨g, k⟩
  have := congrFun (congrFun (h (Matrix.of fun r _ => if r = g then 1 else 0)
    (Matrix.of fun r _ => if r = k then 1 else 0)) z) ()
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  exact this

/-- **The column map of the extension is multiplicative**, as matrices: `K m = m' (K ⊗ K)`. -/
theorem extK_mul_mat (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    E.extK * m = E.extMul * (E.extK ⊗ₖ E.extK) := by
  refine mat_ext_columnTensor fun a b => ?_
  have h := E.extK_mul a b
  unfold frobeniusLeftAction at h
  rw [Matrix.mul_assoc, insertLeftUnit_mul_col, Matrix.mul_assoc, insertLeftUnit_mul_col] at h
  rw [Matrix.mul_assoc E.extK m (columnTensor a b), h, Matrix.mul_assoc E.extMul (E.extK ⊗ₖ E.extK),
    kronecker_mul_columnTensor]

/-- **A position lifts along the extension**: `x ↦ γ(x) ⊗ ηN` is a position of the next stage. -/
def liftPos (laws : SpecialDaggerFrobeniusMatrix m η 1) (P : PosMap m η E.mN E.ηN E.ρ σ) (hσ : σ * σ = 1)
    (hσh : σᴴ = σ) (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    PosMap E.extMul E.extUnit E.mN E.ηN (extLetterPass E.ρ σ) σ where
  γ := E.extK * P.γ
  mul := by
    rw [Matrix.mul_assoc, P.mul, ← Matrix.mul_assoc, E.extK_mul_mat laws, Matrix.mul_assoc,
      Matrix.mul_kronecker_mul]
  unit := by rw [Matrix.mul_assoc, P.unit, E.extK_unit]
  pass := (E.extK_pass σUnit).mul P.pass
  braid := E.posMap_braid_lift P hσ hσh

theorem liftPos_γ (laws : SpecialDaggerFrobeniusMatrix m η 1) (P : PosMap m η E.mN E.ηN E.ρ σ)
    (hσ : σ * σ = 1) (hσh : σᴴ = σ) (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    (E.liftPos laws P hσ hσh σUnit).γ = E.extK * P.γ := rfl

/-- The wire of a lifted position is the lift of the wire, `(K ⊗ 1) w`. -/
theorem posWire_lift (γ : Matrix X E.N ℂ) :
    posWire (E.extK * γ) E.mN E.ηN = (E.extK ⊗ₖ (1 : Matrix E.N E.N ℂ)) * posWire γ E.mN E.ηN := by
  rw [posWire, posWire, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end PassedAlgebra

end Positional

end SymPlGH.Paper.Section15
