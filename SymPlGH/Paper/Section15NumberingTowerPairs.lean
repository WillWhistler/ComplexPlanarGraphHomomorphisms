module

public import SymPlGH.Paper.Section15NumberingTower

/-!
# The position of the new copy and the triangle of two positions, along an extension of a reference

Let `E` be a passed algebra of a reference `(X, m, η)` with passage `ρ` through it, and `σ` a self-passage of
the algebra. In the extension `X ⋈ N`:

* `newPos`: **the new copy of the algebra**, `b ↦ η ⊗ e_b`. It is multiplicative and unital (`newPos_mul`,
  `newPos_unit`), passed by every letter whose passage fixes the unit of the reference (`newPos_letter`), in
  particular by the algebra itself (`newPos_pass`), and it commutes with the extension up to the passage
  (`newPos_braid`): so it is a positional map `newPosMap`, whose wire is the cup beside the unit of the reference
  (`posWire_newPos`).
* For two positional maps `P`, `Q` into the reference that commute up to `σ`, the element
  `pairElt P Q = m (γ_P ⊗ γ_Q) mNᴴ ηN` of the reference (the cup at the two positions) satisfies the triangle
  relations with the wires at the two positions (`posWire_mul_posWire`, `pair_mul_posWire`).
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

variable (E : PassedAlgebra m η) {σ : Matrix (E.N × E.N) (E.N × E.N) ℂ}

/-! ### The position of the new copy -/

/-- **The position of the new copy of the algebra** in the extension: `b ↦ η ⊗ e_b`. -/
def newPos : Matrix (X × E.N) E.N ℂ := Matrix.of fun p b => η p.1 () * (if p.2 = b then 1 else 0)

theorem newPos_apply (x : X) (y b : E.N) : E.newPos (x, y) b = η x () * (if y = b then 1 else 0) := rfl

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)

include laws in
/-- **The new copy is multiplicative.** -/
theorem newPos_mul : E.newPos * E.mN = E.extMul * (E.newPos ⊗ₖ E.newPos) := by
  ext ⟨x, y⟩ ⟨a, b⟩
  have hu := unit_left_apply laws
  have ht := E.transparent_apply E.refUnit
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, newPos_apply, extMul,
    openedMul, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [sum_ite_eq_outer]
  symm
  calc ∑ x₁, ∑ x₃, (∑ x₄, ∑ x₅, m x (x₁, x₄) * E.ρᴴ (x₄, x₅) (a, x₃) * E.mN y (x₅, b)) * (η x₁ () * η x₃ ())
      = ∑ x₄, ∑ x₅, (∑ x₁, m x (x₁, x₄) * η x₁ ()) * (∑ x₃, E.ρᴴ (x₄, x₅) (a, x₃) * η x₃ ()) *
          E.mN y (x₅, b) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x₁, x₃, x₄, x₅⟩ => ⟨x₄, x₅, x₃, x₁⟩
            invFun := fun ⟨x₄, x₅, x₃, x₁⟩ => ⟨x₁, x₃, x₄, x₅⟩
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [hu, ht, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

/-- **The new copy is unital.** -/
theorem newPos_unit : E.newPos * E.ηN = E.extUnit := by
  ext ⟨x, y⟩ u
  simp only [Matrix.mul_apply, newPos_apply, extUnit, columnTensor_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **A letter whose passage fixes the unit of the reference passes the new copy as it passes the algebra.** -/
theorem newPos_letter {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
    {cN : Matrix (Y × E.N) (E.N × Y) ℂ} (hc : MatrixPassNatural unitCarrierPassage c η) :
    MatrixPassNatural cN (extLetterPass c cN) E.newPos := by
  have hcu : ∀ y x t, ∑ x', c (y, x) (x', t) * η x' () = if y = t then η x () else 0 := fun y x t => by
    have h := congrFun (congrFun hc (y, x)) ((), t)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      unitCarrierPassage, Matrix.submatrix_apply, Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at h
    rw [h]
  unfold MatrixPassNatural
  ext ⟨y, ⟨x, u⟩⟩ ⟨b, y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, newPos_apply,
    successiveCablePassage, passageBlock, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ x₁, (∑ x₂, c (y, x) (x₁, x₂) * cN (x₂, u) (b, y')) * η x₁ ()
      = ∑ x₂, (∑ x₁, c (y, x) (x₁, x₂) * η x₁ ()) * cN (x₂, u) (b, y') := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hcu, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The algebra passes the new copy as it passes itself.** -/
theorem newPos_pass : MatrixPassNatural σ (extLetterPass E.ρ σ) E.newPos := E.newPos_letter E.refUnit

include laws in
/-- Right multiplication by the new copy: `x ⊗ y ↦ x ⊗ (y · b)`. -/
theorem extMul_one_newPos :
    E.extMul * ((1 : Matrix (X × E.N) (X × E.N) ℂ) ⊗ₖ E.newPos) =
      Matrix.of fun p q => if p.1 = q.1.1 then E.mN p.2 (q.1.2, q.2) else 0 := by
  have hu' := unit_right_apply laws
  have ht := E.transparent_apply E.refUnit
  ext ⟨x, y⟩ ⟨⟨g₁, y₁⟩, t⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, newPos_apply,
    extMul, openedMul, Matrix.of_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  calc ∑ x₁, (∑ x₂, ∑ x₃, m x (g₁, x₂) * E.ρᴴ (x₂, x₃) (y₁, x₁) * E.mN y (x₃, t)) * η x₁ ()
      = ∑ x₂, ∑ x₃, m x (g₁, x₂) * (∑ x₁, E.ρᴴ (x₂, x₃) (y₁, x₁) * η x₁ ()) * E.mN y (x₃, t) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x₁, x₂, x₃⟩ => ⟨x₂, x₃, x₁⟩
            invFun := fun ⟨x₂, x₃, x₁⟩ => ⟨x₁, x₂, x₃⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = (∑ x₂, m x (g₁, x₂) * η x₂ ()) * E.mN y (y₁, t) := by
        simp only [ht, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_mul]
    _ = _ := by rw [hu']; split_ifs <;> simp

include laws in
/-- **The new copy commutes with the extension up to the passage.** -/
theorem newPos_braid (hσh : σᴴ = σ) (hcomm : E.mN * σ = E.mN) :
    E.extMul * (E.newPos ⊗ₖ (1 : Matrix (X × E.N) (X × E.N) ℂ)) =
      E.extMul * ((1 : Matrix (X × E.N) (X × E.N) ℂ) ⊗ₖ E.newPos) * (extLetterPass E.ρ σ)ᴴ := by
  have hu := unit_left_apply laws
  have hu' := unit_right_apply laws
  have ht := E.transparent_apply E.refUnit
  have hc : ∀ a b c d : E.N, star (σ (a, b) (c, d)) = σ (c, d) (a, b) := fun a b c d => by
    have := congrFun (congrFun hσh (c, d)) (a, b)
    rw [Matrix.conjTranspose_apply] at this
    exact this
  have hm : ∀ y t' y₂, ∑ y₁, ∑ t, E.mN y (y₁, t) * σ (y₁, t) (t', y₂) = E.mN y (t', y₂) := fun y t' y₂ => by
    have := congrFun (congrFun hcomm y) (t', y₂)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
    exact this
  rw [E.extMul_one_newPos laws]
  ext ⟨x, y⟩ ⟨b, ⟨g₂, y₂⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, newPos_apply,
    extMul, openedMul, Matrix.of_apply, Matrix.conjTranspose_apply, successiveCablePassage, passageBlock,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc ∑ x₁, (∑ x₂, ∑ x₃, m x (x₁, x₂) * star (E.ρ (b, g₂) (x₂, x₃)) * E.mN y (x₃, y₂)) * η x₁ ()
      = ∑ x₂, ∑ x₃, (∑ x₁, m x (x₁, x₂) * η x₁ ()) * (star (E.ρ (b, g₂) (x₂, x₃)) * E.mN y (x₃, y₂)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x₁, x₂, x₃⟩ => ⟨x₂, x₃, x₁⟩
            invFun := fun ⟨x₂, x₃, x₁⟩ => ⟨x₁, x₂, x₃⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ x₃, star (E.ρ (b, g₂) (x, x₃)) * (∑ x₁, ∑ x₂, E.mN y (x₁, x₂) * σ (x₁, x₂) (x₃, y₂)) := by
        simp only [hu, ite_mul, one_mul, zero_mul, hm]
        rw [Fintype.sum_eq_single x (fun a ha => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm ha))]
        simp
    _ = _ := by
        simp only [star_sum, star_mul', hc, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x₃, x₁, x₂⟩ => ⟨x₁, x₂, x₃⟩
            invFun := fun ⟨x₁, x₂, x₃⟩ => ⟨x₃, x₁, x₂⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)

/-- **The new copy as a positional map of the extension.** -/
def newPosMap (hσh : σᴴ = σ) (hcomm : E.mN * σ = E.mN) :
    PosMap E.extMul E.extUnit E.mN E.ηN (extLetterPass E.ρ σ) σ where
  γ := E.newPos
  mul := E.newPos_mul laws
  unit := E.newPos_unit
  pass := E.newPos_pass
  braid := E.newPos_braid laws hσh hcomm

theorem newPosMap_γ (hσh : σᴴ = σ) (hcomm : E.mN * σ = E.mN) : (E.newPosMap laws hσh hcomm).γ = E.newPos := rfl

/-- **The wire of the new copy is the cup beside the unit of the reference.** -/
theorem posWire_newPos : posWire E.newPos E.mN E.ηN = unitCup E := by
  ext ⟨⟨x, y⟩, z⟩ u
  simp only [posWire, unitCup, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, newPos_apply,
    Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]


/-! ### The triangle of two positions -/

section Pairs

variable {E}

include laws in
/-- Associativity of the reference, on entries. -/
theorem ref_assoc_apply (x a b c : X) :
    ∑ t, m x (t, c) * m t (a, b) = ∑ t, m x (a, t) * m t (b, c) := by
  have h := congrFun (congrFun laws.assoc x) (a, (b, c))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, multiplyFirstPair, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [sum_ite_eq_outer] at h
  exact h

include laws in
/-- Reassociating a product of four factors: `(g₁ g₂)(h₁ h₂) = g₁ ((g₂ h₁) h₂)`, on entries. -/
theorem ref_assoc4_apply (x g₁ g₂ h₁ h₂ : X) :
    ∑ g, ∑ h, m x (g, h) * m g (g₁, g₂) * m h (h₁, h₂) =
      ∑ t, ∑ z, m x (g₁, t) * m t (z, h₂) * m z (g₂, h₁) := by
  calc ∑ g, ∑ h, m x (g, h) * m g (g₁, g₂) * m h (h₁, h₂)
      = ∑ h, (∑ g, m x (g, h) * m g (g₁, g₂)) * m h (h₁, h₂) := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ h, (∑ t, m x (g₁, t) * m t (g₂, h)) * m h (h₁, h₂) := by
        simp only [ref_assoc_apply laws]
    _ = ∑ t, m x (g₁, t) * ∑ h, m t (g₂, h) * m h (h₁, h₂) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, m x (g₁, t) * ∑ z, m t (z, h₂) * m z (g₂, h₁) := by
        simp only [← ref_assoc_apply laws]
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The product of the reference at two positions, `m (γ_P ⊗ γ_Q)`. -/
def posPair (P Q : PosMap m η E.mN E.ηN E.ρ σ) : Matrix X (E.N × E.N) ℂ := m * (P.γ ⊗ₖ Q.γ)

/-- **The element of the reference at two positions**: the cup at the two positions, `m (γ_P ⊗ γ_Q) mNᴴ ηN`. -/
def pairElt (P Q : PosMap m η E.mN E.ηN E.ρ σ) : Matrix X Unit ℂ := m * (P.γ ⊗ₖ Q.γ) * algCup E.mN E.ηN

theorem posPair_apply (P Q : PosMap m η E.mN E.ηN E.ρ σ) (x : X) (a b : E.N) :
    posPair P Q x (a, b) = ∑ g, ∑ h, m x (g, h) * P.γ g a * Q.γ h b := by
  simp only [posPair, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem posMap_mul_apply (P : PosMap m η E.mN E.ηN E.ρ σ) (g : X) (a₁ s : E.N) :
    ∑ a, P.γ g a * E.mN a (a₁, s) = ∑ g₁, ∑ g₂, m g (g₁, g₂) * P.γ g₁ a₁ * P.γ g₂ s := by
  have h := congrFun (congrFun P.mul g) (a₁, s)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include laws in
/-- **The product at two positions is multiplicative** from the extension `N ⋈ N` of the algebra by itself,
when the two positions commute up to the self-passage. -/
theorem posPair_mul (P Q : PosMap m η E.mN E.ηN E.ρ σ)
    (hPQ : m * (Q.γ ⊗ₖ P.γ) = m * (P.γ ⊗ₖ Q.γ) * σᴴ) :
    posPair P Q * openedMul E.mN σᴴ E.mN = m * (posPair P Q ⊗ₖ posPair P Q) := by
  have hpq : ∀ z b₁ a₂, ∑ g₂, ∑ h₁, m z (g₂, h₁) * ∑ s, ∑ y', P.γ g₂ s * Q.γ h₁ y' * σᴴ (s, y') (b₁, a₂) =
      ∑ q, ∑ p, m z (q, p) * Q.γ q b₁ * P.γ p a₂ := fun z b₁ a₂ => by
    have h := congrFun (congrFun hPQ z) (b₁, a₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h
    calc ∑ g₂, ∑ h₁, m z (g₂, h₁) * ∑ s, ∑ y', P.γ g₂ s * Q.γ h₁ y' * σᴴ (s, y') (b₁, a₂)
        = ∑ s, ∑ y', (∑ g₂, ∑ h₁, m z (g₂, h₁) * (P.γ g₂ s * Q.γ h₁ y')) * σᴴ (s, y') (b₁, a₂) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          simp only [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            { toFun := fun ⟨g₂, h₁, s, y'⟩ => ⟨s, y', g₂, h₁⟩
              invFun := fun ⟨s, y', g₂, h₁⟩ => ⟨g₂, h₁, s, y'⟩
              left_inv := fun ⟨_, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by
                simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ q, ∑ p, m z (q, p) * (Q.γ q b₁ * P.γ p a₂) := h.symm
      _ = _ := by simp only [mul_assoc]
  ext x ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, posPair_apply, openedMul, Matrix.of_apply]
  calc ∑ a, ∑ b, (∑ g, ∑ h, m x (g, h) * P.γ g a * Q.γ h b) *
        (∑ s, ∑ y', E.mN a (a₁, s) * σᴴ (s, y') (b₁, a₂) * E.mN b (y', b₂))
      = ∑ g, ∑ h, ∑ s, ∑ y', m x (g, h) * (∑ a, P.γ g a * E.mN a (a₁, s)) * σᴴ (s, y') (b₁, a₂) *
          (∑ b, Q.γ h b * E.mN b (y', b₂)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨a, b, s, y', g, h⟩ => ⟨g, h, s, y', b, a⟩
            invFun := fun ⟨g, h, s, y', b, a⟩ => ⟨a, b, s, y', g, h⟩
            left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ g, ∑ h, ∑ s, ∑ y', m x (g, h) * (∑ g₁, ∑ g₂, m g (g₁, g₂) * P.γ g₁ a₁ * P.γ g₂ s) *
          σᴴ (s, y') (b₁, a₂) * (∑ h₁, ∑ h₂, m h (h₁, h₂) * Q.γ h₁ y' * Q.γ h₂ b₂) := by
        simp only [posMap_mul_apply]
    _ = ∑ g₁, ∑ h₂, ∑ g₂, ∑ h₁, (∑ g, ∑ h, m x (g, h) * m g (g₁, g₂) * m h (h₁, h₂)) *
          (P.γ g₁ a₁ * Q.γ h₂ b₂) * (∑ s, ∑ y', P.γ g₂ s * Q.γ h₁ y' * σᴴ (s, y') (b₁, a₂)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨g, h, s, y', h₁, h₂, g₁, g₂⟩ => ⟨g₁, h₂, g₂, h₁, s, y', g, h⟩
            invFun := fun ⟨g₁, h₂, g₂, h₁, s, y', g, h⟩ => ⟨g, h, s, y', h₁, h₂, g₁, g₂⟩
            left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ g₁, ∑ h₂, ∑ t, ∑ z, m x (g₁, t) * m t (z, h₂) * (P.γ g₁ a₁ * Q.γ h₂ b₂) *
          (∑ g₂, ∑ h₁, m z (g₂, h₁) * ∑ s, ∑ y', P.γ g₂ s * Q.γ h₁ y' * σᴴ (s, y') (b₁, a₂)) := by
        simp only [ref_assoc4_apply laws]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨g₂, h₁, s, y', t, z⟩ => ⟨t, z, g₂, h₁, s, y'⟩
            invFun := fun ⟨t, z, g₂, h₁, s, y'⟩ => ⟨g₂, h₁, s, y', t, z⟩
            left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ g₁, ∑ h₂, ∑ t, ∑ z, m x (g₁, t) * m t (z, h₂) * (P.γ g₁ a₁ * Q.γ h₂ b₂) *
          (∑ q, ∑ p, m z (q, p) * Q.γ q b₁ * P.γ p a₂) := by
        simp only [hpq]
    _ = ∑ g₁, ∑ q, ∑ p, ∑ h₂, (∑ t, ∑ z, m x (g₁, t) * m t (z, h₂) * m z (q, p)) *
          (P.γ g₁ a₁ * Q.γ q b₁ * P.γ p a₂ * Q.γ h₂ b₂) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨h₂, t, z, q, p⟩ => ⟨q, p, h₂, t, z⟩
            invFun := fun ⟨q, p, h₂, t, z⟩ => ⟨h₂, t, z, q, p⟩
            left_inv := fun ⟨_, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ g₁, ∑ q, ∑ p, ∑ h₂, (∑ u, ∑ v, m x (u, v) * m u (g₁, q) * m v (p, h₂)) *
          (P.γ g₁ a₁ * Q.γ q b₁ * P.γ p a₂ * Q.γ h₂ b₂) := by
        simp only [ref_assoc4_apply laws]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨g₁, q, p, h₂, u, v⟩ => ⟨u, v, p, h₂, g₁, q⟩
            invFun := fun ⟨u, v, p, h₂, g₁, q⟩ => ⟨g₁, q, p, h₂, u, v⟩
            left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)

end Pairs


section Pairs2

variable {E}

/-- **The algebra passes the product at two positions as it passes the two copies.** -/
theorem posPair_pass (P Q : PosMap m η E.mN E.ηN E.ρ σ) :
    MatrixPassNatural (successiveCablePassage σ σ) E.ρ (posPair P Q) := by
  have hc := successiveCablePassage_unitary E.ρ E.ρ E.ρu E.ρu' E.ρu E.ρu'
  have hprod : MatrixPassNatural (successiveCablePassage E.ρ E.ρ) E.ρ m := by
    have h := E.passMul.adjoint E.ρu' hc.1
    rwa [Matrix.conjTranspose_conjTranspose] at h
  exact hprod.mul (P.pass.kronecker Q.pass)

variable (E) in
/-- **The algebra passed through itself by the self-passage**, a passed algebra of its own reference. -/
abbrev selfPassed (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) : PassedAlgebra E.mN E.ηN where
  N := E.N
  mN := E.mN
  ηN := E.ηN
  lawsN := E.lawsN
  stdN := E.stdN
  ρ := σ
  ρu := by rw [hσh]; exact hσ
  ρu' := by rw [hσh]; exact hσ
  passMul := σMul
  natMul := by rw [hσh]; exact σMul
  natUnit := by rw [hσh]; exact σUnit
  refUnit := σUnit

variable (E) in
/-- The cup on the first and the third copy, with the unit on the second. -/
def cupOneThree : Matrix ((E.N × E.N) × E.N) Unit ℂ :=
  Matrix.of fun p _ => E.ηN p.1.2 () * algCup E.mN E.ηN (p.1.1, p.2) ()

include laws in
theorem posPair_unit_right (P Q : PosMap m η E.mN E.ηN E.ρ σ) (x : X) (a : E.N) :
    ∑ b, posPair P Q x (a, b) * E.ηN b () = P.γ x a := by
  have hu := unit_right_apply laws
  have hq : ∀ h, ∑ b, Q.γ h b * E.ηN b () = η h () := fun h => by
    have := congrFun (congrFun Q.unit h) ()
    rwa [Matrix.mul_apply] at this
  simp only [posPair_apply, Finset.sum_mul]
  calc ∑ b, ∑ g, ∑ h, m x (g, h) * P.γ g a * Q.γ h b * E.ηN b ()
      = ∑ g, (∑ h, m x (g, h) * η h ()) * P.γ g a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← hq h, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Pairs2


section Pairs3

variable {E}

include laws in
theorem posPair_unit_left (P Q : PosMap m η E.mN E.ηN E.ρ σ) (x : X) (b : E.N) :
    ∑ a, posPair P Q x (a, b) * E.ηN a () = Q.γ x b := by
  have hu := unit_left_apply laws
  have hp : ∀ g, ∑ a, P.γ g a * E.ηN a () = η g () := fun g => by
    have := congrFun (congrFun P.unit g) ()
    rwa [Matrix.mul_apply] at this
  simp only [posPair_apply, Finset.sum_mul]
  calc ∑ a, ∑ g, ∑ h, m x (g, h) * P.γ g a * Q.γ h b * E.ηN a ()
      = ∑ h, ∑ g, m x (g, h) * (∑ a, P.γ g a * E.ηN a ()) * Q.γ h b := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨a, g, h⟩ => ⟨h, g, a⟩
            invFun := fun ⟨h, g, a⟩ => ⟨a, g, h⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ h, (∑ g, m x (g, h) * η g ()) * Q.γ h b := by
        simp only [hp, Finset.sum_mul]
    _ = _ := by simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include laws in
/-- The wire at the first position is the image of the cup on the first and third copies. -/
theorem posWire_eq_left (P Q : PosMap m η E.mN E.ηN E.ρ σ) :
    posWire P.γ E.mN E.ηN = (posPair P Q ⊗ₖ (1 : Matrix E.N E.N ℂ)) * cupOneThree E := by
  ext ⟨x, c⟩ u
  obtain rfl : u = () := rfl
  rw [posWire_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, cupOneThree, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← posPair_unit_right laws P Q x a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

include laws in
/-- The wire at the second position is the image of the cup on the second and third copies. -/
theorem posWire_eq_right (P Q : PosMap m η E.mN E.ηN E.ρ σ) (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    posWire Q.γ E.mN E.ηN =
      (posPair P Q ⊗ₖ (1 : Matrix E.N E.N ℂ)) * unitCup (E.selfPassed hσ hσh σMul σUnit) := by
  ext ⟨x, c⟩ u
  obtain rfl : u = () := rfl
  rw [posWire_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, unitCup, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← posPair_unit_left laws P Q x b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

include laws in
/-- **The product at two positions intertwines left multiplications.** -/
theorem posPair_leftAction (P Q : PosMap m η E.mN E.ηN E.ρ σ)
    (hPQ : m * (Q.γ ⊗ₖ P.γ) = m * (P.γ ⊗ₖ Q.γ) * σᴴ) (c : Matrix (E.N × E.N) Unit ℂ) :
    frobeniusLeftAction m (posPair P Q * c) * posPair P Q =
      posPair P Q * frobeniusLeftAction (openedMul E.mN σᴴ E.mN) c := by
  refine mat_ext_columnTensor fun a b => ?_
  unfold frobeniusLeftAction
  rw [Matrix.mul_assoc, Matrix.mul_assoc, insertLeftUnit_mul_col, Matrix.mul_assoc, Matrix.mul_assoc,
    insertLeftUnit_mul_col, ← kronecker_mul_columnTensor, ← Matrix.mul_assoc, ← posPair_mul laws P Q hPQ,
    Matrix.mul_assoc]

variable (E) in
/-- The three-leg spider of the algebra: `(mNᴴ ⊗ 1) mNᴴ ηN`, on entries. -/
def spider3 : Matrix ((E.N × E.N) × E.N) Unit ℂ :=
  Matrix.of fun p _ => ∑ t, star (E.mN t (p.1.1, p.1.2)) * algCup E.mN E.ηN (t, p.2) ()

variable (E) in
theorem spider_left :
    ((E.mNᴴ * E.mN) ⊗ₖ (1 : Matrix E.N E.N ℂ)) * cupOneThree E = spider3 E := by
  have hr := unit_right_apply E.lawsN
  ext ⟨⟨a, b⟩, c⟩ u
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, cupOneThree, spider3, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc ∑ a', ∑ b', (∑ t, star (E.mN t (a, b)) * E.mN t (a', b')) * (E.ηN b' () * algCup E.mN E.ηN (a', c) ())
      = ∑ t, ∑ a', star (E.mN t (a, b)) * (∑ b', E.mN t (a', b') * E.ηN b' ()) * algCup E.mN E.ηN (a', c) () := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨a', b', t⟩ => ⟨t, a', b'⟩
            invFun := fun ⟨t, a', b'⟩ => ⟨a', b', t⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [hr, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

variable (E) in
theorem spider_right (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN) :
    ((E.mNᴴ * E.mN) ⊗ₖ (1 : Matrix E.N E.N ℂ)) * unitCup (E.selfPassed hσ hσh σMul σUnit) = spider3 E := by
  have hl := unit_left_apply E.lawsN
  ext ⟨⟨a, b⟩, c⟩ u
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, unitCup, spider3, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc ∑ a', ∑ b', (∑ t, star (E.mN t (a, b)) * E.mN t (a', b')) * (E.ηN a' () * algCup E.mN E.ηN (b', c) ())
      = ∑ t, ∑ b', star (E.mN t (a, b)) * (∑ a', E.mN t (a', b') * E.ηN a' ()) * algCup E.mN E.ηN (b', c) () := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨a', b', t⟩ => ⟨t, b', a'⟩
            invFun := fun ⟨t, b', a'⟩ => ⟨a', b', t⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } _ _ (fun ⟨_, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [hl, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

variable (E) in
theorem spider_wire :
    (Matrix.of fun p q : (E.N × E.N) × E.N =>
        if p.1.1 = q.1.1 then (E.mNᴴ * E.mN) (p.1.2, p.2) (q.1.2, q.2) else 0) * cupOneThree E = spider3 E := by
  have hl := unit_left_apply E.lawsN
  have ha := ref_assoc_apply E.lawsN
  ext ⟨⟨a, b⟩, c⟩ u
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [cupOneThree, spider3, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_apply,
    Matrix.conjTranspose_apply, algCup]
  calc ∑ x, ∑ x₁, (∑ x₂, star (E.mN x₂ (b, c)) * E.mN x₂ (x, x₁)) *
        (E.ηN x () * ∑ r, star (E.mN r (a, x₁)) * E.ηN r ())
      = ∑ x₂, ∑ x₁, star (E.mN x₂ (b, c)) * (∑ x, E.mN x₂ (x, x₁) * E.ηN x ()) *
          ∑ r, star (E.mN r (a, x₁)) * E.ηN r () := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨x, x₁, r, x₂⟩ => ⟨x₂, x₁, r, x⟩
            invFun := fun ⟨x₂, x₁, r, x⟩ => ⟨x, x₁, r, x₂⟩
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ x₂, star (E.mN x₂ (b, c)) * ∑ r, star (E.mN r (a, x₂)) * E.ηN r () := by
        simp only [hl, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
    _ = ∑ r, E.ηN r () * star (∑ x₂, E.mN r (a, x₂) * E.mN x₂ (b, c)) := by
        simp only [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ r, E.ηN r () * star (∑ t, E.mN r (t, c) * E.mN t (a, b)) := by simp only [ha]
    _ = _ := by
        simp only [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Pairs3


section Triangle

variable {E}

include laws in
/-- Left multiplication by the element at two positions, on the image of the three copies. -/
theorem pairElt_leftAction_image (P Q : PosMap m η E.mN E.ηN E.ρ σ) (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (hcomm : E.mN * σ = E.mN) (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN)
    (hPQ : m * (Q.γ ⊗ₖ P.γ) = m * (P.γ ⊗ₖ Q.γ) * σᴴ) (v : Matrix ((E.N × E.N) × E.N) Unit ℂ) :
    frobeniusLeftAction E.extMul (E.extK * pairElt P Q) * ((posPair P Q ⊗ₖ (1 : Matrix E.N E.N ℂ)) * v) =
      (posPair P Q ⊗ₖ (1 : Matrix E.N E.N ℂ)) * (((E.mNᴴ * E.mN) ⊗ₖ (1 : Matrix E.N E.N ℂ)) * v) := by
  have hpe : pairElt P Q = posPair P Q * algCup E.mN E.ηN := rfl
  rw [E.ext_leftAction_extK, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hpe,
    posPair_leftAction laws P Q hPQ, cup_leftAction E.lawsN hσ hσh hcomm σMul σUnit, ← Matrix.mul_assoc,
    Matrix.mul_assoc (posPair P Q), ← Matrix.mul_one (1 : Matrix E.N E.N ℂ), Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_assoc]

include laws in
/-- **The triangle with the wire at the first position**: `w_P w_Q = e_PQ w_P`, where `e_PQ` is the element of the
reference at the two positions and `w_P`, `w_Q` are the wires at the positions. -/
theorem posWire_mul_posWire (P Q : PosMap m η E.mN E.ηN E.ρ σ) (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (hcomm : E.mN * σ = E.mN) (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN)
    (hPQ : m * (Q.γ ⊗ₖ P.γ) = m * (P.γ ⊗ₖ Q.γ) * σᴴ) :
    frobeniusLeftAction E.extMul (posWire P.γ E.mN E.ηN) * posWire Q.γ E.mN E.ηN =
      frobeniusLeftAction E.extMul (E.extK * pairElt P Q) * posWire P.γ E.mN E.ηN := by
  have hσ' : σᴴ * σ = 1 := by rw [hσh]; exact hσ
  have hσ'' : σ * σᴴ = 1 := by rw [hσh]; exact hσ
  have hρ := (successiveCablePassage_unitary σ σ hσ' hσ'' hσ' hσ'').2
  have hw1 := posWire_eq_left laws P Q
  have hw2 := posWire_eq_right laws P Q hσ hσh σMul σUnit
  have hR := newWire_rightAction (E := E.selfPassed hσ hσh σMul σUnit) E.lawsN hσ hσh hcomm σMul σUnit
  rw [hw1, hw2, pairElt_leftAction_image laws P Q hσ hσh hcomm σMul σUnit hPQ, spider_left]
  rw [show E.extMul = openedMul m E.ρᴴ E.mN from rfl,
    ext_map_elem (posPair P Q) (posPair_mul laws P Q hPQ) (posPair_pass P Q) hρ E.ρu, ← rightAction_mul_eq]
  congr 1
  rw [show openedMul (openedMul E.mN σᴴ E.mN) (successiveCablePassage σ σ)ᴴ E.mN =
      openedMul (E.selfPassed hσ hσh σMul σUnit).extMul
        (extLetterPass (E.selfPassed hσ hσh σMul σUnit).ρ σ)ᴴ (E.selfPassed hσ hσh σMul σUnit).mN from rfl, hR]
  exact spider_wire E

include laws in
/-- **The triangle with the wires at the two positions**: `e_PQ w_P = e_PQ w_Q`. -/
theorem pair_mul_posWire (P Q : PosMap m η E.mN E.ηN E.ρ σ) (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (hcomm : E.mN * σ = E.mN) (σMul : MatrixPassNatural σ (successiveCablePassage σ σ) E.mNᴴ)
    (σUnit : MatrixPassNatural unitCarrierPassage σ E.ηN)
    (hPQ : m * (Q.γ ⊗ₖ P.γ) = m * (P.γ ⊗ₖ Q.γ) * σᴴ) :
    frobeniusLeftAction E.extMul (E.extK * pairElt P Q) * posWire P.γ E.mN E.ηN =
      frobeniusLeftAction E.extMul (E.extK * pairElt P Q) * posWire Q.γ E.mN E.ηN := by
  rw [posWire_eq_left laws P Q, posWire_eq_right laws P Q hσ hσh σMul σUnit,
    pairElt_leftAction_image laws P Q hσ hσh hcomm σMul σUnit hPQ,
    pairElt_leftAction_image laws P Q hσ hσh hcomm σMul σUnit hPQ, spider_left, spider_right]

end Triangle

end PassedAlgebra

end SymPlGH.Paper.Section15
