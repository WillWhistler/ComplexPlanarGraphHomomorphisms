module

public import SymPlGH.Paper.Section15LoopsSwapPairs

/-!
# Exchanging two pairs using the crossings of their individual factors

On four wires, write the three adjacent crossings as `S₁, S₂, S₃`. The product
uses `S₁ S₂` before multiplying in pairs. The crossing of two pairs is
`S₂ S₃ S₁ S₂`. When the product follows this crossing, the two middle
crossings cancel on the mixed range. The other two crossings disappear
by the exchange identities for the individual products.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps.ChartExchangeFour

open Matrix
open scoped Kronecker

variable {W : Type} [Fintype W] [DecidableEq W]

abbrev Quad (W : Type) := (W × W) × (W × W)

/-- The operator on the two middle wires. -/
def middle (C : Matrix (W × W) (W × W) ℂ) : Matrix (Quad W) (Quad W) ℂ :=
  (((1 : Matrix W W ℂ) ⊗ₖ C) ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupOut W)

/-- Cross the left pair through the first factor of the right pair. -/
def lead (C : Matrix (W × W) (W × W) ℂ) : Matrix (Quad W) (Quad W) ℂ :=
  (C ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)) * middle C

/-- Cross the remaining pair through the last factor. -/
def trail (C : Matrix (W × W) (W × W) ℂ) : Matrix (Quad W) (Quad W) ℂ :=
  middle C * ((1 : Matrix (W × W) (W × W) ℂ) ⊗ₖ C)

omit [Fintype W] [DecidableEq W] in
private theorem regroup (A B D E : Matrix W W ℂ) :
    (A ⊗ₖ B) ⊗ₖ (D ⊗ₖ E) =
      ((A ⊗ₖ (B ⊗ₖ D)) ⊗ₖ E).submatrix (pairRegroupOut W) (pairRegroupOut W) := by
  ext ⟨⟨_,_⟩,⟨_,_⟩⟩ ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pairRegroupOut, Equiv.coe_fn_mk, mul_assoc]

private theorem middle_mul (C : Matrix (W × W) (W × W) ℂ) (A B D E : Matrix W W ℂ) :
    middle C * ((A ⊗ₖ B) ⊗ₖ (D ⊗ₖ E)) =
      ((A ⊗ₖ (C * (B ⊗ₖ D))) ⊗ₖ E).submatrix (pairRegroupOut W) (pairRegroupOut W) := by
  rw [middle, regroup, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem mul_middle (C : Matrix (W × W) (W × W) ℂ) (A B D E : Matrix W W ℂ) :
    ((A ⊗ₖ B) ⊗ₖ (D ⊗ₖ E)) * middle C =
      ((A ⊗ₖ ((B ⊗ₖ D) * C)) ⊗ₖ E).submatrix (pairRegroupOut W) (pairRegroupOut W) := by
  rw [middle, regroup, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem middle_square (C : Matrix (W × W) (W × W) ℂ) : middle C * middle C = middle (C * C) := by
  simp only [middle, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Exchange for mixed pairs. The square of the crossing is used only on the
range of `A ⊗ P`, with no global symmetry assumption. -/
theorem exchange (C : Matrix (W × W) (W × W) ℂ) (m : Matrix W (W × W) ℂ) (A P : Matrix W W ℂ)
    (hc : C * (A ⊗ₖ P) = (P ⊗ₖ A) * C) (hs : C * C * (A ⊗ₖ P) = A ⊗ₖ P)
    (ha : m * (A ⊗ₖ P) = m * C * (A ⊗ₖ P)) (hp : m * (P ⊗ₖ A) = m * C * (P ⊗ₖ A)) :
    let F := (m ⊗ₖ m) * lead C
    let Q := (A ⊗ₖ A) ⊗ₖ (P ⊗ₖ P)
    F * Q = F * (trail C * lead C) * Q := by
  let I : Matrix (W × W) (W × W) ℂ := 1
  let Q₀ := (A ⊗ₖ A) ⊗ₖ (P ⊗ₖ P)
  let Q₁ := (A ⊗ₖ P) ⊗ₖ (A ⊗ₖ P)
  let Q₂ := (P ⊗ₖ A) ⊗ₖ (A ⊗ₖ P)
  let Q₃ := (P ⊗ₖ A) ⊗ₖ (P ⊗ₖ A)
  have hmid : middle C * Q₀ = Q₁ * middle C := by
    unfold Q₀ Q₁
    rw [middle_mul, mul_middle, hc]
  have hu : lead C * Q₀ = Q₂ * lead C := by
    rw [lead, Matrix.mul_assoc, hmid, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Q₁, Q₂, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hc]
  have ht : (I ⊗ₖ C) * Q₂ = Q₃ * (I ⊗ₖ C) := by
    simp only [I, Q₂, Q₃, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hc]
  have hs' : middle C * middle C * Q₃ = Q₃ := by
    unfold Q₃
    rw [middle_square, middle_mul, hs, ← regroup]
  have huv : lead C * trail C * Q₂ = (C ⊗ₖ C) * Q₂ := by
    calc lead C * trail C * Q₂ =
          (C ⊗ₖ I) * ((middle C * middle C) * ((I ⊗ₖ C) * Q₂)) := by
            simp only [lead, trail, I, Matrix.mul_assoc]
      _ = (C ⊗ₖ I) * ((I ⊗ₖ C) * Q₂) := by
            rw [ht, ← Matrix.mul_assoc (middle C * middle C), hs']
      _ = (C ⊗ₖ C) * Q₂ := by
            unfold I
            rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hm : (m ⊗ₖ m) * ((C ⊗ₖ C) * Q₂) = (m ⊗ₖ m) * Q₂ := by
    unfold Q₂
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hp, ← ha,
      ← Matrix.mul_kronecker_mul]
  change (m ⊗ₖ m) * lead C * Q₀ = (m ⊗ₖ m) * lead C * (trail C * lead C) * Q₀
  simp only [Matrix.mul_assoc, hu]
  rw [← Matrix.mul_assoc (trail C), ← Matrix.mul_assoc (lead C), ← Matrix.mul_assoc (lead C),
    huv, ← Matrix.mul_assoc _ ((C ⊗ₖ C) * Q₂), hm, Matrix.mul_assoc]

omit [Fintype W] in
private theorem middle_apply (C : Matrix (W × W) (W × W) ℂ) (i j k l a b c d : W) :
    middle C ((i,j),(k,l)) ((a,b),(c,d)) =
      (if i = a then 1 else 0) * C (j,k) (b,c) * (if l = d then 1 else 0) := rfl

theorem lead_apply (C : Matrix (W × W) (W × W) ℂ) (i j k l a b c d : W) :
    lead C ((i,j),(k,l)) ((a,b),(c,d)) =
      (∑ t, C (i,j) (a,t) * C (t,k) (b,c)) * (if l = d then 1 else 0) := by
  simp only [lead, Matrix.mul_apply, Fintype.sum_prod_type, middle_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, ite_true]

theorem trail_apply (C : Matrix (W × W) (W × W) ℂ) (i j k l a b c d : W) :
    trail C ((i,j),(k,l)) ((a,b),(c,d)) =
      (if i = a then 1 else 0) * ∑ t, C (j,k) (b,t) * C (t,l) (c,d) := by
  simp only [trail, Matrix.mul_apply, Fintype.sum_prod_type, middle_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, ite_true]

end SymPlGH.Paper.Section15Steps.ChartExchangeFour
