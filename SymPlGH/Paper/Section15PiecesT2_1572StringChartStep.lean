module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# One letter more: the passage of the numbering through a string, and the cuts by the pieces

* `succ_conj_kron`: conjugating `N ⊗ Z` on `Y ⊗ T` by the passage of the numbering through `Y` and then through `T`
  is `N ⊗ (c_T^* (Z ⊗ 1) c_T)` placed after `Y`;
* `cut_sandwich`: in a ring, the cut of a sum of letters followed by passed operators by `g d` does not see the cuts
  inside the letters, when `g` commutes with the letters and `d` with the letters and with `g`.

Paper: Lemma 15.75 (T2e); the proof, *the algebra of a string*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {Λ Y T : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]

/-- **Conjugation by the successive passage**: `N ⊗ Z` on `Y ⊗ T`, conjugated by the passage of the numbering through
`Y ⊗ T`, is `(c_Y^* ⊗ 1)(N ⊗ c_T^*(Z ⊗ 1)c_T)(c_Y ⊗ 1)`. -/
theorem succ_conj_kron (c : Matrix (Y × Λ) (Λ × Y) ℂ) (cT : Matrix (T × Λ) (Λ × T) ℂ) (N : Matrix Y Y ℂ)
    (Z : Matrix T T ℂ) :
    ((successiveCarrierPassage c cT)ᴴ * ((N ⊗ₖ Z) ⊗ₖ (1 : Matrix Λ Λ ℂ)) * successiveCarrierPassage c cT).submatrix
        (Equiv.prodAssoc Λ Y T) (Equiv.prodAssoc Λ Y T) =
      (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (N ⊗ₖ (cTᴴ * (Z ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cT)).submatrix
        (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T) * (c ⊗ₖ (1 : Matrix T T ℂ)) := by
  ext ⟨⟨i, y₁⟩, t₁⟩ ⟨⟨j, y₂⟩, t₂⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
    star_sum, star_mul']
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.2.2.1),
    fun q => (q.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.1, q.2.2.1, q.2.2.2.2.2.2, q.2.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-! ### Operators placed after a doubled wire -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **An operator `X` of `𝒩 ⊗ T` placed after `Y`**: `(c^* ⊗ 1)(1 ⊗ X)(c ⊗ 1)`. -/
def afterD (c : Matrix (Y × Λ) (Λ × Y) ℂ) (X : Matrix (Λ × T) (Λ × T) ℂ) : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (c ⊗ₖ (1 : Matrix T T ℂ))

/-- **The operators `K_{w′}` placed after `Y`, the coordinate `w` of a word passing `Y`**:
`(c^* ⊗ 1)(∑_{w′} (Pw)_{w′ w} ⊗ K_{w′})(c ⊗ 1)`. -/
def afterP (c : Matrix (Y × Λ) (Λ × Y) ℂ) (Pw : Matrix (Y × W) (W × Y) ℂ) (w : W)
    (K : W → Matrix (Λ × T) (Λ × T) ℂ) : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (∑ w', passageBlock Pw w' w ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _)
    (Equiv.prodAssoc _ _ _) * (c ⊗ₖ (1 : Matrix T T ℂ))

/-- `X` placed after `Y`, around the operators placed after `Y`: the cut of the operators. -/
theorem afterD_afterP_afterD (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1) (Pw : Matrix (Y × W) (W × Y) ℂ)
    (w : W) (K : W → Matrix (Λ × T) (Λ × T) ℂ) (X X' : Matrix (Λ × T) (Λ × T) ℂ) :
    afterD c X * afterP c Pw w K * afterD c X' = afterP c Pw w (fun w' => X * K w' * X') := by
  have hcc : (c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have hm : ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T) *
      (∑ w', passageBlock Pw w' w ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ X').submatrix (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T) =
      (∑ w', passageBlock Pw w' w ⊗ₖ (X * K w' * X')).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  unfold afterD afterP
  calc _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y Λ T)
          (Equiv.prodAssoc Y Λ T) * ((c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ))) *
        (∑ w', passageBlock Pw w' w ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ))) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ X').submatrix (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T)) *
        (c ⊗ₖ (1 : Matrix T T ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcc, Matrix.mul_one, Matrix.mul_one, hm]

/-! ### Cuts in a ring -/

/-- **The cut of a string does not see the cuts inside its first letter**: for `g d` with `g` idempotent commuting
with `d` and with the letters `x_i`, `d` commuting with the letters, and `d a_i d = d a′_i d`,
`(g d)(∑ (g x_i g) a_i)(g d) = (g d)(∑ x_i a′_i)(g d)`. -/
theorem cut_sandwich {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (g d : R) (x a a' : ι → R) (hg : g * g = g)
    (hgd : g * d = d * g) (hxd : ∀ i, x i * d = d * x i) (hgx : ∀ i, g * x i = x i * g)
    (had : ∀ i, d * a i * d = d * a' i * d) :
    g * d * (∑ i ∈ s, g * x i * g * a i) * (g * d) = g * d * (∑ i ∈ s, x i * a' i) * (g * d) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have r1 : ∀ z, g * (d * z) = d * (g * z) := fun z => by rw [← mul_assoc, hgd, mul_assoc]
  have r2 : ∀ z, x i * (d * z) = d * (x i * z) := fun z => by rw [← mul_assoc, hxd, mul_assoc]
  have r3 : ∀ z, g * (x i * z) = x i * (g * z) := fun z => by rw [← mul_assoc, hgx, mul_assoc]
  have r4 : ∀ z, g * (g * z) = g * z := fun z => by rw [← mul_assoc, hg]
  have e1 : g * d * (g * x i * g * a i) * (g * d) = x i * g * (d * a i * d) * g := by
    simp only [mul_assoc, r1, r2, r3, r4, hgd, hxd, hgx, hg]
  have e2 : g * d * (x i * a' i) * (g * d) = x i * g * (d * a' i * d) * g := by
    simp only [mul_assoc, r1, r2, r3, r4, hgd, hxd, hgx, hg]
  rw [e1, e2, had]

/-- **The chart of a cut string is multiplicative** once the uncut action is: for a cut `e S` with `e`, `S`
idempotent and `e` commuting with `S`, `e` and `S` commuting with the uncut operators, and `U v U v′ = U w`,
`(e S U v S)(e S U v′ S) = e S U w S`. -/
theorem cut_chart_mul {R : Type*} [Ring R] (e S u u' w : R) (he : e * e = e) (hS : S * S = S)
    (heS : e * S = S * e) (heu : e * u = u * e) (hSu' : S * u' = u' * S) (huw : u * u' = w) :
    e * S * u * S * (e * S * u' * S) = e * S * w * S := by
  rw [← huw]
  have r1 : ∀ z, S * (e * z) = e * (S * z) := fun z => by rw [← mul_assoc, ← heS, mul_assoc]
  have r2 : ∀ z, u * (e * z) = e * (u * z) := fun z => by rw [← mul_assoc, ← heu, mul_assoc]
  have r3 : ∀ z, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  have r4 : ∀ z, S * (S * z) = S * z := fun z => by rw [← mul_assoc, hS]
  have r5 : ∀ z, u' * (S * z) = S * (u' * z) := fun z => by rw [← mul_assoc, ← hSu', mul_assoc]
  simp only [mul_assoc, r1, r2, r3, r4, r5, ← hSu', hS, he, ← heS, ← heu]

theorem submatrix_sum' {ι m n m' n' : Type} (s : Finset ι) (f : ι → Matrix m n ℂ) (r : m' → m) (q : n' → n) :
    (∑ i ∈ s, f i).submatrix r q = ∑ i ∈ s, (f i).submatrix r q := by
  ext; simp [Matrix.sum_apply]

/-- **A slice of the first letter followed by a coordinate of the word passed through `Y`** is the coordinate of
the word `H W` conjugated by the passage of the numbering through `Y ⊗ T`. -/
theorem passed_wordSlice (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1) (cT : Matrix (T × Λ) (Λ × T) ℂ)
    {H : Type} [Fintype H] [DecidableEq H] (B : H → Matrix Y Y ℂ) (Pw : Matrix (Y × W) (W × Y) ℂ)
    (ρ : W → Matrix T T ℂ) (h : H × W) :
    ((cᴴ * (B h.1 ⊗ₖ (1 : Matrix Λ Λ ℂ)) * c) ⊗ₖ (1 : Matrix T T ℂ)) *
        afterP c Pw h.2 (fun w' => cTᴴ * (ρ w' ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cT) =
      ((successiveCarrierPassage c cT)ᴴ * (wordSlice B Pw ρ h ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        successiveCarrierPassage c cT).submatrix (Equiv.prodAssoc Λ Y T) (Equiv.prodAssoc Λ Y T) := by
  have hcc : (c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have hB : ((B h.1 ⊗ₖ (1 : Matrix Λ Λ ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
      (∑ w', passageBlock Pw w' h.2 ⊗ₖ (cTᴴ * (ρ w' ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cT)).submatrix
        (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T) =
      ∑ w', ((B h.1 * passageBlock Pw w' h.2) ⊗ₖ (cTᴴ * (ρ w' ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cT)).submatrix
        (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T) := by
    have e : ((B h.1 ⊗ₖ (1 : Matrix Λ Λ ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
        (B h.1 ⊗ₖ (1 : Matrix (Λ × T) (Λ × T) ℂ)).submatrix (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T) := by
      ext ⟨⟨a, b⟩, c'⟩ ⟨⟨a', b'⟩, c''⟩
      simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      split_ifs <;> simp_all
    rw [e, Matrix.submatrix_mul_equiv, Matrix.mul_sum]
    rw [← submatrix_sum']
    congr 1
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold afterP
  calc _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((B h.1 ⊗ₖ (1 : Matrix Λ Λ ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
        ((c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ))) *
        (∑ w', passageBlock Pw w' h.2 ⊗ₖ (cTᴴ * (ρ w' ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cT)).submatrix
          (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T) * (c ⊗ₖ (1 : Matrix T T ℂ)) := by
        have hk : (cᴴ * (B h.1 ⊗ₖ (1 : Matrix Λ Λ ℂ)) * c) ⊗ₖ (1 : Matrix T T ℂ) =
            (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((B h.1 ⊗ₖ (1 : Matrix Λ Λ ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
              (c ⊗ₖ (1 : Matrix T T ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
        rw [hk]
        simp only [Matrix.mul_assoc]
    _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (∑ w', ((B h.1 * passageBlock Pw w' h.2) ⊗ₖ
          (cTᴴ * (ρ w' ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cT)).submatrix (Equiv.prodAssoc Y Λ T) (Equiv.prodAssoc Y Λ T)) *
          (c ⊗ₖ (1 : Matrix T T ℂ)) := by
        rw [hcc, Matrix.mul_one, Matrix.mul_assoc (cᴴ ⊗ₖ _), hB]
    _ = _ := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, wordSlice, sum_kronecker', submatrix_sum', succ_conj_kron]

/-- One term of `cut_sandwich`. -/
theorem cut_term {R : Type*} [Ring R] (g d x a : R) (hg : g * g = g) (hgd : g * d = d * g) (hxd : x * d = d * x)
    (hgx : g * x = x * g) :
    g * d * (g * x * g * a) * (g * d) = x * g * (d * a * d) * g ∧
      g * d * (x * a) * (g * d) = x * g * (d * a * d) * g := by
  have r1 : ∀ z, g * (d * z) = d * (g * z) := fun z => by rw [← mul_assoc, hgd, mul_assoc]
  have r2 : ∀ z, x * (d * z) = d * (x * z) := fun z => by rw [← mul_assoc, hxd, mul_assoc]
  have r3 : ∀ z, g * (x * z) = x * (g * z) := fun z => by rw [← mul_assoc, hgx, mul_assoc]
  have r4 : ∀ z, g * (g * z) = g * z := fun z => by rw [← mul_assoc, hg]
  exact ⟨by simp only [mul_assoc, r1, r2, r3, r4, hgd, hxd, hgx, hg],
    by simp only [mul_assoc, r1, r2, r3, r4, hgd, hxd, hgx, hg]⟩

end SymPlGH.Paper.Section15Steps
