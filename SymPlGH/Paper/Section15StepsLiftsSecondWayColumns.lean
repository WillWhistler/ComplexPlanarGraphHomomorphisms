module

public import SymPlGH.Paper.Section15StepsLiftsPassageOfColumns
public import SymPlGH.Paper.Section15StepsLiftsUnpad

/-!
# Section 15.11, Lemma 15.48 ((10d)): a passage on a range from its columns (Lemma 13.4)

A partial isometry `K : D ⊗ Z → Z ⊗ D` from `D ⊗ Π` onto `Π ⊗ D` whose blocks along each column are orthogonal
idempotents has Hermitian blocks: `B_{c x} = Π B_{c x} = ∑_a B_{a x}^* B_{a x} B_{c x} = B_{c x}^* B_{c x}`. So its
rows sum to `Π` as well, `∑_x B_{a x} = ∑_x B_{a x} B_{a x}^* = Π`, and it is a passage on the range of `Π`.

For a padding `K = (1 ⊗ 1 ⊗ ψ)(1 ⊗ w ⊗ 1)(φ ⊗ 1 ⊗ 1)` the columns are orthogonal idempotents as soon as `φ`, `w`
and `ψ` respect a coproduct `m` of the middle wire and the copying of `D`.

* `passageBlock_gram_sum`, `passageBlock_cogram_sum`: the blocks of `K^* K` and `K K^*`.
* `passageBlock_herm_of_columns`, `rows_of_columns`, `passageOnRange_of_copy`.
* `padTriple_apply`, `padCol_sum_seven`, `padCol_sum_five`, `padCol_sum_three`, `padTriple_columns`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Rows

variable {Z D : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]

/-- The blocks of `K^* K`: `∑_a B_{a x}^* B_{a y}`. -/
theorem passageBlock_gram_sum (K : Matrix (Z × D) (D × Z) ℂ) (P : Matrix Z Z ℂ)
    (h1 : Kᴴ * K = (1 : Matrix D D ℂ) ⊗ₖ P) (x y : D) :
    ∑ a, (passageBlock K a x)ᴴ * passageBlock K a y = if x = y then P else 0 := by
  ext z z'
  have e := congrFun (congrFun h1 (x, z)) (y, z')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply] at e
  rw [Finset.sum_comm] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock]
  rw [e]
  by_cases hxy : x = y <;> simp [hxy]

/-- The blocks of `K K^*`: `∑_x B_{a x} B_{c x}^*`. -/
theorem passageBlock_cogram_sum (K : Matrix (Z × D) (D × Z) ℂ) (P : Matrix Z Z ℂ)
    (h2 : K * Kᴴ = P ⊗ₖ (1 : Matrix D D ℂ)) (a c : D) :
    ∑ x, passageBlock K a x * (passageBlock K c x)ᴴ = if a = c then P else 0 := by
  ext z z'
  have e := congrFun (congrFun h2 (z, a)) (z', c)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock]
  rw [e]
  by_cases hac : a = c <;> simp [hac]

/-- **The blocks are Hermitian**: `B_{c x} = B_{c x}^* B_{c x}`, from `∑_a B_{a x}^* B_{a x} = Π`, `Π B = B` and the
orthogonality of the idempotents of a column. -/
theorem passageBlock_eq_gram_of_columns (P : Matrix Z Z ℂ) (K : Matrix (Z × D) (D × Z) ℂ)
    (h1 : Kᴴ * K = (1 : Matrix D D ℂ) ⊗ₖ P) (hl : (P ⊗ₖ (1 : Matrix D D ℂ)) * K = K)
    (hcol : ∀ x a c, passageBlock K a x * passageBlock K c x = if a = c then passageBlock K a x else 0)
    (c x : D) : passageBlock K c x = (passageBlock K c x)ᴴ * passageBlock K c x := by
  have hPB : P * passageBlock K c x = passageBlock K c x := by
    rw [← passageBlock_kron_one_mul, hl]
  have hg := passageBlock_gram_sum K P h1 x x
  simp only [↓reduceIte] at hg
  calc passageBlock K c x = P * passageBlock K c x := hPB.symm
    _ = ∑ a, (passageBlock K a x)ᴴ * (passageBlock K a x * passageBlock K c x) := by
        rw [← hg, Finset.sum_mul]; simp only [Matrix.mul_assoc]
    _ = (passageBlock K c x)ᴴ * passageBlock K c x := by
        simp only [hcol, mul_ite, Matrix.mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ c]; simp only [Finset.mem_univ, ↓reduceIte]

theorem passageBlock_herm_of_columns (P : Matrix Z Z ℂ) (K : Matrix (Z × D) (D × Z) ℂ)
    (h1 : Kᴴ * K = (1 : Matrix D D ℂ) ⊗ₖ P) (hl : (P ⊗ₖ (1 : Matrix D D ℂ)) * K = K)
    (hcol : ∀ x a c, passageBlock K a x * passageBlock K c x = if a = c then passageBlock K a x else 0)
    (c x : D) : (passageBlock K c x)ᴴ = passageBlock K c x := by
  rw [passageBlock_eq_gram_of_columns P K h1 hl hcol c x, conjTranspose_mul, conjTranspose_conjTranspose]

/-- **The rows sum to `Π`**, for a partial isometry whose columns are orthogonal idempotents. -/
theorem rows_of_columns (P : Matrix Z Z ℂ) (K : Matrix (Z × D) (D × Z) ℂ)
    (h1 : Kᴴ * K = (1 : Matrix D D ℂ) ⊗ₖ P) (h2 : K * Kᴴ = P ⊗ₖ (1 : Matrix D D ℂ))
    (hl : (P ⊗ₖ (1 : Matrix D D ℂ)) * K = K)
    (hcol : ∀ x a c, passageBlock K a x * passageBlock K c x = if a = c then passageBlock K a x else 0)
    (a : D) : ∑ x, passageBlock K a x = P := by
  have hc := passageBlock_cogram_sum K P h2 a a
  simp only [↓reduceIte] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [passageBlock_herm_of_columns P K h1 hl hcol a x]
  have := hcol x a a
  simp only [↓reduceIte] at this
  exact this.symm

/-- **Lemma 13.4 on a range, from the columns**: a partial isometry from `D ⊗ Π` onto `Π ⊗ D`, fixed by `Π` on
both sides, whose columns are orthogonal idempotents (it respects the coproduct of `D`) is a passage on the range
of `Π`. -/
theorem passageOnRange_of_copy (P : Matrix Z Z ℂ) (hPh : Pᴴ = P) (hPP : P * P = P) (K : Matrix (Z × D) (D × Z) ℂ)
    (h1 : Kᴴ * K = (1 : Matrix D D ℂ) ⊗ₖ P) (h2 : K * Kᴴ = P ⊗ₖ (1 : Matrix D D ℂ))
    (hr : K * ((1 : Matrix D D ℂ) ⊗ₖ P) = K) (hl : (P ⊗ₖ (1 : Matrix D D ℂ)) * K = K)
    (hcol : ∀ x a c, passageBlock K a x * passageBlock K c x = if a = c then passageBlock K a x else 0) :
    PassageOnRange P K :=
  passageOnRange_of_columns P hPh hPP K h1 h2 hr hl hcol (rows_of_columns P K h1 h2 hl hcol)

end Rows

section Pad

variable {Mt Ut Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]

theorem padTriple_apply (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (w : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (mm : Mt) (u : Ut) (h : Ht) (a x : Xo) (m₀ : Mt) (u₀ : Ut) (h₀ : Ht) :
    (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) w * padA4 (Ut := Ut) (Ht := Ht) φ)
        (((mm, u), h), a) (x, ((m₀, u₀), h₀)) =
      ∑ p', ∑ p, ψ (h, a) (p', h₀) * w (u, p') (p, u₀) * φ (mm, p) (x, m₀) := by
  simp only [padA2, padA3, padA4, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.coe_refl, Prod.map, id, Equiv.refl_apply,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem padCol_sum_seven {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    (F : A → B → C → E → E → E → E → ℂ) :
    (∑ m₁, ∑ u₁, ∑ h₁, ∑ q', ∑ q, ∑ p', ∑ p, F m₁ u₁ h₁ p' p q' q) =
      ∑ p', ∑ q', ∑ h₁, ∑ p, ∑ q, ∑ m₁, ∑ u₁, F m₁ u₁ h₁ p' p q' q := by
  let e : A × B × C × E × E × E × E ≃ E × E × C × E × E × A × B :=
    { toFun := fun t => (t.2.2.2.2.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2.2.2, t.2.2.2.2.1, t.1, t.2.1)
      invFun := fun s => (s.2.2.2.2.2.1, s.2.2.2.2.2.2, s.2.2.1, s.2.1, s.2.2.2.2.1, s.1, s.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc (∑ m₁, ∑ u₁, ∑ h₁, ∑ q', ∑ q, ∑ p', ∑ p, F m₁ u₁ h₁ p' p q' q)
      = ∑ t : A × B × C × E × E × E × E,
          F t.1 t.2.1 t.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 t.2.2.2.1 t.2.2.2.2.1 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ s : E × E × C × E × E × A × B,
          F s.2.2.2.2.2.1 s.2.2.2.2.2.2 s.2.2.1 s.1 s.2.2.2.1 s.2.1 s.2.2.2.2.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem padCol_sum_five {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (F : A → A → B → C → C → ℂ) :
    (∑ p', ∑ q', ∑ h₁, ∑ r, ∑ r', F p' q' h₁ r r') = ∑ r', ∑ r, ∑ p', ∑ q', ∑ h₁, F p' q' h₁ r r' := by
  let e : A × A × B × C × C ≃ C × C × A × A × B :=
    { toFun := fun t => (t.2.2.2.2, t.2.2.2.1, t.1, t.2.1, t.2.2.1)
      invFun := fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.2.1, t.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc (∑ p', ∑ q', ∑ h₁, ∑ r, ∑ r', F p' q' h₁ r r')
      = ∑ t : A × A × B × C × C, F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ t : C × C × A × A × B, F t.2.2.1 t.2.2.2.1 t.2.2.2.2 t.2.1 t.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem padCol_sum_three {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (F : A → B → C → ℂ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **The columns of a padding are orthogonal idempotents** when `φ`, `w` and `ψ` respect a coproduct `m` of the
middle wire and the copying of `D`. -/
theorem padTriple_columns (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (w : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (m : Matrix (Lt × Lt) Lt ℂ)
    (hφ : ∀ (x : Xo) (mm : Mt) (p q : Lt) (m₀ : Mt),
      ∑ m₁, φ (mm, p) (x, m₁) * φ (m₁, q) (x, m₀) = ∑ r, m (p, q) r * φ (mm, r) (x, m₀))
    (hw : ∀ (u : Ut) (p' q' r : Lt) (u₀ : Ut),
      ∑ p, ∑ q, (∑ u₁, w (u, p') (p, u₁) * w (u₁, q') (q, u₀)) * m (p, q) r = ∑ r', m (p', q') r' * w (u, r') (r, u₀))
    (hψ : ∀ (a c : Xo) (h h₀ : Ht) (r' : Lt),
      ∑ p', ∑ q', (∑ h₁, ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) * m (p', q') r' =
        if a = c then ψ (h, a) (r', h₀) else 0)
    (x a c : Xo) :
    passageBlock (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) w * padA4 (Ut := Ut) (Ht := Ht) φ) a x *
        passageBlock (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) w * padA4 (Ut := Ut) (Ht := Ht) φ) c x =
      if a = c then
        passageBlock (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) w * padA4 (Ut := Ut) (Ht := Ht) φ) a x
      else 0 := by
  have hK := padTriple_apply ψ w φ
  generalize padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) w * padA4 (Ut := Ut) (Ht := Ht) φ = K at hK ⊢
  ext ⟨⟨mm, u⟩, h⟩ ⟨⟨m₀, u₀⟩, h₀⟩
  have hite : ∀ (A : Matrix ((Mt × Ut) × Ht) ((Mt × Ut) × Ht) ℂ),
      (if a = c then A else 0) ((mm, u), h) ((m₀, u₀), h₀) = if a = c then A ((mm, u), h) ((m₀, u₀), h₀) else 0 :=
    fun A => by split_ifs <;> rfl
  rw [hite]
  simp only [Matrix.mul_apply, passageBlock, Fintype.sum_prod_type, hK]
  calc _ = ∑ m₁, ∑ u₁, ∑ h₁, ∑ q', ∑ q, ∑ p', ∑ p, (ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) *
          ((w (u, p') (p, u₁) * w (u₁, q') (q, u₀)) * (φ (mm, p) (x, m₁) * φ (m₁, q) (x, m₀))) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        iterate 7 (refine Finset.sum_congr rfl fun _ _ => ?_)
        ring
    _ = ∑ p', ∑ q', ∑ h₁, ∑ p, ∑ q, ∑ m₁, ∑ u₁, (ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) *
          ((w (u, p') (p, u₁) * w (u₁, q') (q, u₀)) * (φ (mm, p) (x, m₁) * φ (m₁, q) (x, m₀))) := padCol_sum_seven _
    _ = ∑ p', ∑ q', ∑ h₁, (ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) *
          ∑ p, ∑ q, (∑ u₁, w (u, p') (p, u₁) * w (u₁, q') (q, u₀)) * (∑ m₁, φ (mm, p) (x, m₁) * φ (m₁, q) (x, m₀)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ p', ∑ q', ∑ h₁, (ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) *
          ∑ p, ∑ q, (∑ u₁, w (u, p') (p, u₁) * w (u₁, q') (q, u₀)) * (∑ r, m (p, q) r * φ (mm, r) (x, m₀)) := by
        simp only [hφ]
    _ = ∑ p', ∑ q', ∑ h₁, (ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) *
          ∑ r, (∑ p, ∑ q, (∑ u₁, w (u, p') (p, u₁) * w (u₁, q') (q, u₀)) * m (p, q) r) * φ (mm, r) (x, m₀) := by
        refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun h₁ _ => ?_
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [padCol_sum_three]
        iterate 4 (refine Finset.sum_congr rfl fun _ _ => ?_)
        ring
    _ = ∑ p', ∑ q', ∑ h₁, (ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) *
          ∑ r, (∑ r', m (p', q') r' * w (u, r') (r, u₀)) * φ (mm, r) (x, m₀) := by
        simp only [hw]
    _ = ∑ r', ∑ r, (∑ p', ∑ q', (∑ h₁, ψ (h, a) (p', h₁) * ψ (h₁, c) (q', h₀)) * m (p', q') r') *
          (w (u, r') (r, u₀) * φ (mm, r) (x, m₀)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [padCol_sum_five]
        iterate 5 (refine Finset.sum_congr rfl fun _ _ => ?_)
        ring
    _ = ∑ r', ∑ r, (if a = c then ψ (h, a) (r', h₀) else 0) * (w (u, r') (r, u₀) * φ (mm, r) (x, m₀)) := by
        simp only [hψ]
    _ = _ := by
        split_ifs with hac
        · simp only [mul_assoc]
        · simp only [zero_mul, Finset.sum_const_zero]
end Pad

end SymPlGH.Paper.Section15Steps
