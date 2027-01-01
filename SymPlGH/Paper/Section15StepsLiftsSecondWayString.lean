module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayJuxt
public import SymPlGH.Paper.Section15StepsLiftsSecondWayProj
public import SymPlGH.Paper.Section15StepsStringPassagesProofHerm
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyStrings
public import SymPlGH.Paper.Section15StepsLiftsInverseRange

/-!
# Section 15.11, Lemma 15.48 ((10d)): the second way through `Z` for an object of grade zero

For an object `X` of grade zero lifted at the place `c`, and a lift `Y^♮` with (L1), the passage of `X` through
`Z = M ⊗_𝒩 Y^♮ ⊗_𝒩 H` made of the passages `c^Z_D` of its letters (the second way), compressed to `X`, is the
padding of `c_{Y,X}^* = c_{Y,X}^{-1}`: `c^{(2)}_{X,Z} = (c_{Y,X}^{-1})^+`. The realisation of `X` is the product of
those of its letters, restricted (Lemma 15.46), a dual letter being turned into a letter by the cups of the fine
classes; the lift of `Y` passes the realised projections (15.relrule).

* `dualLetterFwd`, `dualLetterBack`, `dualLetter_comp`, `dualId`, `fineMap_dualLetter`: the identity of the
  coordinates of a letter and its dual is a map of `𝔉₁`; `dualLetter_lift`: its lift `θ` is unitary.
* `pad3_conj_iso`, `encoding_conj_iso`, `dualId_phi`, `dualId_encoding`, `dualId_realisation`,
  `dualLetter_secondPassRaw`: the dual letter passes `Z` as the letter.
* `stringSecondPass`, `letterSecondPass`, `stringSecondPass_letter`, `stringSecondPass_eq`: the multiplicativity,
  `K_L = c_L` for every nonempty string `L`; `stringSecondPass_nil`, `stringSecondPass_cut`: `K_L = c_L (1 ⊗ Π_Z)`.
* `pad3_iso_range`, `conj_object_entry`, `pad3_outer`, `secondPassRaw_range`: the restriction to a range.
* `secondWay_object`: the statement above.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ut Ht L L' X : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Ht] [DecidableEq Ht] [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] [Fintype X] [DecidableEq X]

/-- **The padding does not see an isometric change of the lift**: for `θ^* θ = 1`, the padding of
`(1 ⊗ θ) Y (θ^* ⊗ 1)` by `ψ (θ^* ⊗ 1)` and `(1 ⊗ θ) φ` is the padding of `Y` by `ψ` and `φ`. -/
theorem pad3_conj_iso (ψ : Matrix (Ht × X) (L × Ht) ℂ) (Y : Matrix (Ut × L) (L × Ut) ℂ) (φ : Matrix (Mt × L) (X × Mt) ℂ)
    (θ : Matrix L' L ℂ) (hθ : θᴴ * θ = 1) :
    padA2 (Mt := Mt) (Ut := Ut) (ψ * (θᴴ ⊗ₖ (1 : Matrix Ht Ht ℂ))) *
        padA3 (Mt := Mt) (Ht := Ht) (((1 : Matrix Ut Ut ℂ) ⊗ₖ θ) * Y * (θᴴ ⊗ₖ (1 : Matrix Ut Ut ℂ))) *
        padA4 (Ut := Ut) (Ht := Ht) (((1 : Matrix Mt Mt ℂ) ⊗ₖ θ) * φ) =
      padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ := by
  ext ⟨⟨⟨m, u⟩, h⟩, a⟩ ⟨b, ⟨⟨m', u'⟩, h'⟩⟩
  rw [pad3_entry, pad3_entry]
  have eψ : ∀ l', (ψ * (θᴴ ⊗ₖ (1 : Matrix Ht Ht ℂ))) (h, a) (l', h') = ∑ k, ψ (h, a) (k, h') * θᴴ k l' := by
    intro l'
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have eY : ∀ l' l, (((1 : Matrix Ut Ut ℂ) ⊗ₖ θ) * Y * (θᴴ ⊗ₖ (1 : Matrix Ut Ut ℂ))) (u, l') (l, u') =
      ∑ k₂, ∑ k₁, θᴴ k₂ l * Y (u, k₁) (k₂, u') * star (θᴴ k₁ l') := by
    intro l' l
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      ite_mul, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.conjTranspose_apply, star_star, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eφ : ∀ l, (((1 : Matrix Mt Mt ℂ) ⊗ₖ θ) * φ) (m, l) (b, m') = ∑ k₃, star (θᴴ k₃ l) * φ (m, k₃) (b, m') := by
    intro l
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.conjTranspose_apply, star_star, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [eψ, eY, eφ]
  rw [contract_unitary (fun k => ψ (h, a) (k, h')) (fun k₂ k₁ => Y (u, k₁) (k₂, u')) (fun k₃ => φ (m, k₃) (b, m')) θᴴ]
  rw [Matrix.conjTranspose_conjTranspose, hθ, Finset.sum_comm]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- An encoding `(1_H ⊗ φ^*)(Ω ⊗ 1)` read through an isometry `θ` of the lift, for `φ' = (1 ⊗ θ) φ`. -/
theorem encoding_conj_iso {Hh Mm W Ld Lw : Type} [Fintype Hh] [Fintype Mm] [DecidableEq Mm] [Fintype W]
    [Fintype Ld] [DecidableEq Ld] [Fintype Lw] [DecidableEq Lw] (Ω : Hh × Mm → ℂ)
    (φd : Matrix (Mm × Ld) (W × Mm) ℂ) (φw : Matrix (Mm × Lw) (W × Mm) ℂ) (θ : Matrix Ld Lw ℂ) (hθ : θᴴ * θ = 1)
    (hφ : φd = ((1 : Matrix Mm Mm ℂ) ⊗ₖ θ) * φw) :
    (Matrix.of fun (a : Hh × (W × Mm)) (x : Ld) => ∑ m, Ω (a.1, m) * star (φd (m, x) (a.2.1, a.2.2))) * θ =
      Matrix.of fun (a : Hh × (W × Mm)) (x : Lw) => ∑ m, Ω (a.1, m) * star (φw (m, x) (a.2.1, a.2.2)) := by
  subst hφ
  ext ⟨h, w, m⟩ x
  have hθe : ∀ x₀, ∑ xb, star (θ xb x₀) * θ xb x = if x₀ = x then 1 else 0 := by
    intro x₀
    have := congrFun (congrFun hθ x₀) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have e : ∀ m₁ (xb : Ld), (((1 : Matrix Mm Mm ℂ) ⊗ₖ θ) * φw) (m₁, xb) (w, m) =
      ∑ x₀, θ xb x₀ * φw (m₁, x₀) (w, m) := by
    intro m₁ xb
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, e, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.sum_comm]
  have : ∀ x₀, ∑ xb, Ω (h, m₁) * (star (θ xb x₀) * star (φw (m₁, x₀) (w, m))) * θ xb x =
      Ω (h, m₁) * star (φw (m₁, x₀) (w, m)) * ∑ xb, star (θ xb x₀) * θ xb x := by
    intro x₀
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, hθe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The padding through a range of the lift**: for an isometry `i` (`i^* i = 1`) with
`(1 ⊗ i i^*) Y = Y (i i^* ⊗ 1)` and `(1 ⊗ i i^*) φ = φ`, the padding by `ψ (i ⊗ 1)` and `(1 ⊗ i^*) φ` of
`(1 ⊗ i^*) Y (i ⊗ 1)` is the padding of `Y`. -/
theorem pad3_iso_range {Mt Ut Ht LW LX X : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
    [Fintype Ht] [DecidableEq Ht] [Fintype LW] [DecidableEq LW] [Fintype LX] [DecidableEq LX] [Fintype X]
    [DecidableEq X] (ψ : Matrix (Ht × X) (LW × Ht) ℂ) (Y : Matrix (Ut × LW) (LW × Ut) ℂ)
    (φ : Matrix (Mt × LW) (X × Mt) ℂ) (i : Matrix LW LX ℂ) (hi : iᴴ * i = 1)
    (hcomm : ((1 : Matrix Ut Ut ℂ) ⊗ₖ (i * iᴴ)) * Y = Y * ((i * iᴴ) ⊗ₖ (1 : Matrix Ut Ut ℂ)))
    (hφ : ((1 : Matrix Mt Mt ℂ) ⊗ₖ (i * iᴴ)) * φ = φ) :
    padA2 (Mt := Mt) (Ut := Ut) (ψ * (i ⊗ₖ (1 : Matrix Ht Ht ℂ))) *
        padA3 (Mt := Mt) (Ht := Ht) (((1 : Matrix Ut Ut ℂ) ⊗ₖ iᴴ) * Y * (i ⊗ₖ (1 : Matrix Ut Ut ℂ))) *
        padA4 (Ut := Ut) (Ht := Ht) (((1 : Matrix Mt Mt ℂ) ⊗ₖ iᴴ) * φ) =
      padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ := by
  have hππ : (i * iᴴ) * (i * iᴴ) = i * iᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc iᴴ, hi, Matrix.one_mul]
  ext ⟨⟨⟨m, u⟩, h⟩, a⟩ ⟨b, ⟨⟨m', u'⟩, h'⟩⟩
  rw [pad3_entry, pad3_entry]
  have eψ : ∀ l', (ψ * (i ⊗ₖ (1 : Matrix Ht Ht ℂ))) (h, a) (l', h') = ∑ k, ψ (h, a) (k, h') * i k l' := by
    intro l'
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have eY : ∀ l' l, (((1 : Matrix Ut Ut ℂ) ⊗ₖ iᴴ) * Y * (i ⊗ₖ (1 : Matrix Ut Ut ℂ))) (u, l') (l, u') =
      ∑ k₂, ∑ k₁, i k₂ l * Y (u, k₁) (k₂, u') * star (i k₁ l') := by
    intro l' l
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      ite_mul, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eφ : ∀ l, (((1 : Matrix Mt Mt ℂ) ⊗ₖ iᴴ) * φ) (m, l) (b, m') = ∑ k₃, star (i k₃ l) * φ (m, k₃) (b, m') := by
    intro l
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.conjTranspose_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [eψ, eY, eφ]
  rw [contract_unitary (fun k => ψ (h, a) (k, h')) (fun k₂ k₁ => Y (u, k₁) (k₂, u')) (fun k₃ => φ (m, k₃) (b, m')) i]
  -- the entries of the commutation and of the absorption
  have ec : ∀ p k₂, ∑ q', (i * iᴴ) p q' * Y (u, q') (k₂, u') = ∑ k₄, Y (u, p) (k₄, u') * (i * iᴴ) k₄ k₂ := by
    intro p k₂
    have := congrFun (congrFun hcomm (u, p)) (k₂, u')
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at this
    exact this
  have ea : ∀ k₄, ∑ p₂, (i * iᴴ) k₄ p₂ * φ (m, p₂) (b, m') = φ (m, k₄) (b, m') := by
    intro k₄
    have := congrFun (congrFun hφ (m, k₄)) (b, m')
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at this
    exact this
  have eππ : ∀ k₄ p₂, ∑ q, (i * iᴴ) k₄ q * (i * iᴴ) q p₂ = (i * iᴴ) k₄ p₂ := by
    intro k₄ p₂
    have := congrFun (congrFun hππ k₄) p₂
    rw [Matrix.mul_apply] at this
    exact this
  calc ∑ q, ∑ q', (∑ p, ψ (h, a) (p, h') * (i * iᴴ) p q') * Y (u, q') (q, u') *
        (∑ p₂, (i * iᴴ) q p₂ * φ (m, p₂) (b, m'))
      = ∑ q, (∑ p, ψ (h, a) (p, h') * ∑ q', (i * iᴴ) p q' * Y (u, q') (q, u')) *
          (∑ p₂, (i * iᴴ) q p₂ * φ (m, p₂) (b, m')) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ p, ∑ k₄, ψ (h, a) (p, h') * Y (u, p) (k₄, u') *
          ∑ q, (i * iᴴ) k₄ q * ∑ p₂, (i * iᴴ) q p₂ * φ (m, p₂) (b, m') := by
        simp only [ec]
        calc ∑ q, (∑ p, ψ (h, a) (p, h') * ∑ k₄, Y (u, p) (k₄, u') * (i * iᴴ) k₄ q) *
              (∑ p₂, (i * iᴴ) q p₂ * φ (m, p₂) (b, m'))
            = ∑ q, ∑ p, ∑ k₄, ψ (h, a) (p, h') * Y (u, p) (k₄, u') *
                ((i * iᴴ) k₄ q * ∑ p₂, (i * iᴴ) q p₂ * φ (m, p₂) (b, m')) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              have hd : ∀ (α γ : ℂ) (f : LW → ℂ), (α * ∑ k, f k) * γ = ∑ k, α * f k * γ := by
                intro α γ f
                rw [Finset.mul_sum, Finset.sum_mul]
              rw [hd]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ p, ∑ q, ∑ k₄, ψ (h, a) (p, h') * Y (u, p) (k₄, u') *
                ((i * iᴴ) k₄ q * ∑ p₂, (i * iᴴ) q p₂ * φ (m, p₂) (b, m')) := Finset.sum_comm
          _ = ∑ p, ∑ k₄, ∑ q, ψ (h, a) (p, h') * Y (u, p) (k₄, u') *
                ((i * iᴴ) k₄ q * ∑ p₂, (i * iᴴ) q p₂ * φ (m, p₂) (b, m')) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k₄ _ => ?_
              rw [Finset.mul_sum]
    _ = ∑ p, ∑ k₄, ψ (h, a) (p, h') * Y (u, p) (k₄, u') * φ (m, k₄) (b, m') := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k₄ _ => ?_
        congr 1
        rw [← ea k₄]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [← eππ k₄ p₂, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

theorem conj_object_entry {Zt XW XX : Type} [Fintype Zt] [DecidableEq Zt] [Fintype XW] [DecidableEq XW]
    [Fintype XX] [DecidableEq XX] (K : Matrix (Zt × XW) (XW × Zt) ℂ) (j : Matrix XW XX ℂ) (z : Zt) (a : XX)
    (b : XX) (z' : Zt) :
    (((1 : Matrix Zt Zt ℂ) ⊗ₖ jᴴ) * K * (j ⊗ₖ (1 : Matrix Zt Zt ℂ))) (z, a) (b, z') =
      ∑ x, ∑ x', jᴴ a x * K (z, x) (x', z') * j x' b := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, mul_ite, mul_one, mul_zero, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The padding compressed on the object**: `j` acts on the object only. -/
theorem pad3_outer {Mt Ut Ht L XW XX : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
    [Fintype Ht] [DecidableEq Ht] [Fintype L] [DecidableEq L] [Fintype XW] [DecidableEq XW] [Fintype XX]
    [DecidableEq XX] (ψ : Matrix (Ht × XW) (L × Ht) ℂ) (Y : Matrix (Ut × L) (L × Ut) ℂ)
    (φ : Matrix (Mt × L) (XW × Mt) ℂ) (j : Matrix XW XX ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) (((1 : Matrix Ht Ht ℂ) ⊗ₖ jᴴ) * ψ) * padA3 (Mt := Mt) (Ht := Ht) Y *
        padA4 (Ut := Ut) (Ht := Ht) (φ * (j ⊗ₖ (1 : Matrix Mt Mt ℂ))) =
      ((1 : Matrix (((Mt × Ut) × Ht)) ((Mt × Ut) × Ht) ℂ) ⊗ₖ jᴴ) *
        (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ) *
        (j ⊗ₖ (1 : Matrix (((Mt × Ut) × Ht)) ((Mt × Ut) × Ht) ℂ)) := by
  ext ⟨⟨⟨m, u⟩, h⟩, a⟩ ⟨b, ⟨⟨m', u'⟩, h'⟩⟩
  rw [pad3_entry, conj_object_entry]
  simp only [pad3_entry]
  have eψ : ∀ l', (((1 : Matrix Ht Ht ℂ) ⊗ₖ jᴴ) * ψ) (h, a) (l', h') = ∑ x, jᴴ a x * ψ (h, x) (l', h') := by
    intro l'
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  have eφ : ∀ l, (φ * (j ⊗ₖ (1 : Matrix Mt Mt ℂ))) (m, l) (b, m') = ∑ x', φ (m, l) (x', m') * j x' b := by
    intro l
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [eψ, eφ, Finset.mul_sum, Finset.sum_mul]
  calc ∑ l', ∑ l, ∑ x', ∑ x, jᴴ a x * ψ (h, x) (l', h') * Y (u, l') (l, u') * (φ (m, l) (x', m') * j x' b)
      = ∑ x, ∑ x', ∑ l', ∑ l, jᴴ a x * ψ (h, x) (l', h') * Y (u, l') (l, u') * (φ (m, l) (x', m') * j x' b) := by
        rw [sum_four_rev]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

variable (d) in
/-- The cup of the dual and the letter, beside the letter: `D → D̄ D D`. -/
def dualLetterFwd (b : Bool) : Matrix (stringWire d [(b, true), (b, false), (b, false)]) (stringWire d [(b, false)]) ℂ :=
  (strCup d b true ⊗ₖ (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)).submatrix
    (stringAppendEquiv d [(b, true), (b, false)] [(b, false)]) (stringAppendEquiv d [] [(b, false)])

variable (d) in
/-- The product of the two letters, closed by the adjoint of the unit, beside the dual: `D̄ D D → D̄`. -/
def dualLetterBack (b : Bool) : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true), (b, false), (b, false)]) ℂ :=
  ((1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ) ⊗ₖ ((strUnit d b)ᴴ * strMul d b)).submatrix
    (stringAppendEquiv d [(b, true)] []) (stringAppendEquiv d [(b, true)] [(b, false), (b, false)])

variable (d) in
/-- The coordinates of a string of three letters of one side. -/
def threeLetters (b b₁ b₂ : Bool) : fineWire d b × fineWire d b × fineWire d b ≃
    stringWire d [(b, b₁), (b, b₂), (b, false)] where
  toFun p := ((p.1, (p.2.1, (p.2.2, ()))) : stringWire d [(b, b₁), (b, b₂), (b, false)])
  invFun z := ((stringWireCons d _ _ z).1, (stringWireCons d _ _ (stringWireCons d _ _ z).2).1,
    (stringWireCons d _ _ (stringWireCons d _ _ (stringWireCons d _ _ z).2).2).1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (d) in
/-- The coordinates of a string of two letters of one side. -/
def twoLetters (b : Bool) : fineWire d b × fineWire d b ≃ stringWire d [(b, false), (b, false)] where
  toFun p := ((p.1, (p.2, ())) : stringWire d [(b, false), (b, false)])
  invFun z := ((stringWireCons d _ _ z).1, (stringWireCons d _ _ (stringWireCons d _ _ z).2).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dualLetterFwd_apply (b : Bool) (a c e : fineWire d b) (y : stringWire d [(b, false)]) :
    dualLetterFwd d b (threeLetters d b true false (a, c, e)) y =
      (if a = c then 1 else 0) * (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)
        ((stringWireCons d (b, false) []).symm (e, default)) y := rfl

theorem unitMul_apply (b : Bool) (o : stringWire d []) (c e : fineWire d b) :
    ((strUnit d b)ᴴ * strMul d b) o (twoLetters d b (c, e)) = if c = e then 1 else 0 := by
  rw [Matrix.mul_apply, ← (letterEquiv (d := d) b).symm.sum_comp]
  have k : ∀ z : fineWire d b, (strUnit d b)ᴴ o ((letterEquiv (d := d) b).symm z) *
      strMul d b ((letterEquiv (d := d) b).symm z) (twoLetters d b (c, e)) = if z = c ∧ z = e then 1 else 0 := by
    intro z
    show star (1 : ℂ) * (if z = c ∧ z = e then (1 : ℂ) else 0) = _
    rw [star_one, one_mul]
  simp only [k]
  by_cases h : c = e
  · subst h
    simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun z _ => if_neg fun (hz : z = c ∧ z = e) => h (hz.1 ▸ hz.2)

theorem dualLetterBack_apply (b : Bool) (x : stringWire d [(b, true)]) (a c e : fineWire d b) :
    dualLetterBack d b x (threeLetters d b true false (a, c, e)) =
      (1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ) x
          ((stringWireCons d (b, true) []).symm (a, default)) * (if c = e then 1 else 0) := by
  rw [← unitMul_apply b ()]
  rfl

theorem one_letter_apply (l : FineLetter) (a c : fineWire d l.1) :
    (1 : Matrix (stringWire d [l]) (stringWire d [l]) ℂ) ((stringWireCons d l []).symm (a, default))
        ((stringWireCons d l []).symm (c, default)) = if a = c then 1 else 0 := by
  simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true]

/-- **A letter is turned into its dual by the cups of the fine classes**: the composite is the identity of the
coordinates. -/
theorem dualLetter_comp (b : Bool) :
    dualLetterBack d b * dualLetterFwd d b = (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) := by
  ext x y
  rw [Matrix.mul_apply, ← (threeLetters d b true false).sum_comp]
  have hx : x = (stringWireCons d (b, true) []).symm ((stringWireCons d _ _ x).1, default) := rfl
  have hy : y = (stringWireCons d (b, false) []).symm ((stringWireCons d _ _ y).1, default) := rfl
  simp only [Fintype.sum_prod_type, dualLetterBack_apply, dualLetterFwd_apply]
  rw [hx, hy]
  simp only [one_letter_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact (one_letter_apply (b, false) _ _).symm

variable (d) in
/-- The identity of the coordinates of a letter and of its dual. -/
def dualId (b : Bool) : Matrix (stringWire d [(b, true)]) (stringWire d [(b, false)]) ℂ :=
  (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)

/-- **The identity of the coordinates of a letter and its dual is a map of `𝔉₁`**: the letter is turned into its
dual by the cup of the dual and the letter, the product of the letters and the adjoint of the unit. -/
theorem fineMap_dualLetter
    (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)) (b : Bool) :
    FineMap M d sort pc FP [(b, false)] [(b, true)] (dualId d b) := by
  have h1 : FineMap M d sort pc FP ([] ++ [(b, false)]) ([(b, true), (b, false)] ++ [(b, false)]) (dualLetterFwd d b) :=
    FineMap.juxt (FineMap.cup b true) (FineMap.id [(b, false)])
  have h2 : FineMap M d sort pc FP ([(b, true)] ++ [(b, false), (b, false)]) ([(b, true)] ++ []) (dualLetterBack d b) :=
    FineMap.juxt (FineMap.id [(b, true)]) (FineMap.comp (FineMap.mul b) (FineMap.adjoint (FineMap.unit b)))
  have h3 := FineMap.comp h1 h2
  rw [dualLetter_comp] at h3
  exact h3

/-- The identity of a lift lifts the identity. -/
theorem isLiftOf_one_lift {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) : IsLiftOf Y Y 1 1 := by
  refine ⟨fun η => ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩, ?_, ?_⟩ <;>
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **The lift of the identity of the coordinates of a letter and its dual is unitary.** -/
theorem dualLetter_lift
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L)
    (hunique : ∀ L L' f, FineMap M d sort pc FP L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl)
    (hadj : ∀ L L' f fl, FineMap M d sort pc FP L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      IsLiftOf (Ys L') (Ys L) fᴴ flᴴ)
    (hcomp : ∀ L L' L'' f g fl gl, FineMap M d sort pc FP L L' f → FineMap M d sort pc FP L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl))
    (b : Bool) :
    ∃ θ, IsLiftOf (Ys [(b, false)]) (Ys [(b, true)]) (dualId d b) θ ∧ θᴴ * θ = 1 ∧ θ * θᴴ = 1 := by
  have hf := fineMap_dualLetter FP b
  obtain ⟨θ, hθ, -⟩ := hunique _ _ _ hf
  have hθa := hadj _ _ _ _ hf hθ
  have hfa : FineMap M d sort pc FP [(b, true)] [(b, false)] (dualId d b)ᴴ := FineMap.adjoint hf
  have k1 := hcomp _ _ _ _ _ _ _ hf hfa hθ hθa
  have k2 := hcomp _ _ _ _ _ _ _ hfa hf hθa hθ
  have e1 : (dualId d b)ᴴ * dualId d b = (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) :=
    show (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)ᴴ *
      (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) = 1 by simp
  have e2 : dualId d b * (dualId d b)ᴴ = (1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ) :=
    show (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) *
      (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)ᴴ = 1 by simp
  rw [e1] at k1
  rw [e2] at k2
  obtain ⟨_, -, hu1⟩ := hunique _ _ _ (FineMap.id [(b, false)])
  obtain ⟨_, -, hu2⟩ := hunique _ _ _ (FineMap.id [(b, true)])
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [hu1 _ k1, ← hu1 _ (isLiftOf_one_lift _)]
  · rw [hu2 _ k2, ← hu2 _ (isLiftOf_one_lift _)]

/-- **The dual letter passes `Z` as the letter**: for the lift `θ` of the identity of the coordinates of the letter
and its dual, unitary, and realisations with `ρ̄ θ = ρ`, the padding of the passage of `Y^♮` through the dual
letter is that through the letter. -/
theorem dualLetter_secondPassRaw {pc' : G → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (Pd : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, true)])
    (θ : Matrix Pd.Λ.L Pw.Λ.L ℂ) (hθ : IsLiftOf Pw Pd (dualId d b) θ) (hθ₁ : θᴴ * θ = 1) (hθ₂ : θ * θᴴ = 1)
    (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (ρd : Matrix (G × strType q (realPow 1)) Pd.Λ.L ℂ)
    (hρ : ρd * θ = ρ) (ν : ℝ) :
    secondPassRaw Pd.Λ (liftCross Y Pd 1 ρd ν) = secondPassRaw Pw.Λ (liftCross Y Pw 1 ρ ν) := by
  have hφ : Pd.Λ.φ = ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ θ) * Pw.Λ.φ := by
    refine Eq.trans ?_ hθ.2.1
    show Pd.Λ.φ = Pd.Λ.φ * ((1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ) ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
  have hψd : Pd.Λ.ψ * (θ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) = Pw.Λ.ψ := by
    refine hθ.2.2.trans ?_
    show ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)) * Pw.Λ.ψ = Pw.Λ.ψ
    rw [Matrix.one_kronecker_one, Matrix.one_mul]
  have hψ : Pd.Λ.ψ = Pw.Λ.ψ * (θᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
    calc Pd.Λ.ψ = Pd.Λ.ψ * ((θ * θᴴ) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
          rw [hθ₂, Matrix.one_kronecker_one, Matrix.mul_one]
      _ = _ := by
          rw [← Matrix.one_mul (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ),
            Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hψd, Matrix.one_mul]
          rfl
  have hρd : ρd = ρ * θᴴ := by rw [← hρ, Matrix.mul_assoc, hθ₂, Matrix.mul_one]
  have hu : liftCross Y Pd 1 ρd ν = (θ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * liftCross Y Pw 1 ρ ν *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ θᴴ) := by
    unfold liftCross
    rw [hρd, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.one_mul (1 : Matrix Y.Λ.L Y.Λ.L ℂ), Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  unfold secondPassRaw
  rw [hu, hφ, hψ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  exact pad3_conj_iso _ _ _ θ hθ₁

/-- The paddings of a lift of the dual letter, read through the lift `θ` of the identity of the coordinates. -/
theorem dualId_phi {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (b : Bool) (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (Pd : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, true)])
    (θ : Matrix Pd.Λ.L Pw.Λ.L ℂ) (hθ : IsLiftOf Pw Pd (dualId d b) θ) :
    Pd.Λ.φ = ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ θ) * Pw.Λ.φ := by
  refine Eq.trans ?_ hθ.2.1
  show Pd.Λ.φ = Pd.Λ.φ * ((1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ) ⊗ₖ
    (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))
  rw [Matrix.one_kronecker_one, Matrix.mul_one]

/-- **The encoding of the dual letter after `θ` is the encoding of the letter.** -/
theorem dualId_encoding {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (b : Bool) (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (Pd : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, true)])
    (θ : Matrix Pd.Λ.L Pw.Λ.L ℂ) (hθ : IsLiftOf Pw Pd (dualId d b) θ) (hθ₁ : θᴴ * θ = 1) :
    liftEncoding Pd * θ = liftEncoding Pw := by
  exact encoding_conj_iso (capVec M sort pc) Pd.Λ.φ
    (Pw.Λ.φ : Matrix ((G × strType q [true]) × Pw.Λ.L) (stringWire d [(b, true)] × (G × strType q [true])) ℂ) θ hθ₁
    (dualId_phi b Pw Pd θ hθ)

variable (d) in
/-- **The padding of the passage of `Y^♮` through the realised lift of a string** `L`:
`(1 ⊗ 1 ⊗ ψ_L)(1 ⊗ c_{Y,L}^* ⊗ 1)(φ_L ⊗ 1 ⊗ 1)`, the realisation read out of the string. -/
def stringSecondPass {pc' : G → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L)
    (J : Readout M d sort) (ν : List FineLetter → ℝ) (L : List FineLetter) :=
  secondPassRaw (Ys L).Λ (liftCross Y (Ys L) (wordLen L) (realOfString J (Ys L)) (ν L))

/-- **The second way for the two fine wires**: `c^Z_D`, the padding of `u_{Y,P}^*` for the lift `P` of the letter. -/
def letterSecondPass {pc' : G → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L)
    (J : Readout M d sort) (ν : List FineLetter → ℝ) (b : Bool) :=
  secondPassZ Y b (Ys [(b, false)]) (realOfString J (Ys [(b, false)])) (ν [(b, false)])

/-- The realisation of the dual letter, after `θ`, is that of the letter. -/
theorem dualId_realisation {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν) (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [(b, false)])
    (Pd : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [(b, true)])
    (θ : Matrix Pd.Λ.L Pw.Λ.L ℂ) (hθ : IsLiftOf Pw Pd (dualId d b) θ) (hθ₁ : θᴴ * θ = 1) :
    realOfString J Pd * θ = realOfString J Pw := by
  unfold realOfString
  rw [Matrix.mul_assoc, dualId_encoding b Pw Pd θ hθ hθ₁]
  exact congrArg (fun (Jm : Matrix (G × strType q (realPow 1))
    ((G × strType q [false]) × (stringWire d [(b, false)] × (G × strType q [true]))) ℂ) => Jm * liftEncoding Pw)
    (hJ.2 b).1

/-- **One letter in the second way**: the padding of the passage through the lift of a letter, or of a dual
letter, is the passage `c^Z_D` of the letter (`letterPass`, a dual letter passing by the mate, which is the letter
itself, the entries being Hermitian). -/
theorem stringSecondPass_letter {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν) {pc' : G → ℂ} {Yo : Type}
    [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (hunique : ∀ L L' f, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl)
    (hadj : ∀ L L' f fl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      IsLiftOf (Ys L') (Ys L) fᴴ flᴴ)
    (hcomp : ∀ L L' L'' f g fl gl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f →
      FineMap M d sort pc (fun T => FPc (padded T)) L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl))
    (hherm : ∀ b a a', (passageBlock (letterSecondPass Y Ys J ν b) a a')ᴴ =
      passageBlock (letterSecondPass Y Ys J ν b) a a')
    (l : FineLetter) (z : ((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) (a a' : fineWire d l.1)
    (z'' : ((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) :
    stringSecondPass d Y Ys J ν [l] (z, (stringWireCons d l []).symm (a, default))
        ((stringWireCons d l []).symm (a', default), z'') =
      letterPass d (letterSecondPass Y Ys J ν) l (z, a) (a', z'') := by
  obtain ⟨b, dl⟩ := l
  have hfalse : ∀ (a a' : fineWire d b), stringSecondPass d Y Ys J ν [(b, false)]
      (z, (stringWireCons d (b, false) []).symm (a, default)) ((stringWireCons d (b, false) []).symm (a', default), z'') =
      letterSecondPass Y Ys J ν b (z, a) (a', z'') := fun a a' => rfl
  cases dl
  · exact hfalse a a'
  · obtain ⟨θ, hθ, h₁, h₂⟩ := dualLetter_lift Ys hunique hadj hcomp b
    have hK : stringSecondPass d Y Ys J ν [(b, true)] = stringSecondPass d Y Ys J ν [(b, false)] := by
      unfold stringSecondPass
      rw [show ν [(b, true)] = ν [(b, false)] from (hJ.2 b).2]
      exact dualLetter_secondPassRaw Y b (Ys _) (Ys _) θ hθ h₁ h₂ _ _ (dualId_realisation hJ b _ _ θ hθ h₁) _
    have hd : letterPass d (letterSecondPass Y Ys J ν) (b, true) = letterSecondPass Y Ys J ν b := by
      show letterPassDual (letterSecondPass Y Ys J ν b) = letterSecondPass Y Ys J ν b
      exact letterPassDual_eq_self fun a a' => hherm b a a'
    rw [hd]
    exact (congrFun (congrFun hK _) _).trans (hfalse a a')

/-- **The second way through a string of letters** (Lemma 15.48, the multiplicativity): for every nonempty string
`L`, the padding of the passage of `Y^♮` through the realised lift of `L` is the passage of `L` through `Z` made of
the passages `c^Z_D` of its letters. -/
theorem stringSecondPass_eq (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν) {pc' : G → ℂ} {Yo : Type}
    [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1 Y)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (hprod : ∀ L L', ∃ U, IsProductLift (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U)
    (hunique : ∀ L L' f, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl)
    (hadj : ∀ L L' f fl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      IsLiftOf (Ys L') (Ys L) fᴴ flᴴ)
    (hcomp : ∀ L L' L'' f g fl gl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f →
      FineMap M d sort pc (fun T => FPc (padded T)) L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl))
    (hherm : ∀ b a a', (passageBlock (letterSecondPass Y Ys J ν b) a a')ᴴ =
      passageBlock (letterSecondPass Y Ys J ν b) a a') :
    ∀ (l : FineLetter) (W : List FineLetter),
      stringSecondPass d Y Ys J ν (l :: W) = stringPass d (letterSecondPass Y Ys J ν) (l :: W) := by
  have hlet := stringSecondPass_letter hJ Y Ys hunique hadj hcomp hherm
  intro l W
  induction W generalizing l with
  | nil =>
    ext ⟨z, x⟩ ⟨x', z'⟩
    show _ = ∑ z'', letterPass d (letterSecondPass Y Ys J ν) l (z, (stringWireCons d l [] x).1)
        ((stringWireCons d l [] x').1, z'') * (if z'' = z' then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hlet l z _ _ z'
  | cons l' W ih =>
    obtain ⟨U, hU⟩ := hprod [l] (l' :: W)
    have hc := liftCross_append hpc hJ Y hL1 (Ys [l]) (Ys (l' :: W)) (Ys ([l] ++ (l' :: W))) U hU
    have hs := secondPassRaw_append hpc (Ys [l]) (Ys (l' :: W)) (Ys ([l] ++ (l' :: W)))
      (stringAppendEquiv d [l] (l' :: W)) (stringJuxt d [l] (l' :: W)) (fun r x => rfl) U hU
      (liftCross Y (Ys [l]) (wordLen [l]) (realOfString J (Ys [l])) (ν [l]))
      (liftCross Y (Ys (l' :: W)) (wordLen (l' :: W)) (realOfString J (Ys (l' :: W))) (ν (l' :: W)))
    rw [← hc] at hs
    ext ⟨z, x⟩ ⟨x', z'⟩
    have k := congrFun (congrFun hs (z, stringAppendEquiv d [l] (l' :: W) x))
      (stringAppendEquiv d [l] (l' :: W) x', z')
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at k
    refine k.trans ?_
    rw [cable_entry]
    show _ = ∑ z'', letterPass d (letterSecondPass Y Ys J ν) l (z, (stringWireCons d l _ x).1)
        ((stringWireCons d l _ x').1, z'') *
      stringPass d (letterSecondPass Y Ys J ν) (l' :: W) (z'', (stringWireCons d l _ x).2)
        ((stringWireCons d l _ x').2, z')
    refine Finset.sum_congr rfl fun z'' _ => ?_
    rw [← ih l']
    exact congrArg₂ (· * ·) (hlet l z _ _ z'') rfl

/-- **The padding through a range of a string** (the range restriction): for the lift `ι^♮` of the inclusion of an
object of grade zero into its string, with the realisation `ρ_X = ρ_W ι^♮`, the padding of the passage of `Y^♮` through
the realised `X` is that through the realised string, compressed by the inclusion. -/
theorem secondPassRaw_range {pc' : G → ℂ} {Yo Xw Xo : Type} [Fintype Yo] [DecidableEq Yo] [Fintype Xw]
    [DecidableEq Xw] [Fintype Xo] [DecidableEq Xo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    {cW : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xw) (Xw × (G × strType q (padded T))) ℂ}
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL4 : rule_L4 Y)
    (Yw : PlaceLift (M := M) (sort := sort) (pc := pc) Xw cW) (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (incl : Matrix Xw Xo ℂ) (hincl : inclᴴ * incl = 1) (il : Matrix Yw.Λ.L Y₁.Λ.L ℂ)
    (hil : IsLiftOf Y₁ Yw incl il) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Yw.Λ.L ℂ) (ν : ℝ)
    (hρ : ρᴴ * ρ = (ν : ℂ) • 1) (hρX : IsRealisation Y₁ n (ρ * il) ν) :
    secondPassRaw Y₁.Λ (liftCross Y Y₁ n (ρ * il) ν) =
      ((1 : Matrix (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))
          (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) ℂ) ⊗ₖ inclᴴ) *
        secondPassRaw Yw.Λ (liftCross Y Yw n ρ ν) *
        (incl ⊗ₖ (1 : Matrix (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))
          (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) ℂ)) := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρX.1)
  -- `ι^♮` is an isometry
  have hil₁ : ilᴴ * il = 1 := by
    have k := hρX.2.1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ρᴴ, hρ, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul] at k
    have k2 := congrArg (fun A => ((ν : ℂ)⁻¹) • A) k
    simp only [smul_smul, inv_mul_cancel₀ hν, one_smul] at k2
    exact k2
  have hc := liftCross_realisation_right Y Yw Y₁ il n ρ ν
  have hcomm := liftCross_range_commute Y Yw Y₁ hL4 il n ρ ν hρ hρX
  set cW := liftCross Y Yw n ρ ν with hcW
  have hπh : (il * ilᴴ)ᴴ = il * ilᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcomm' : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (il * ilᴴ)) * cWᴴ = cWᴴ * ((il * ilᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
    have k := congrArg conjTranspose hcomm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hπh] at k
    exact k
  have hψ : Y₁.Λ.ψ = ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ inclᴴ) * Yw.Λ.ψ *
      (il ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
    rw [Matrix.mul_assoc, hil.2.2, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hincl,
      Matrix.one_kronecker_one, Matrix.one_mul]
  have hφW : Yw.Λ.φ * (incl ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ il) * Y₁.Λ.φ := hil.2.1
  have hφ : Y₁.Λ.φ = ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ ilᴴ) *
      (Yw.Λ.φ * (incl ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) := by
    rw [hφW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hil₁, Matrix.one_kronecker_one,
      Matrix.one_mul]
  have hφπ : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (il * ilᴴ)) *
      (Yw.Λ.φ * (incl ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) =
      Yw.Λ.φ * (incl ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
    rw [hφW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hil₁, Matrix.mul_one]
  have hcX : (liftCross Y Y₁ n (ρ * il) ν)ᴴ = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ilᴴ) * cWᴴ *
      (il ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
    rw [hc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  unfold secondPassRaw
  rw [hcX, hψ, hφ, pad3_iso_range _ _ _ il hil₁ hcomm' hφπ, pad3_outer]

/-- The padding of a passage of a lift with (L4) through a realised lift is fixed by `Π_Z` on its source. -/
theorem secondPassRaw_liftCross_fix (hpc : IsPlace M sort pc) {pc' : G → ℂ} {Yo Xo : Type} [Fintype Yo]
    [DecidableEq Yo] [Fintype Xo] [DecidableEq Xo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL4 : rule_L4 Y)
    (P : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) P.Λ.L ℂ)
    (ν : ℝ) (hρ : IsRealisation P n ρ ν) :
    secondPassRaw P.Λ (liftCross Y P n ρ ν) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) =
      secondPassRaw P.Λ (liftCross Y P n ρ ν) := by
  obtain ⟨-, h2, h3, -⟩ := liftCross_laws Y P hL4 n ρ ν hρ
  exact secondPassRaw_fix_right hpc P.Λ Y.Λ.bim _ h2 (fun η => (h3 η).2)

/-- **The empty string in the second way**: the padding of the passage through the realised lift of the empty
string is the projection `Π_Z`. -/
theorem stringSecondPass_nil (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν) {pc' : G → ℂ} {Yo : Type}
    [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1 Y) (hL4 : rule_L4 Y)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (hprod : ∀ L L', ∃ U, IsProductLift (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U)
    (hD1 : PassageOnRange (zOp M sort pc Y.Λ.bim) (letterSecondPass Y Ys J ν false))
    (z : ((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) (o o' : stringWire d [])
    (z' : ((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) :
    stringSecondPass d Y Ys J ν [] (z, o) (o', z') = zOp M sort pc Y.Λ.bim z z' := by
  obtain rfl : o = default := Subsingleton.elim _ _
  obtain rfl : o' = default := Subsingleton.elim _ _
  obtain ⟨U, hU⟩ := hprod [] [(false, false)]
  have hc := liftCross_append hpc hJ Y hL1 (Ys []) (Ys [(false, false)]) (Ys ([] ++ [(false, false)])) U hU
  have hs := secondPassRaw_append hpc (Ys []) (Ys [(false, false)]) (Ys ([] ++ [(false, false)]))
    (stringAppendEquiv d [] [(false, false)]) (stringJuxt d [] [(false, false)]) (fun r x => rfl) U hU
    (liftCross Y (Ys []) (wordLen []) (realOfString J (Ys [])) (ν []))
    (liftCross Y (Ys [(false, false)]) (wordLen [(false, false)]) (realOfString J (Ys [(false, false)]))
      (ν [(false, false)]))
  rw [← hc] at hs
  -- the block of the empty string
  set B₀ : Matrix (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))
      (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) ℂ :=
    Matrix.of fun z z' => stringSecondPass d Y Ys J ν [] (z, default) (default, z') with hB₀
  -- (a) the letter is the empty string followed by the letter
  have ha : ∀ (x y : stringWire d [(false, false)]) z z', stringSecondPass d Y Ys J ν [(false, false)] (z, x) (y, z') =
      ∑ z'', B₀ z z'' * stringSecondPass d Y Ys J ν [(false, false)] (z'', x) (y, z') := by
    intro x y z z'
    have k := congrFun (congrFun hs (z, (default, x))) ((default, y), z')
    simp only [Matrix.submatrix_apply] at k
    rw [cable_entry] at k
    exact k
  -- (b) the blocks of the letter sum to `Π_Z`
  obtain ⟨b₀⟩ := d.nonempty false
  have hsum : ∀ z z', ∑ a, stringSecondPass d Y Ys J ν [(false, false)] (z, (letterEquiv (d := d) false).symm a)
      ((letterEquiv (d := d) false).symm b₀, z') = zOp M sort pc Y.Λ.bim z z' := by
    intro z z'
    have := congrFun (congrFun (hD1.2.2.2.2.2 b₀) z) z'
    simp only [Matrix.sum_apply, passageBlock] at this
    exact this
  -- (c) `B₀` is fixed by `Π_Z`
  have hfix := secondPassRaw_liftCross_fix hpc Y hL4 (Ys []) (wordLen []) (realOfString J (Ys [])) (ν [])
    ((hJ.1.1 [] (Ys [])).1)
  have hc0 : B₀ * zOp M sort pc Y.Λ.bim = B₀ := by
    ext z z'
    have k := congrFun (congrFun hfix (z, default)) (default, z')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique] at k
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at k
    rw [Matrix.mul_apply]
    exact k
  have hb : B₀ * zOp M sort pc Y.Λ.bim = zOp M sort pc Y.Λ.bim := by
    ext z z'
    rw [Matrix.mul_apply, ← hsum z z']
    simp only [← hsum _ z', Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (ha _ _ z z').symm
  have h := hc0.symm.trans hb
  exact congrFun (congrFun h z) z'

/-- **The second way through every string**, cut to `Z`: `K_L = c_L (1 ⊗ Π_Z)`. -/
theorem stringSecondPass_cut (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν) {pc' : G → ℂ} {Yo : Type}
    [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1 Y) (hL4 : rule_L4 Y)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (hprod : ∀ L L', ∃ U, IsProductLift (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U)
    (hunique : ∀ L L' f, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl)
    (hadj : ∀ L L' f fl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      IsLiftOf (Ys L') (Ys L) fᴴ flᴴ)
    (hcomp : ∀ L L' L'' f g fl gl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f →
      FineMap M d sort pc (fun T => FPc (padded T)) L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl))
    (hD1 : ∀ b, PassageOnRange (zOp M sort pc Y.Λ.bim) (letterSecondPass Y Ys J ν b)) (L : List FineLetter) :
    stringSecondPass d Y Ys J ν L =
      stringPass d (letterSecondPass Y Ys J ν) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) := by
  cases L with
  | nil =>
    ext ⟨z, o⟩ ⟨o', z'⟩
    rw [stringSecondPass_nil hpc hJ Y hL1 hL4 Ys hprod (hD1 false), Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_unique]
    show _ = ∑ z₁, (if z = z₁ then (1 : ℂ) else 0) *
      ((1 : Matrix (stringWire d []) (stringWire d []) ℂ) default o' * zOp M sort pc Y.Λ.bim z₁ z')
    rw [Subsingleton.elim (default : stringWire d []) o']
    simp only [Matrix.one_apply_eq, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | cons l W =>
    have hherm : ∀ b a a', (passageBlock (letterSecondPass Y Ys J ν b) a a')ᴴ =
        passageBlock (letterSecondPass Y Ys J ν b) a a' := fun b a a' => (hD1 b).block_herm a a'
    have he := stringSecondPass_eq hpc hJ Y hL1 Ys hprod hunique hadj hcomp hherm l W
    have hfix := secondPassRaw_liftCross_fix hpc Y hL4 (Ys (l :: W)) (wordLen (l :: W))
      (realOfString J (Ys (l :: W))) (ν (l :: W)) ((hJ.1.1 (l :: W) (Ys (l :: W))).1)
    rw [← he]
    exact hfix.symm

/-- **Lemma 15.48 ((10d)), the second way through `Z` for an object of grade zero** (`c^{(2)}_{X,Z} = (c_{Y,X}^{-1})^+`):
for an object `X` of grade zero lifted at the place `c`, with the lift `ι^♮` of its inclusion into its string and the
realisation read out of the string (Lemma 15.46), the passage of `X` through `Z` made of the passages `c^Z_D` of its
letters, compressed to `X` and cut to `Z`, is the padding of `c_{Y,X}^*`,
`(1 ⊗ 1 ⊗ ψ_X)(1 ⊗ c_{Y,X}^* ⊗ 1)(φ_X ⊗ 1 ⊗ 1)`. -/
theorem secondWay_object (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν) {pc' : G → ℂ} {Yo : Type}
    [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1 Y) (hL4 : rule_L4 Y)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (hprod : ∀ L L', ∃ U, IsProductLift (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U)
    (hunique : ∀ L L' f, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl)
    (hadj : ∀ L L' f fl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      IsLiftOf (Ys L') (Ys L) fᴴ flᴴ)
    (hcomp : ∀ L L' L'' f g fl gl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f →
      FineMap M d sort pc (fun T => FPc (padded T)) L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl))
    (hD1 : ∀ b, PassageOnRange (zOp M sort pc Y.Λ.bim) (letterSecondPass Y Ys J ν b))
    (X : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (Y₁ : Lifted X) (il : Matrix (Ys X.word).Λ.L Y₁.Λ.L ℂ)
    (hil : IsLiftOf Y₁ (Ys X.word) X.incl il) (hrange : realisation_range_statement FPc Y₁ (Ys X.word) il J ν) :
    ((1 : Matrix (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))
          (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) ℂ) ⊗ₖ X.inclᴴ) *
        stringPass d (letterSecondPass Y Ys J ν) X.word *
        (X.incl ⊗ₖ (1 : Matrix (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))
          (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) =
      secondPassRaw Y₁.Λ (liftCross Y Y₁ (wordLen X.word) (realOf J Y₁) (ν X.word)) := by
  obtain ⟨hreal, hunitR, -⟩ := hrange hpc hJ hil
  have hρ := ((hJ.1.1 X.word (Ys X.word)).1).2.1
  have hρX : IsRealisation Y₁ (wordLen X.word) (realOfString J (Ys X.word) * il) (ν X.word) := by
    rw [← hreal]; exact hunitR.1
  rw [hreal, secondPassRaw_range Y hL4 (Ys X.word) Y₁ X.incl X.iso il hil (wordLen X.word)
    (realOfString J (Ys X.word)) (ν X.word) hρ hρX]
  have hK := stringSecondPass_cut hpc hJ Y hL1 hL4 Ys hprod hunique hadj hcomp hD1 X.word
  unfold stringSecondPass at hK
  have hz : (X.incl ⊗ₖ (1 : Matrix (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))
      (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) ℂ)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) =
      ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) *
      (X.incl ⊗ₖ (1 : Matrix (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))
        (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  rw [hK]
  simp only [Matrix.mul_assoc, hz]

end Shores

end SymPlGH.Paper.Section15Steps
