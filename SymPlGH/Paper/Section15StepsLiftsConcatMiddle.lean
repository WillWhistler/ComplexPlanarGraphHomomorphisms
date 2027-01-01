module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyBlocks
public import SymPlGH.Paper.Section15StepsLiftsUnpad

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L1): the two passages of a lift glued at a junction

Generic wires `M`, `H` (the legs), `U`, `V`, `W` (strings with lists), `L` (the lift), `X` (the object) and `G`
(the list algebra). A map `Y : L ⊗ U → U' ⊗ L` is padded entrywise by `φ : X M → M L` and `ψ : L H → H X`
(`rawPadG`), with different strings on the two sides. Two passages `c₁`, `c₂` of `X` through two wires, the
first after the second, are `succPass c₁ c₂ = (1 ⊗ c₂)(c₁ ⊗ 1)`.

For the paddings `D = rawPadG ψ R φ`, `D' = rawPadG ψ R' φ` of two passages of a lift through strings `U` and `V`,
the vector `Ω` inserted between them (`insertMid`) and the cap `ev` applied to the two middle legs of the output, its
list acting on `V` from the left, followed by the concatenation `S : U ⊗ V → W` (`capMid`), the composite is
`λ` times the padding of the passage through the concatenation, `S (1 ⊗ R')(R ⊗ 1)` (`concatPass`), when the middle
of the lift contracts to the coproduct of the unit (`capMid_succPass_insertMid`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Raw

variable {Mt Ht Ui Uo X₁ X₂ L₁ L₂ : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Ui] [DecidableEq Ui] [Fintype Uo] [DecidableEq Uo] [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
  [DecidableEq X₂] [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]

/-- **The padding of `Y : L₂ ⊗ U → U' ⊗ L₁` by `ψ` and `φ`, entrywise**: `X₂ ⊗ M U H → M U' H ⊗ X₁`. -/
def rawPadG (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (Y : Matrix (Uo × L₁) (L₂ × Ui) ℂ) (φ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) :
    Matrix (((Mt × Uo) × Ht) × X₁) (X₂ × ((Mt × Ui) × Ht)) ℂ :=
  Matrix.of fun p r => ∑ l₁, ∑ l₂, ψ (p.1.2, p.2) (l₁, r.2.2) * Y (p.1.1.2, l₁) (l₂, r.2.1.2) *
    φ (p.1.1.1, l₂) (r.1, r.2.1.1)

theorem padA_eq_rawPadG (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (Y : Matrix (Ui × L₁) (L₁ × Ui) ℂ)
    (φ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) :
    padA2 (Mt := Mt) (Ut := Ui) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ui) (Ht := Ht) φ =
      rawPadG ψ Y φ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨x', ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA2, padA3, padA4, rawPadG, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_refl, Prod.map_apply, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- A map of the string on the source passes into the padding: `rawPadG ψ Y φ (1 ⊗ (1 ⊗ B ⊗ 1)) = rawPadG ψ (Y (1 ⊗ B)) φ`. -/
theorem rawPadG_mul_src {Ui' : Type} [Fintype Ui'] [DecidableEq Ui'] (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ)
    (Y : Matrix (Uo × L₁) (L₂ × Ui) ℂ) (φ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) (B : Matrix Ui Ui' ℂ) :
    rawPadG ψ Y φ * ((1 : Matrix X₂ X₂ ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Ht Ht ℂ))) =
      rawPadG ψ (Y * ((1 : Matrix L₂ L₂ ℂ) ⊗ₖ B)) φ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨x', ⟨⟨m', u'⟩, h'⟩⟩
  simp only [rawPadG, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The legs on the output pass into `ψ` and `φ`: `((P ⊗ 1) ⊗ Q ⊗ 1) rawPadG ψ Y φ = rawPadG ((Q ⊗ 1) ψ) Y ((P ⊗ 1) φ)`. -/
theorem legs_mul_rawPadG (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (Y : Matrix (Uo × L₁) (L₂ × Ui) ℂ)
    (φ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) (P : Matrix Mt Mt ℂ) (Q : Matrix Ht Ht ℂ) :
    (((P ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ Q) ⊗ₖ (1 : Matrix X₁ X₁ ℂ)) * rawPadG ψ Y φ =
      rawPadG ((Q ⊗ₖ (1 : Matrix X₁ X₁ ℂ)) * ψ) Y ((P ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * φ) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨x', ⟨⟨m', u'⟩, h'⟩⟩
  simp only [rawPadG, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
    Finset.sum_mul]
  conv_lhs => enter [2, m₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, m₁, 2, l₁]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, l₁]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Raw

section Succ

variable {X T₁ T₂ T₃ S₁ S₂ : Type} [Fintype X] [DecidableEq X] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
  [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]

/-- **The passage of an object through two wires, the first after the second**: `(1 ⊗ c₂)(c₁ ⊗ 1)`, entrywise. -/
def succPass (c₁ : Matrix (T₁ × X) (X × T₁) ℂ) (c₂ : Matrix (T₂ × X) (X × T₂) ℂ) :
    Matrix ((T₁ × T₂) × X) (X × (T₁ × T₂)) ℂ :=
  Matrix.of fun o i => ∑ x₁, c₂ (o.1.2, o.2) (x₁, i.2.2) * c₁ (o.1.1, x₁) (i.1, i.2.1)

theorem succPass_eq (c₁ : Matrix (T₁ × X) (X × T₁) ℂ) (c₂ : Matrix (T₂ × X) (X × T₂) ℂ) :
    ((1 : Matrix T₁ T₁ ℂ) ⊗ₖ c₂).submatrix (Equiv.prodAssoc T₁ T₂ X) id *
        (c₁ ⊗ₖ (1 : Matrix T₂ T₂ ℂ)).submatrix (Equiv.prodAssoc T₁ X T₂).symm (Equiv.prodAssoc X T₁ T₂).symm =
      succPass c₁ c₂ := by
  ext ⟨⟨t₁, t₂⟩, x⟩ ⟨x', ⟨s₁, s₂⟩⟩
  simp only [succPass, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **An object passes a map of two wires** exactly when `c₃ (1 ⊗ f) = (f ⊗ 1) (1 ⊗ c₂)(c₁ ⊗ 1)`. -/
theorem passesHostMap_iff_succPass (c₁ : Matrix (T₁ × X) (X × T₁) ℂ) (c₂ : Matrix (T₂ × X) (X × T₂) ℂ)
    (c₃ : Matrix (T₃ × X) (X × T₃) ℂ) (f : Matrix T₃ (T₁ × T₂) ℂ) :
    PassesHostMap c₁ c₂ c₃ f ↔ c₃ * ((1 : Matrix X X ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix X X ℂ)) * succPass c₁ c₂ := by
  unfold PassesHostMap
  rw [Matrix.mul_assoc, succPass_eq]

/-- **The passages carried by maps of the two wires**: if `c₁ (1 ⊗ C₁) = (C₁ ⊗ 1) D₁` and `c₂ (1 ⊗ C₂) = (C₂ ⊗ 1) D₂`,
then `(1 ⊗ c₂)(c₁ ⊗ 1) (1 ⊗ C₁ ⊗ C₂) = (C₁ ⊗ C₂ ⊗ 1)(1 ⊗ D₂)(D₁ ⊗ 1)`. -/
theorem succPass_conj (c₁ : Matrix (T₁ × X) (X × T₁) ℂ) (c₂ : Matrix (T₂ × X) (X × T₂) ℂ) (C₁ : Matrix T₁ S₁ ℂ)
    (C₂ : Matrix T₂ S₂ ℂ) (D₁ : Matrix (S₁ × X) (X × S₁) ℂ) (D₂ : Matrix (S₂ × X) (X × S₂) ℂ)
    (h₁ : c₁ * ((1 : Matrix X X ℂ) ⊗ₖ C₁) = (C₁ ⊗ₖ (1 : Matrix X X ℂ)) * D₁)
    (h₂ : c₂ * ((1 : Matrix X X ℂ) ⊗ₖ C₂) = (C₂ ⊗ₖ (1 : Matrix X X ℂ)) * D₂) :
    succPass c₁ c₂ * ((1 : Matrix X X ℂ) ⊗ₖ (C₁ ⊗ₖ C₂)) = ((C₁ ⊗ₖ C₂) ⊗ₖ (1 : Matrix X X ℂ)) * succPass D₁ D₂ := by
  have e₁ : ∀ (t : T₁) (x₁ x : X) (s : S₁), ∑ t', c₁ (t, x₁) (x, t') * C₁ t' s = ∑ t', C₁ t t' * D₁ (t', x₁) (x, s) := by
    intro t x₁ x s
    have k := congrFun (congrFun h₁ (t, x₁)) (x, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  have e₂ : ∀ (t : T₂) (x₂ x₁ : X) (s : S₂), ∑ t', c₂ (t, x₂) (x₁, t') * C₂ t' s = ∑ t', C₂ t t' * D₂ (t', x₂) (x₁, s) := by
    intro t x₂ x₁ s
    have k := congrFun (congrFun h₂ (t, x₂)) (x₁, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  ext ⟨⟨t₁, t₂⟩, x₂⟩ ⟨x, ⟨s₁, s₂⟩⟩
  simp only [succPass, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have k : ∀ x₃ : X, ∑ b, ∑ a, c₂ (t₂, x₂) (x₃, b) * c₁ (t₁, x₃) (x, a) * (C₁ a s₁ * C₂ b s₂) =
      (∑ b, c₂ (t₂, x₂) (x₃, b) * C₂ b s₂) * ∑ a, c₁ (t₁, x₃) (x, a) * C₁ a s₁ := by
    intro x₃
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  simp only [k, e₁, e₂]
  conv_rhs => rw [Finset.sum_comm]; enter [2, b]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

end Succ

section Middle

variable {Mt Ht Ut Vt Wt Lt Xo Gt : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Ut] [DecidableEq Ut] [Fintype Vt] [DecidableEq Vt] [Fintype Wt] [DecidableEq Wt] [Fintype Lt]
  [DecidableEq Lt] [Fintype Xo] [DecidableEq Xo] [Fintype Gt] [DecidableEq Gt]

theorem kron_one_mul_mul_one_kron_apply {R₁ T S S₁ : Type} [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    (A : Matrix R₁ T ℂ) (B : Matrix (T × Xo) (Xo × S) ℂ) (C : Matrix S S₁ ℂ) (o : R₁) (x₂ x : Xo) (i : S₁) :
    ((A ⊗ₖ (1 : Matrix Xo Xo ℂ)) * B * ((1 : Matrix Xo Xo ℂ) ⊗ₖ C)) (o, x₂) (x, i) =
      ∑ t, ∑ s, A o t * B (t, x₂) (x, s) * C s i := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The cap of the two middle legs of the output**, its list acting on `V` from the left, followed by the
concatenation `S : U ⊗ V → W`: `M U H ⊗ M V H → M W H`. -/
def capMid (S : Matrix Wt (Ut × Vt) ℂ) (ev : Matrix Gt (Ht × Mt) ℂ) (adj : Gt → Matrix Vt Vt ℂ) :
    Matrix ((Mt × Wt) × Ht) (((Mt × Ut) × Ht) × ((Mt × Vt) × Ht)) ℂ :=
  Matrix.of fun o j => (if o.1.1 = j.1.1.1 then 1 else 0) * (if o.2 = j.2.2 then 1 else 0) *
    ∑ v, S o.1.2 (j.1.1.2, v) * ∑ g, ev g (j.1.2, j.2.1.1) * adj g v j.2.1.2

/-- **The vector `Ω` inserted between the two strings**: `M (U V) H → M U H ⊗ M V H`. -/
def insertMid (Ω : Ht × Mt → ℂ) : Matrix (((Mt × Ut) × Ht) × ((Mt × Vt) × Ht)) ((Mt × (Ut × Vt)) × Ht) ℂ :=
  Matrix.of fun j i => (if j.1.1.1 = i.1.1 ∧ j.1.1.2 = i.1.2.1 ∧ j.2.1.2 = i.1.2.2 ∧ j.2.2 = i.2 then 1 else 0) *
    Ω (j.1.2, j.2.1.1)

/-- **The passage through the concatenation**: `S (1 ⊗ R')(R ⊗ 1) : L ⊗ U ⊗ V → W ⊗ L`, entrywise. -/
def concatPass (S : Matrix Wt (Ut × Vt) ℂ) (R : Matrix (Ut × Lt) (Lt × Ut) ℂ) (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) :
    Matrix (Wt × Lt) (Lt × (Ut × Vt)) ℂ :=
  Matrix.of fun p r => ∑ u₁, ∑ v, ∑ l, S p.1 (u₁, v) * R' (v, p.2) (l, r.2.2) * R (u₁, l) (r.1, r.2.1)

/-- **The middle of the two passages**: `Ω` inserted, `ψ` of the first passage and `φ` of the second applied. -/
def midMor (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (Ω : Ht × Mt → ℂ) (h₁ : Ht) (m₂ : Mt)
    (l₄ l₁ : Lt) : ℂ :=
  ∑ x₁, ∑ h, ∑ m, φ (m₂, l₄) (x₁, m) * ψ (h₁, x₁) (l₁, h) * Ω (h, m)

theorem midStep_one (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (R : Matrix (Ut × Lt) (Lt × Ut) ℂ) (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) (Ω : Ht × Mt → ℂ)
    (a₀ : Mt) (d₀ : Ht) (x₂ x : Xo) (a : Mt) (u : Ut) (u' : Vt) (d : Ht) (u₁ : Ut) (h₁ : Ht) (m₂ : Mt) (u₂ : Vt)
    (K : ℂ) :
    ∑ h, ∑ m, (K * ∑ x₁, rawPadG ψ R' φ (((m₂, u₂), d₀), x₂) (x₁, ((m, u'), d)) *
        rawPadG ψ R φ (((a₀, u₁), h₁), x₁) (x, ((a, u), h))) * Ω (h, m) =
      K * ∑ l₃, ∑ l₁, ψ (d₀, x₂) (l₃, d) * (∑ l₄, R' (u₂, l₃) (l₄, u') * midMor φ ψ Ω h₁ m₂ l₄ l₁) *
        ∑ l₂, R (u₁, l₁) (l₂, u) * φ (a₀, l₂) (x, a) := by
  simp only [rawPadG, midMor, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, h, 2, m, 2, x1, 2, l1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h, 2, m, 2, x1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h, 2, m]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, h, 2, m]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1, 2, h, 2, m]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1, 2, l2, 2, h, 2, m]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1, 2, l2, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1, 2, l2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1, 2, l2, 2, l4, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, l1, 2, l2, 2, l4]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem midStep_two (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (R : Matrix (Ut × Lt) (Lt × Ut) ℂ) (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) (S : Matrix Wt (Ut × Vt) ℂ)
    (ev : Matrix Gt (Ht × Mt) ℂ) (adj : Gt → Matrix Vt Vt ℂ) (Ω : Ht × Mt → ℂ)
    (a₀ : Mt) (w : Wt) (d₀ : Ht) (x₂ x : Xo) (a : Mt) (u : Ut) (u' : Vt) (d : Ht) :
    ∑ u₁, ∑ h₁, ∑ m₂, ∑ u₂, (∑ v, S w (u₁, v) * ∑ g, ev g (h₁, m₂) * adj g v u₂) *
        (∑ l₃, ∑ l₁, ψ (d₀, x₂) (l₃, d) * (∑ l₄, R' (u₂, l₃) (l₄, u') * midMor φ ψ Ω h₁ m₂ l₄ l₁) *
          ∑ l₂, R (u₁, l₁) (l₂, u) * φ (a₀, l₂) (x, a)) =
      ∑ u₁, ∑ v, ∑ l₃, ∑ l₁, S w (u₁, v) * ψ (d₀, x₂) (l₃, d) * (∑ l₂, R (u₁, l₁) (l₂, u) * φ (a₀, l₂) (x, a)) *
        ∑ u₂, ∑ g, adj g v u₂ * ∑ l₄, R' (u₂, l₃) (l₄, u') * ∑ h₁, ∑ m₂, ev g (h₁, m₂) * midMor φ ψ Ω h₁ m₂ l₄ l₁ := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, u1, 2, h1, 2, m2, 2, u2, 2, l3, 2, l1, 2, l2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, h1, 2, m2, 2, u2, 2, l3, 2, l1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, h1, 2, m2, 2, u2, 2, l3]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, h1, 2, m2, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, h1, 2, m2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, h1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, h1, 2, m2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, h1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, h1, 2, m2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, h1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, h1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, u2, 2, h1, 2, m2, 2, l2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, u2, 2, h1, 2, m2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, u2, 2, h1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, u2, 2, g, 2, h1, 2, m2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, u2, 2, g, 2, h1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u1, 2, v, 2, l3, 2, l1, 2, u2, 2, g]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem midInner (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) (ev : Matrix Gt (Ht × Mt) ℂ) (adj : Gt → Matrix Vt Vt ℂ) (Ω : Ht × Mt → ℂ)
    (lam : ℂ) (lL : Gt → Matrix Lt Lt ℂ) (coU : Gt × Gt → ℂ)
    (hΘ : ∀ g l₄ l₁, ∑ h₁, ∑ m₂, ev g (h₁, m₂) * midMor φ ψ Ω h₁ m₂ l₄ l₁ = lam * ∑ y, coU (g, y) * lL y l₄ l₁)
    (hR' : ∀ y, R' * (lL y ⊗ₖ (1 : Matrix Vt Vt ℂ)) = (adj y ⊗ₖ (1 : Matrix Lt Lt ℂ)) * R')
    (hco : ∑ g, ∑ y, coU (g, y) • (adj g * adj y) = 1) (u' v : Vt) (l₃ l₁ : Lt) :
    ∑ u₂, ∑ g, adj g v u₂ * ∑ l₄, R' (u₂, l₃) (l₄, u') * ∑ h₁, ∑ m₂, ev g (h₁, m₂) * midMor φ ψ Ω h₁ m₂ l₄ l₁ =
      lam * R' (v, l₃) (l₁, u') := by
  have hRe : ∀ (y : Gt) (u₂ : Vt), ∑ l₄, R' (u₂, l₃) (l₄, u') * lL y l₄ l₁ = ∑ v', adj y u₂ v' * R' (v', l₃) (l₁, u') := by
    intro y u₂
    have k := congrFun (congrFun (hR' y) (u₂, l₃)) (l₁, u')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  have hce : ∀ v' : Vt, ∑ g, ∑ y, coU (g, y) * ∑ u₂, adj g v u₂ * adj y u₂ v' = if v = v' then 1 else 0 := by
    intro v'
    have k := congrFun (congrFun hco v) v'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.one_apply] at k
    exact k
  have h1 : ∀ (g : Gt) (u₂ : Vt), ∑ l₄, R' (u₂, l₃) (l₄, u') * ∑ h₁, ∑ m₂, ev g (h₁, m₂) * midMor φ ψ Ω h₁ m₂ l₄ l₁ =
      lam * ∑ y, coU (g, y) * ∑ v', adj y u₂ v' * R' (v', l₃) (l₁, u') := by
    intro g u₂
    simp only [hΘ, ← hRe, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [h1]
  rw [show lam * R' (v, l₃) (l₁, u') = lam * ∑ v', (∑ g, ∑ y, coU (g, y) * ∑ u₂, adj g v u₂ * adj y u₂ v') *
      R' (v', l₃) (l₁, u') by
    simp only [hce, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, u2, 2, g]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u2]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, v]; rw [Finset.sum_comm]
  conv_lhs => enter [2, v, 2, g]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem midStep_final (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (R : Matrix (Ut × Lt) (Lt × Ut) ℂ) (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) (S : Matrix Wt (Ut × Vt) ℂ) (lam : ℂ)
    (a₀ : Mt) (w : Wt) (d₀ : Ht) (x₂ x : Xo) (a : Mt) (u : Ut) (u' : Vt) (d : Ht) :
    ∑ u₁, ∑ v, ∑ l₃, ∑ l₁, S w (u₁, v) * ψ (d₀, x₂) (l₃, d) * (∑ l₂, R (u₁, l₁) (l₂, u) * φ (a₀, l₂) (x, a)) *
        (lam * R' (v, l₃) (l₁, u')) =
      lam * rawPadG ψ (concatPass S R R') φ (((a₀, w), d₀), x₂) (x, ((a, (u, u')), d)) := by
  simp only [rawPadG, concatPass, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, u1]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, u1, 2, v]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3, 2, u1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l3]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem capMid_succPass_insertMid (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (R : Matrix (Ut × Lt) (Lt × Ut) ℂ) (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) (S : Matrix Wt (Ut × Vt) ℂ)
    (ev : Matrix Gt (Ht × Mt) ℂ) (adj : Gt → Matrix Vt Vt ℂ) (Ω : Ht × Mt → ℂ) (lam : ℂ)
    (lL : Gt → Matrix Lt Lt ℂ) (coU : Gt × Gt → ℂ)
    (hΘ : ∀ g l₄ l₁, ∑ h₁, ∑ m₂, ev g (h₁, m₂) * ∑ x₁, ∑ h, ∑ m, φ (m₂, l₄) (x₁, m) * ψ (h₁, x₁) (l₁, h) *
      Ω (h, m) = lam * ∑ y, coU (g, y) * lL y l₄ l₁)
    (hR' : ∀ y, R' * (lL y ⊗ₖ (1 : Matrix Vt Vt ℂ)) = (adj y ⊗ₖ (1 : Matrix Lt Lt ℂ)) * R')
    (hco : ∑ g, ∑ y, coU (g, y) • (adj g * adj y) = 1) :
    (capMid S ev adj ⊗ₖ (1 : Matrix Xo Xo ℂ)) * succPass (rawPadG ψ R φ) (rawPadG ψ R' φ) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ insertMid Ω) = lam • rawPadG ψ (concatPass S R R') φ := by
  ext ⟨⟨⟨a₀, w⟩, d₀⟩, x₂⟩ ⟨x, ⟨⟨a, ⟨u, u'⟩⟩, d⟩⟩
  rw [kron_one_mul_mul_one_kron_apply]
  simp only [capMid, insertMid, succPass, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [midStep_one]
  rw [midStep_two]
  simp only [midInner φ ψ R' ev adj Ω lam lL coU (fun g l₄ l₁ => hΘ g l₄ l₁) hR' hco]
  exact midStep_final φ ψ R R' S lam a₀ w d₀ x₂ x a u u' d

/-- **The cap after the insertion of `Ω`**: when `∑_g ev(Ω)_g adj_g = λ`, the cap of the middle after the insertion
is `λ` times the concatenation. -/
theorem capMid_insertMid (S : Matrix Wt (Ut × Vt) ℂ) (ev : Matrix Gt (Ht × Mt) ℂ) (adj : Gt → Matrix Vt Vt ℂ)
    (Ω : Ht × Mt → ℂ) (lam : ℂ)
    (h : ∀ v u', ∑ g, (∑ h, ∑ m, ev g (h, m) * Ω (h, m)) * adj g v u' = lam * (if v = u' then 1 else 0)) :
    capMid S ev adj * insertMid Ω = lam • (((1 : Matrix Mt Mt ℂ) ⊗ₖ S) ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨⟨a₀, w⟩, d₀⟩ ⟨⟨a, ⟨u, u'⟩⟩, d⟩
  simp only [capMid, insertMid, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : d₀ = d <;> by_cases h2 : a₀ = a <;> simp only [h1, h2, ite_true, ite_false]
  rw [show lam * S w (u, u') = ∑ v, S w (u, v) * ∑ g, (∑ h, ∑ m, ev g (h, m) * Ω (h, m)) * adj g v u' by
    simp only [h, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, h]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, v, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, v]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem concatPass_left (S : Matrix Wt (Ut × Vt) ℂ) (R : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) (l : Matrix Lt Lt ℂ) (aU : Matrix Ut Ut ℂ) (aW : Matrix Wt Wt ℂ)
    (hR : R * (l ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (aU ⊗ₖ (1 : Matrix Lt Lt ℂ)) * R)
    (hS : S * (aU ⊗ₖ (1 : Matrix Vt Vt ℂ)) = aW * S) :
    concatPass S R R' * (l ⊗ₖ (1 : Matrix (Ut × Vt) (Ut × Vt) ℂ)) = (aW ⊗ₖ (1 : Matrix Lt Lt ℂ)) * concatPass S R R' := by
  have eR : ∀ u₁ l' l₀ u, ∑ l'', R (u₁, l') (l'', u) * l l'' l₀ = ∑ u₂, aU u₁ u₂ * R (u₂, l') (l₀, u) := by
    intro u₁ l' l₀ u
    have k := congrFun (congrFun hR (u₁, l')) (l₀, u)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  have eS : ∀ w u₂ v, ∑ u₁, S w (u₁, v) * aU u₁ u₂ = ∑ w', aW w w' * S w' (u₂, v) := by
    intro w u₂ v
    have k := congrFun (congrFun hS w) (u₂, v)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  ext ⟨w, l₃⟩ ⟨l₀, ⟨u, u'⟩⟩
  simp only [concatPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ u₁, ∑ v, ∑ l', S w (u₁, v) * R' (v, l₃) (l', u') * ∑ l'', R (u₁, l') (l'', u) * l l'' l₀ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, u1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, v]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u₁, ∑ v, ∑ l', S w (u₁, v) * R' (v, l₃) (l', u') * ∑ u₂, aU u₁ u₂ * R (u₂, l') (l₀, u) := by
        simp only [eR]
    _ = ∑ u₂, ∑ v, ∑ l', (∑ u₁, S w (u₁, v) * aU u₁ u₂) * R' (v, l₃) (l', u') * R (u₂, l') (l₀, u) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, u1, 2, v]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, u2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u2, 2, v]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u₂, ∑ v, ∑ l', (∑ w', aW w w' * S w' (u₂, v)) * R' (v, l₃) (l', u') * R (u₂, l') (l₀, u) := by
        simp only [eS]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, u2, 2, v]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u2]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem concatPass_src (S : Matrix Wt (Ut × Vt) ℂ) (R : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ) (rU : ι → Matrix Ut Ut ℂ)
    (rL : ι → Matrix Lt Lt ℂ) (lV : ι → Matrix Vt Vt ℂ)
    (hR : ∀ i, R * ((1 : Matrix Lt Lt ℂ) ⊗ₖ rU i) = ((1 : Matrix Ut Ut ℂ) ⊗ₖ rL i) * R)
    (hR' : R' * ∑ i, c i • (rL i ⊗ₖ lV i) = R') :
    concatPass S R R' * ((1 : Matrix Lt Lt ℂ) ⊗ₖ ∑ i, c i • (rU i ⊗ₖ lV i)) = concatPass S R R' := by
  have eR : ∀ i u₁ l l₀ u, ∑ u₀, R (u₁, l) (l₀, u₀) * rU i u₀ u = ∑ l'', rL i l l'' * R (u₁, l'') (l₀, u) := by
    intro i u₁ l l₀ u
    have k := congrFun (congrFun (hR i) (u₁, l)) (l₀, u)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  have eR' : ∀ v l₃ l'' u', ∑ i, c i * ∑ l, ∑ u₀', R' (v, l₃) (l, u₀') * (rL i l l'' * lV i u₀' u') =
      R' (v, l₃) (l'', u') := by
    intro v l₃ l'' u'
    have k := congrFun (congrFun hR' (v, l₃)) (l'', u')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Finset.mul_sum] at k
    rw [← k]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, l]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext ⟨w, l₃⟩ ⟨l₀, ⟨u, u'⟩⟩
  simp only [concatPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  calc _ = ∑ i, ∑ u₁, ∑ v, ∑ l, c i * (S w (u₁, v) * ∑ u₀', R' (v, l₃) (l, u₀') * lV i u₀' u') *
        ∑ u₀, R (u₁, l) (l₀, u₀) * rU i u₀ u := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, u0]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u0]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1, 2, u0]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1, 2, v, 2, u0]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1, 2, v]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ u₁, ∑ v, ∑ l, c i * (S w (u₁, v) * ∑ u₀', R' (v, l₃) (l, u₀') * lV i u₀' u') *
        ∑ l'', rL i l l'' * R (u₁, l'') (l₀, u) := by simp only [eR]
    _ = ∑ u₁, ∑ v, ∑ l'', S w (u₁, v) * (∑ i, c i * ∑ l, ∑ u₀', R' (v, l₃) (l, u₀') * (rL i l l'' * lV i u₀' u')) *
        R (u₁, l'') (l₀, u) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, u1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, v, 2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, v]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [eR']

theorem concatPass_target (S : Matrix Wt (Ut × Vt) ℂ) (R : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (R' : Matrix (Vt × Lt) (Lt × Vt) ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ) (rW : ι → Matrix Wt Wt ℂ)
    (rV : ι → Matrix Vt Vt ℂ) (lL : ι → Matrix Lt Lt ℂ)
    (hS : ∀ i, S * ((1 : Matrix Ut Ut ℂ) ⊗ₖ rV i) = rW i * S)
    (hR' : (∑ i, c i • (rV i ⊗ₖ lL i)) * R' = R') :
    (∑ i, c i • (rW i ⊗ₖ lL i)) * concatPass S R R' = concatPass S R R' := by
  have eS : ∀ i w u₁ v, ∑ w₁, rW i w w₁ * S w₁ (u₁, v) = ∑ v₁, S w (u₁, v₁) * rV i v₁ v := by
    intro i w u₁ v
    have k := congrFun (congrFun (hS i) w) (u₁, v)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k.symm
  have eR' : ∀ v₁ l' l u', ∑ i, c i * ∑ v, ∑ l₁, rV i v₁ v * lL i l' l₁ * R' (v, l₁) (l, u') = R' (v₁, l') (l, u') := by
    intro v₁ l' l u'
    have k := congrFun (congrFun hR' (v₁, l')) (l, u')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Finset.sum_mul] at k
    rw [← k]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, v]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext ⟨w, l'⟩ ⟨l₀, ⟨u, u'⟩⟩
  simp only [concatPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  calc _ = ∑ i, ∑ u₁, ∑ v, ∑ l₁, ∑ l, c i * (∑ w₁, rW i w w₁ * S w₁ (u₁, v)) * lL i l' l₁ * R' (v, l₁) (l, u') *
        R (u₁, l) (l₀, u) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, w1, 2, l1, 2, u1, 2, v]; rw [Finset.sum_comm]
        conv_lhs => enter [2, w1, 2, l1, 2, u1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, w1, 2, l1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, w1]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, w1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1, 2, w1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1, 2, v]; rw [Finset.sum_comm]
        conv_lhs => enter [2, i, 2, u1, 2, v, 2, l1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ u₁, ∑ v, ∑ l₁, ∑ l, c i * (∑ v₁, S w (u₁, v₁) * rV i v₁ v) * lL i l' l₁ * R' (v, l₁) (l, u') *
        R (u₁, l) (l₀, u) := by simp only [eS]
    _ = ∑ u₁, ∑ v₁, ∑ l, S w (u₁, v₁) * (∑ i, c i * ∑ v, ∑ l₁, rV i v₁ v * lL i l' l₁ * R' (v, l₁) (l, u')) *
        R (u₁, l) (l₀, u) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, i, 2, v, 2, l1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, i, 2, v]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, v1, 2, i, 2, v]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, v1, 2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, u1, 2, v1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [eR']

end Middle

end SymPlGH.Paper.Section15Steps
