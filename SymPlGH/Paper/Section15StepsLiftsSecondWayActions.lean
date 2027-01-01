module

public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange
public import SymPlGH.Paper.Section15StepsLiftsTwistedLeft

/-!
# Section 15.11, Lemma 15.43(iv) ((8b)): the two actions of the list algebra, blockwise, and the right action
# carried by `ψ`

A passage `c` of a wire `D` through `𝒩 ⊗ Y` commutes with the left action of the list algebra, `D` passing the list
by `ρ`, exactly when each block satisfies `c_{ab} l(e_g) = ∑_{k, g'} ρ_{kb}(g', g) l(e_{g'}) c_{ak}`; and with the right
action when `c_{ab} r(e_g) = ∑_{k, g'} ρ_{ak}(g', g) r(e_{g'}) c_{kb}`.

For the lift of an object `X` at a place, whose passage through the host commutes with the right action, the list
passing `X` by `ρ`, the padding `ψ : X^♮ ⊗_𝒩 H → H ⊗ X` carries the right action on `H` in the same way:
`ψ_a (1 ⊗ r(e_g)) = ∑_{k, g'} ρ_{ak}(g', g) r(e_{g'}) ψ_k`, `ψ_a` the row of `ψ` at the letter `a` of `X`.

* `commutesPass_leftAct_iff_blocks`, `commutesPass_rightAct_iff_blocks`: the two criteria.
* `psiRow`, `psi_right_forward`: the right action carried by `ψ`.
* `padZ_left`, `padZ_right`: the left action on `M` and the right action on `H` pass the padding
  `(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)` when `φ` and `ψ` carry them.
* `realPad_adjLeft`, `realPad_adjRight`, `realPad_adjoint_adjLeft`, `realPad_adjoint_adjRight`: the realised padding
  `ρ⁺` carries the two actions.
* `secondPass_actions` (Lemma 15.48, (10d)): the second way commutes with the two actions of the list algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {Y Dw : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Dw] [DecidableEq Dw]

/-- **The left action passes a passage blockwise.** -/
theorem commutesPass_leftAct_iff_blocks (ρ : Matrix (F.Tup sort × Dw) (Dw × F.Tup sort) ℂ)
    (c : Matrix ((F.Tup sort × Y) × Dw) (Dw × (F.Tup sort × Y)) ℂ) :
    CommutesPass (successiveCarrierPassage ρ c) c (leftActMap (F := F) sort Y) ↔
      ∀ a b g, passageBlock c a b * adjLeft (Y := Y) F sort (Pi.single g 1) =
        ∑ k, ∑ g', passageBlock ρ k b g' g • (adjLeft (Y := Y) F sort (Pi.single g' 1) * passageBlock c a k) := by
  rw [commutesPass_iff_block]
  have key : ∀ (a b : Dw) (g : F.Tup sort) (x y : F.Tup sort × Y), (passageBlock c a b * leftActMap (F := F) sort Y) x (g, y) =
      (passageBlock c a b * adjLeft (Y := Y) F sort (Pi.single g 1)) x y := by
    intro a b g x y
    simp only [Matrix.mul_apply, leftActMap, Matrix.of_apply]
  have key2 : ∀ (a b : Dw) (g : F.Tup sort) (x y : F.Tup sort × Y), (leftActMap (F := F) sort Y * passageBlock (successiveCarrierPassage ρ c) a b) x (g, y) =
      (∑ k, ∑ g', passageBlock ρ k b g' g • (adjLeft (Y := Y) F sort (Pi.single g' 1) * passageBlock c a k)) x y := by
    intro a b g x y
    rw [passageBlock_successiveCarrierPassage]
    simp only [Matrix.mul_apply, leftActMap, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
    conv_lhs => enter [2, g', 2, z]; rw [Finset.sum_comm]
    conv_lhs => enter [2, g']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun y' _ => ?_
    ring
  constructor
  · intro h a b g
    ext x y
    rw [← key, h a b, key2]
  · intro h a b
    ext x ⟨g, y⟩
    rw [key, h a b g, key2]

/-- **The right action passes a passage blockwise.** -/
theorem commutesPass_rightAct_iff_blocks (P : F.Carrier Y) (ρ : Matrix (F.Tup sort × Dw) (Dw × F.Tup sort) ℂ)
    (c : Matrix ((F.Tup sort × Y) × Dw) (Dw × (F.Tup sort × Y)) ℂ) :
    CommutesPass (successiveCarrierPassage c ρ) c (rightActMap (F := F) sort P) ↔
      ∀ a b g, passageBlock c a b * adjRight F sort P (Pi.single g 1) =
        ∑ k, ∑ g', passageBlock ρ a k g' g • (adjRight F sort P (Pi.single g' 1) * passageBlock c k b) := by
  rw [commutesPass_iff_block]
  have key : ∀ (a b : Dw) (g : F.Tup sort) (x y : F.Tup sort × Y), (passageBlock c a b * rightActMap (F := F) sort P) x (y, g) =
      (passageBlock c a b * adjRight F sort P (Pi.single g 1)) x y := by
    intro a b g x y
    simp only [Matrix.mul_apply, rightActMap, Matrix.of_apply]
  have key2 : ∀ (a b : Dw) (g : F.Tup sort) (x y : F.Tup sort × Y), (rightActMap (F := F) sort P * passageBlock (successiveCarrierPassage c ρ) a b) x (y, g) =
      (∑ k, ∑ g', passageBlock ρ a k g' g • (adjRight F sort P (Pi.single g' 1) * passageBlock c k b)) x y := by
    intro a b g x y
    rw [passageBlock_successiveCarrierPassage]
    simp only [Matrix.mul_apply, rightActMap, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
    conv_lhs => enter [2, z, 2, y']; rw [Finset.sum_comm]
    conv_lhs => enter [2, z]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, k, 2, z]; rw [Finset.sum_comm]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun y' _ => ?_
    ring
  constructor
  · intro h a b g
    ext x y
    rw [← key, h a b, key2]
  · intro h a b
    ext x ⟨y, g⟩
    rw [key, h a b g, key2]

end Generic

/-- **A block of a passage conjugated by maps of the passed wire.** -/
theorem passageBlock_conj_maps {A₁ A₂ Xo : Type} [Fintype A₂] [Fintype Xo] [DecidableEq Xo]
    (A : Matrix A₁ A₂ ℂ) (c : Matrix (A₂ × Xo) (Xo × A₂) ℂ) (B : Matrix A₂ A₁ ℂ) (a d : Xo) :
    passageBlock ((A ⊗ₖ (1 : Matrix Xo Xo ℂ)) * c * ((1 : Matrix Xo Xo ℂ) ⊗ₖ B)) a d =
      A * passageBlock c a d * B := by
  ext x y
  simp only [passageBlock, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

section HostGeneric

variable {Mm Hh L Xo : Type} [Fintype Mm] [DecidableEq Mm] [Fintype Hh] [DecidableEq Hh] [Fintype L]
  [DecidableEq L] [Fintype Xo] [DecidableEq Xo]

/-- The passage `(1 ⊗ ψ)(φ ⊗ 1) : X ⊗ M ⊗ H → M ⊗ H ⊗ X` made of two paddings. -/
def hostPassOf (ψ : Matrix (Hh × Xo) (L × Hh) ℂ) (φ : Matrix (Mm × L) (Xo × Mm) ℂ) :
    Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ :=
  ((1 : Matrix Mm Mm ℂ) ⊗ₖ ψ).submatrix (Equiv.prodAssoc Mm Hh Xo) id *
    (φ ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (Equiv.prodAssoc Mm L Hh).symm (Equiv.prodAssoc Xo Mm Hh).symm

/-- The row of `ψ` at a letter `a`. -/
def psiRowOf (ψ : Matrix (Hh × Xo) (L × Hh) ℂ) (a : Xo) : Matrix Hh (L × Hh) ℂ := Matrix.of fun h p => ψ (h, a) p

theorem hostPassOf_entry (ψ : Matrix (Hh × Xo) (L × Hh) ℂ) (φ : Matrix (Mm × L) (Xo × Mm) ℂ) (a d : Xo)
    (m' m : Mm) (h' h : Hh) :
    passageBlock (hostPassOf ψ φ) a d (m', h') (m, h) = ∑ x, ψ (h', a) (x, h) * φ (m', x) (d, m) := by
  simp only [hostPassOf, passageBlock, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, Finset.sum_ite_irrel]

theorem hostPassOf_mul_right (ψ : Matrix (Hh × Xo) (L × Hh) ℂ) (φ : Matrix (Mm × L) (Xo × Mm) ℂ) (B : Matrix Hh Hh ℂ)
    (a d : Xo) (m' m : Mm) (h' h : Hh) :
    (passageBlock (hostPassOf ψ φ) a d * ((1 : Matrix Mm Mm ℂ) ⊗ₖ B)) (m', h') (m, h) =
      ∑ x, φ (m', x) (d, m) * (psiRowOf ψ a * ((1 : Matrix L L ℂ) ⊗ₖ B)) h' (x, h) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hostPassOf_entry, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, psiRowOf, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₀ _ => by ring

theorem hostPassOf_mul_left (ψ : Matrix (Hh × Xo) (L × Hh) ℂ) (φ : Matrix (Mm × L) (Xo × Mm) ℂ) (B : Matrix Hh Hh ℂ)
    (k d : Xo) (m' m : Mm) (h' h : Hh) :
    (((1 : Matrix Mm Mm ℂ) ⊗ₖ B) * passageBlock (hostPassOf ψ φ) k d) (m', h') (m, h) =
      ∑ x, φ (m', x) (d, m) * (B * psiRowOf ψ k) h' (x, h) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hostPassOf_entry, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, psiRowOf, Matrix.mul_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₀ _ => by ring

/-- **A vector killed by `φ` on every input is zero**, when `A = (1 ⊗ φ^*)(Ω ⊗ 1)` is a nonzero multiple of an
isometry. -/
theorem eq_zero_of_phi_kills (φ : Matrix (Mm × L) (Xo × Mm) ℂ) (Ω : Hh × Mm → ℂ)
    (A : Matrix (Hh × (Xo × Mm)) L ℂ) (hA : ∀ r x, A r x = ∑ m', Ω (r.1, m') * star (φ (m', x) r.2))
    (lam : ℂ) (hgram : Aᴴ * A = lam • 1) (hlam : lam ≠ 0) (v : L → ℂ)
    (hv : ∀ d m' m, ∑ x, φ (m', x) (d, m) * v x = 0) : v = 0 := by
  have hAw : A *ᵥ (star v) = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, hA, Finset.sum_mul, Pi.star_apply, Pi.zero_apply]
    rw [Finset.sum_comm]
    have : ∀ m', ∑ x, Ω (r.1, m') * star (φ (m', x) r.2) * star (v x) = Ω (r.1, m') * star (∑ x, φ (m', x) r.2 * v x) := by
      intro m'
      simp only [star_sum, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp only [this, hv r.2.1 _ r.2.2, star_zero, mul_zero, Finset.sum_const_zero]
  have h2 : (Aᴴ * A) *ᵥ (star v) = 0 := by rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero]
  rw [hgram, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have h3 : star v = 0 := (smul_eq_zero.mp h2).resolve_left hlam
  have h4 := congrArg star h3
  rwa [star_star, star_zero] at h4

end HostGeneric

section Rows

variable {Mt Ut Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut] [Fintype Lt]
  [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]

/-- The row of a map out of `Z ⊗ X` at a letter `a` of `X`. -/
def passRowAt {Zo W : Type} (A : Matrix (Zo × Xo) W ℂ) (a : Xo) : Matrix Zo W ℂ := Matrix.of fun z w => A (z, a) w

/-- The column of a map into `X ⊗ Z` at a letter `d` of `X`. -/
def passColAt {Zi W : Type} (B : Matrix W (Xo × Zi) ℂ) (d : Xo) : Matrix W Zi ℂ := Matrix.of fun w z => B w (d, z)

/-- The column of `φ` at a letter `d`: `φ_d : M → M ⊗ X^♮`. -/
def phiCol (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (d : Xo) : Matrix (Mt × Lt) Mt ℂ := passColAt φ d

theorem passageBlock_mul3 {Z W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] (A : Matrix (Z × Xo) W₁ ℂ) (C : Matrix W₁ W₂ ℂ)
    (B : Matrix W₂ (Xo × Z) ℂ) (a d : Xo) : passageBlock (A * C * B) a d = passRowAt A a * C * passColAt B d := by
  ext x y
  simp only [passageBlock, passRowAt, passColAt, Matrix.mul_apply, Matrix.of_apply]

theorem rowAt_kron_one_mul {Z Z' W : Type} [Fintype Z'] (Dm : Matrix Z Z' ℂ) (A : Matrix (Z' × Xo) W ℂ) (a : Xo) :
    passRowAt ((Dm ⊗ₖ (1 : Matrix Xo Xo ℂ)) * A) a = Dm * passRowAt A a := by
  ext x y
  simp only [passRowAt, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem rowAt_mul {Z W W' : Type} [Fintype W] (A : Matrix (Z × Xo) W ℂ) (C : Matrix W W' ℂ) (a : Xo) :
    passRowAt (A * C) a = passRowAt A a * C := by
  ext x y
  simp only [passRowAt, Matrix.mul_apply, Matrix.of_apply]

theorem colAt_padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (d : Xo) :
    passColAt (padA4 (Ut := Ut) (Ht := Ht) φ) d =
      (phiCol φ d ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  simp only [passColAt, phiCol, padA4, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id,
    Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]

theorem rowAt_padA2 (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (a : Xo) (Ph : Matrix Ht Ht ℂ) :
    passRowAt (padA2 (Mt := Mt) (Ut := Ut) (ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph))) a =
      passRowAt (padA2 (Mt := Mt) (Ut := Ut) ψ) a *
        ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph))) := by
  rw [← rowAt_mul, padA2_legH]

/-- The row of `1 ⊗ 1 ⊗ ψ` at `a` is `1 ⊗ 1 ⊗ ψ_a`. -/
theorem rowAt_padA2_eq (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (a : Xo) :
    passRowAt (padA2 (Mt := Mt) (Ut := Ut) ψ) a =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ psiRowOf ψ a)).submatrix (Equiv.prodAssoc Mt Ut Ht) id := by
  ext ⟨⟨m, u⟩, h⟩ ⟨m', u', l', h'⟩
  simp only [passRowAt, psiRowOf, padA2, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id,
    Equiv.trans_apply, Equiv.prodAssoc_apply]

theorem kron_finset_sum_right {ι A B A' B' : Type} (t : Finset ι) (Z : Matrix A' B' ℂ) (f : ι → Matrix A B ℂ) :
    Z ⊗ₖ (∑ i ∈ t, f i) = ∑ i ∈ t, (Z ⊗ₖ f i) := by
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem psiRowOf_mul (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (Ph : Matrix Ht Ht ℂ) (a : Xo) :
    psiRowOf (ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph)) a = psiRowOf ψ a * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph) := by
  ext h p
  simp only [psiRowOf, Matrix.of_apply, Matrix.mul_apply]

theorem kron_assoc_rows (B : Matrix Ht Ht ℂ) (Q : Matrix Ht (Lt × Ht) ℂ) :
    ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ (B * Q))).submatrix (Equiv.prodAssoc Mt Ut Ht) id =
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ B) *
        ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ Q)).submatrix (Equiv.prodAssoc Mt Ut Ht) id := by
  ext ⟨⟨m, u⟩, h⟩ ⟨m', u', l', h'⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id,
    Equiv.prodAssoc_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.mul_sum]
  by_cases hm : m = m' <;> by_cases hu : u = u' <;> simp [hm, hu]

/-- **The left action on `M` passes the padding**, when `φ` carries it with the list passing the object by `w`. -/
theorem padZ_left {Ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ} {Yp : Matrix (Ut × Lt) (Lt × Ut) ℂ}
    {Φ : Matrix (Mt × Lt) (Xo × Mt) ℂ} {ι : Type} [Fintype ι] (ℓ : ι → Matrix Mt Mt ℂ)
    (w : Xo → Xo → ι → ι → ℂ)
    (hφ : ∀ d i, phiCol Φ d * ℓ i = ∑ k, ∑ i', w k d i' i • ((ℓ i' ⊗ₖ (1 : Matrix Lt Lt ℂ)) * phiCol Φ k))
    (a d : Xo) (i : ι) :
    passageBlock (padA2 (Mt := Mt) (Ut := Ut) Ψ * padA3 (Mt := Mt) (Ht := Ht) Yp * padA4 (Ut := Ut) (Ht := Ht) Φ) a d *
        ((ℓ i ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) =
      ∑ k, ∑ i', w k d i' i • (((ℓ i' ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
        passageBlock (padA2 (Mt := Mt) (Ut := Ut) Ψ * padA3 (Mt := Mt) (Ht := Ht) Yp *
          padA4 (Ut := Ut) (Ht := Ht) Φ) a k) := by
  have hrow : ∀ i', passRowAt (padA2 (Mt := Mt) (Ut := Ut) Ψ) a * (ℓ i' ⊗ₖ (1 : Matrix (Ut × (Lt × Ht)) (Ut × (Lt × Ht)) ℂ)) =
      ((ℓ i' ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) * passRowAt (padA2 (Mt := Mt) (Ut := Ut) Ψ) a := by
    intro i'
    rw [← rowAt_mul, ← legM_padA2, rowAt_kron_one_mul]
  simp only [passageBlock_mul3, colAt_padA4]
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hφ]
  simp only [sum_kronecker_right, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => ?_
  congr 1
  rw [show ((((ℓ i' ⊗ₖ (1 : Matrix Lt Lt ℂ)) * phiCol Φ k) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) =
      (((ℓ i' ⊗ₖ (1 : Matrix Lt Lt ℂ)) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
        ((phiCol Φ k ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (passRowAt _ a), ← legM_padA3, ← Matrix.mul_assoc, hrow]
  simp only [Matrix.mul_assoc]

/-- **The right action on `H` passes the padding**, when `ψ` carries it with the list passing the object by `w`. -/
theorem padZ_right {Ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ} {Yp : Matrix (Ut × Lt) (Lt × Ut) ℂ}
    {Φ : Matrix (Mt × Lt) (Xo × Mt) ℂ} {ι : Type} [Fintype ι] (r : ι → Matrix Ht Ht ℂ)
    (w : Xo → Xo → ι → ι → ℂ)
    (hψ : ∀ a i, psiRowOf Ψ a * ((1 : Matrix Lt Lt ℂ) ⊗ₖ r i) = ∑ k, ∑ i', w a k i' i • (r i' * psiRowOf Ψ k))
    (a d : Xo) (i : ι) :
    passageBlock (padA2 (Mt := Mt) (Ut := Ut) Ψ * padA3 (Mt := Mt) (Ht := Ht) Yp * padA4 (Ut := Ut) (Ht := Ht) Φ) a d *
        ((1 : Matrix (Mt × Ut) (Mt × Ut) ℂ) ⊗ₖ r i) =
      ∑ k, ∑ i', w a k i' i • (((1 : Matrix (Mt × Ut) (Mt × Ut) ℂ) ⊗ₖ r i') *
        passageBlock (padA2 (Mt := Mt) (Ut := Ut) Ψ * padA3 (Mt := Mt) (Ht := Ht) Yp *
          padA4 (Ut := Ut) (Ht := Ht) Φ) k d) := by
  simp only [passageBlock_mul3, colAt_padA4]
  rw [Matrix.mul_assoc (passRowAt (padA2 (Mt := Mt) (Ut := Ut) Ψ) a * padA3 (Mt := Mt) (Ht := Ht) Yp)]
  rw [show ((phiCol Φ d ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
        ((1 : Matrix (Mt × Ut) (Mt × Ut) ℂ) ⊗ₖ r i) =
      (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ r i) *
        ((phiCol Φ d ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_kronecker_one]]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (padA3 Yp), padA3_legH, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← rowAt_padA2, rowAt_padA2_eq, psiRowOf_mul, hψ]
  simp only [kron_finset_sum_right, Matrix.kronecker_smul, submatrix_finsum, Matrix.submatrix_smul,
    kron_assoc_rows, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => ?_
  try rw [rowAt_padA2_eq]
  simp only [Pi.smul_apply]
  rw [kron_assoc_rows, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end Rows

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The row of `ψ` at a letter `a` of the passing object**: `ψ_a : X^♮ ⊗ H → H`. -/
def psiRow {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (a : Xo) :
    Matrix (G × strType q [false]) (Y.Λ.L × (G × strType q [false])) ℂ :=
  psiRowOf Y.Λ.ψ a

/-- The concatenation of the host carries the right action on `H`, on its adjoint side. -/
theorem hostConc_adjoint_adjRight (η : G → ℂ) :
    (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded [])) η =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η) *
      (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ := by
  set ε := strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl with hε
  have hco : ε * εᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hr := strConcatTo_adjRight (shoreKindCharts M) sort [true] [false] (padded []) rfl η
  have hgram : εᴴ * ε = balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ (shoreKindCharts M) sort [true] [false]
  have hc := balanceWith_commute_right (sort := sort)
    (rX := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
    (lX' := adjLeft (Y := strType q [false]) (shoreFamily M) sort)
    (A := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η)
    (fun η' => (adjLeft_adjRight_comm (shoreFamily M) sort _ η' η).symm)
  calc εᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded [])) η
      = εᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded [])) η * ε * εᴴ := by
        rw [Matrix.mul_assoc _ ε, hco, Matrix.mul_one]
    _ = εᴴ * ε * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η) * εᴴ := by
        rw [Matrix.mul_assoc εᴴ, ← hr, ← Matrix.mul_assoc]
    _ = ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η) * (εᴴ * ε * εᴴ) := by
        rw [hgram, ← hc, ← hgram]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, hco, Matrix.mul_one]

/-- **(8b), the right action carried by `ψ`**: for a lift whose passage through the host commutes with the right
action of the list algebra, the list passing the object by `ρ`, the rows of `ψ` satisfy
`ψ_a (1 ⊗ r(e_g)) = ∑_{k, g'} ρ_{ak}(g', g) r(e_{g'}) ψ_k` on `X^♮ ⊗ H`, when the cap of the leg is a nonzero multiple
of a coisometry and the leg `M` is cut by an idempotent. -/
theorem psi_right_forward {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (lam : ℂ)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (ρ : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage (cX []) ρ) (cX [])
      (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded []))))
    (a : Xo) (g : G) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock ρ a k g' g •
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g' 1) * psiRow Y k) := by
  set ε := strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl with hε
  have hb := (commutesPass_rightAct_iff_blocks _ ρ (cX [])).1 hR
  -- the blocks of the passage through the host, read on `M ⊗ H`
  have hK : ∀ d, passageBlock (liftHostPass cX) a d *
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock ρ a k g' g •
        (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g' 1)) *
          passageBlock (liftHostPass cX) k d) := by
    intro d
    unfold liftHostPass
    simp only [passageBlock_conj_maps]
    rw [Matrix.mul_assoc, strConcatTo_adjRight (shoreKindCharts M) sort [true] [false] (padded []) rfl,
      ← Matrix.mul_assoc (εᴴ * passageBlock (cX []) a d), Matrix.mul_assoc εᴴ, hb a d g]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
    congr 1
    rw [← Matrix.mul_assoc εᴴ, hostConc_adjoint_adjRight]
    simp only [Matrix.mul_assoc]
  have hKe : liftHostPass cX = hostPassOf Y.Λ.ψ Y.Λ.φ := liftHostPass_eq Y hP
  rw [hKe] at hK
  set ψa := psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g 1)) with hψa
  set ψb := ∑ k, ∑ g', passageBlock ρ a k g' g •
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g' 1) * psiRow Y k) with hψb
  -- the two sides read through `φ`
  have hrel : ∀ (h' h : G × strType q [false]) d (m' m : G × strType q [true]),
      ∑ x, Y.Λ.φ (m', x) (d, m) * (ψa - ψb) h' (x, h) = 0 := by
    intro h' h d m' m
    simp only [hψa, hψb, psiRow]
    have e := congrFun (congrFun (hK d) (m', h')) (m, h)
    rw [hostPassOf_mul_right] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hostPassOf_mul_left] at e
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [e]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, k]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have hzero : ψa - ψb = 0 := by
    ext h' ⟨x, h⟩
    have := eq_zero_of_phi_kills Y.Λ.φ (capVec M sort pc) (liftEncoding Y) (fun r x => rfl) lam
      (liftEncoding_gram Y lam hgram hP) hlam (fun x => (ψa - ψb) h' (x, h)) (hrel h' h)
    exact congrFun this x
  exact sub_eq_zero.mp hzero

end Shores

section Second

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}

/-- **The realised padding carries the left action** on `M` to that on `T⁺`. -/
theorem realPad_adjLeft (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η * realPad M sort T ρ =
      realPad M sort T ρ * ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) := by
  unfold realPad
  rw [← Matrix.mul_assoc, padConc_adjLeft, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The realised padding carries the right action** on `H` to that on `T⁺`. -/
theorem realPad_adjRight (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η * realPad M sort T ρ =
      realPad M sort T ρ * ((1 : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η) := by
  unfold realPad
  rw [← Matrix.mul_assoc, padConc_adjRight, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The adjoint of the realised padding carries the left action** on `T⁺` to that on `M`. -/
theorem realPad_adjoint_adjLeft (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    (realPad M sort T ρ)ᴴ * adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η =
      ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) * (realPad M sort T ρ)ᴴ := by
  obtain ⟨η', h1, h2⟩ := adjLeft_star (Y := strType q (padded T)) (shoreFamily M) sort η
  have h3 : (adjLeft (Y := strType q [true]) (shoreFamily M) sort η')ᴴ =
      adjLeft (Y := strType q [true]) (shoreFamily M) sort η := by
    rw [adjLeft, conjTranspose_kronecker, conjTranspose_one, ← h1, conjTranspose_conjTranspose]
  have e : adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η =
      (adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η')ᴴ := by
    rw [← h2, conjTranspose_conjTranspose]
  rw [e, ← conjTranspose_mul]
  have k : adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η' * realPad M sort T ρ =
      realPad M sort T ρ * ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η' ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) := by
    unfold realPad
    rw [← Matrix.mul_assoc, padConc_adjLeft, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [k, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, h3]

/-- The adjoint of a right action is the right action of one element, on every wire at once. -/
theorem adjRight_star_uniform (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) : ∃ η' : CodeFamily.Tup (shoreFamily M) sort → ℂ, ∀ (Y : Type) [Fintype Y] [DecidableEq Y]
    (Pc : (shoreFamily M).Carrier Y), (adjRight (shoreFamily M) sort Pc η)ᴴ = adjRight (shoreFamily M) sort Pc η' := by
  obtain ⟨η', h⟩ := listRight_star (shoreFamily M) sort η
  refine ⟨η', fun Y _ _ Pc => ?_⟩
  rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]

/-- **The adjoint of the realised padding carries the right action** on `T⁺` to that on `H`. -/
theorem realPad_adjoint_adjRight (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    (realPad M sort T ρ)ᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η =
      ((1 : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η) * (realPad M sort T ρ)ᴴ := by
  obtain ⟨η', h⟩ := adjRight_star_uniform (M := M) (sort := sort) η
  obtain ⟨η'', h'⟩ := adjRight_star_uniform (M := M) (sort := sort) η'
  have hb : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y),
      (adjRight (shoreFamily M) sort Pc η')ᴴ = adjRight (shoreFamily M) sort Pc η := by
    intro Y _ _ Pc
    rw [← h, conjTranspose_conjTranspose]
  have e : adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η =
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η')ᴴ := (hb _ _).symm
  rw [e, ← conjTranspose_mul]
  have k : adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded T)) η' * realPad M sort T ρ =
      realPad M sort T ρ * ((1 : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η') := by
    unfold realPad
    rw [← Matrix.mul_assoc, padConc_adjRight, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [k, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hb]

/-- **Lemma 15.48 ((10d)), the second way commutes with the two actions of the list algebra**, the fine class
passing the list by `ρ_L`: when the padding `φ_P` of the lift of the letter carries the left action on `M` and `ψ_P`
the right action on `H`, both with the list passing the letter by `ρ_L` ((8b), the forward squares), the passage
`ν_Y⁻¹ (ρ_Y⁺ ⊗ 1) c^Z_D (1 ⊗ ρ_Y⁺*)` commutes with the left and the right action on `T_Y⁺`. -/
theorem secondPass_actions {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {Yo : Type} [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo) (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (ρL : Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hφ : ∀ (k₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort),
      phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k₀) * adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g 1) =
        ∑ k, ∑ g', passageBlock ρL k k₀ g' g •
          ((adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g' 1) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
            phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k)))
    (hψ : ∀ (a₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort),
      psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm a₀) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g 1)) =
        ∑ k, ∑ g', passageBlock ρL a₀ k g' g •
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g' 1) *
            psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm k))) :
    CommutesPass (successiveCarrierPassage ρL (secondPass Y n ρ ν b Pw ρP νP)) (secondPass Y n ρ ν b Pw ρP νP)
        (leftActMap (F := shoreFamily M) sort (strType q (padded (realPow n)))) ∧
      CommutesPass (successiveCarrierPassage (secondPass Y n ρ ν b Pw ρP νP) ρL) (secondPass Y n ρ ν b Pw ρP νP)
        (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded (realPow n)))) := by
  set e := letterEquiv (d := d) b with he
  set Zs := padA2 (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (Ut := Y.Λ.L) Pw.Λ.ψ *
    padA3 (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (liftCross Y Pw 1 ρP νP)ᴴ *
    padA4 (Ut := Y.Λ.L) (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) Pw.Λ.φ with hZs
  set Rp := realPad M sort (realPow n) ρ with hRp
  have hblk : ∀ a b', passageBlock (secondPass Y n ρ ν b Pw ρP νP) a b' =
      ((ν : ℂ)⁻¹) • (Rp * passageBlock Zs (e.symm a) (e.symm b') * Rpᴴ) := by
    intro a b'
    unfold secondPass secondPassZ
    rw [passageBlock_smul, passageBlock_conj_maps]
    rfl
  constructor
  · rw [commutesPass_leftAct_iff_blocks]
    intro a b' g
    have hφ' : ∀ (d' : stringWire d [(b, false)]) (g₀ : CodeFamily.Tup (shoreFamily M) sort),
        phiCol Pw.Λ.φ d' * adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g₀ 1) =
          ∑ k, ∑ g', passageBlock ρL (e k) (e d') g' g₀ •
            ((adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g' 1) ⊗ₖ
              (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * phiCol Pw.Λ.φ k) := by
      intro d' g₀
      have h := hφ (e d') g₀
      rw [Equiv.symm_apply_apply] at h
      rw [h, ← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
    have hz := padZ_left (Ψ := Pw.Λ.ψ) (Yp := (liftCross Y Pw 1 ρP νP)ᴴ) (Φ := Pw.Λ.φ) (Ut := Y.Λ.L)
      (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (fun g₀ => adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g₀ 1))
      (fun k d' g' g₀ => passageBlock ρL (e k) (e d') g' g₀) hφ' (e.symm a) (e.symm b') g
    simp only [Equiv.apply_symm_apply] at hz
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc _ Rpᴴ, hRp, realPad_adjoint_adjLeft, ← hRp,
      ← Matrix.mul_assoc _ _ Rpᴴ, Matrix.mul_assoc Rp, hz]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, smul_comm]
    congr 1
    rw [Matrix.mul_smul, ← Matrix.mul_assoc Rp, hRp, ← realPad_adjLeft, ← hRp]
    simp only [hZs, Matrix.mul_assoc]
  · rw [commutesPass_rightAct_iff_blocks]
    intro a b' g
    have hψ' : ∀ (a' : stringWire d [(b, false)]) (g₀ : CodeFamily.Tup (shoreFamily M) sort),
        psiRowOf Pw.Λ.ψ a' * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g₀ 1)) =
          ∑ k, ∑ g', passageBlock ρL (e a') (e k) g' g₀ •
            (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g' 1) *
              psiRowOf Pw.Λ.ψ k) := by
      intro a' g₀
      have h := hψ (e a') g₀
      rw [Equiv.symm_apply_apply] at h
      rw [h, ← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
    have hz := padZ_right (Ψ := Pw.Λ.ψ) (Yp := (liftCross Y Pw 1 ρP νP)ᴴ) (Φ := Pw.Λ.φ) (Ut := Y.Λ.L)
      (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true])
      (fun g₀ => adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g₀ 1))
      (fun a' k g' g₀ => passageBlock ρL (e a') (e k) g' g₀) hψ' (e.symm a) (e.symm b') g
    simp only [Equiv.apply_symm_apply] at hz
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc _ Rpᴴ, hRp, realPad_adjoint_adjRight, ← hRp,
      ← Matrix.mul_assoc _ _ Rpᴴ, Matrix.mul_assoc Rp, hz]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, smul_comm]
    congr 1
    rw [Matrix.mul_smul, ← Matrix.mul_assoc Rp, hRp, ← realPad_adjRight, ← hRp]
    simp only [hZs, Matrix.mul_assoc]

end Second

section SecondPsi

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **The right action carried by `ψ_P`, read at the fine wire of the letter**: the hypothesis `hψ` of
`secondPass_actions`, with `ρ_L` the passage of the list read through `letterEquiv`. -/
theorem secondPass_psi_hyp {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (lam : ℂ)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (ρS : Matrix (CodeFamily.Tup (shoreFamily M) sort × stringWire d [(b, false)]) (stringWire d [(b, false)] × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hR : CommutesPass (successiveCarrierPassage (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP)
        [] [(b, false)]) ρS) (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
      (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded []))))
    (a₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort) :
    psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm a₀) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock (ρS.submatrix (fun p => (p.1, (letterEquiv (d := d) b).symm p.2))
          (fun p => ((letterEquiv (d := d) b).symm p.1, p.2))) a₀ k g' g •
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g' 1) *
          psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm k)) := by
  have h := psi_right_forward Pw hP lam hgram hlam ρS hR ((letterEquiv (d := d) b).symm a₀) g
  simp only [psiRow] at h
  rw [h, ← (letterEquiv (d := d) b).symm.sum_comp]
  rfl

end SecondPsi

section SecondHost

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- The passage of the fine classes of the side `b` through the list wire, of a wire that they pass. -/
def finePassRhoOf {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : (b : Bool) →
    Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ
  | false => W.ρL
  | true => W.ρR

/-- The two actions of a wire that the fine classes pass, for the side `b`. -/
theorem finePass_actions_of {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (b : Bool) :
    CommutesPass (successiveCarrierPassage (finePassRhoOf W b) (finePassOf W b)) (finePassOf W b)
        (leftActMap (F := shoreFamily M) sort (strType q T)) ∧
      CommutesPass (successiveCarrierPassage (finePassOf W b) (finePassRhoOf W b)) (finePassOf W b)
        (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) := by
  cases b
  · exact W.actionsL
  · exact W.actionsR

/-- A passage of the list read on the string of one letter. -/
def hostLetterRho (b : Bool) (ρL : Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ) :
    Matrix (CodeFamily.Tup (shoreFamily M) sort × stringWire d [(b, false)]) (stringWire d [(b, false)] × CodeFamily.Tup (shoreFamily M) sort) ℂ :=
  ρL.submatrix (fun p => (p.1, letterEquiv (d := d) b p.2)) (fun p => (letterEquiv (d := d) b p.1, p.2))

/-- **The passage of one fine letter through the host commutes with the two actions**, the list passing the letter
by the passage of the host: the host passage `c_{D,E}` is the passage of the fine classes through `E = (V Vᵛ)^c`,
cut by the projection of the place, which is central. -/
theorem cutLetter_actions {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (hpc : IsPlace M sort pc) (b : Bool) :
    CommutesPass (successiveCarrierPassage (hostLetterRho b (finePassRhoOf (FP []) b))
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]))
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (leftActMap (F := shoreFamily M) sort (strType q (padded []))) ∧
      CommutesPass (successiveCarrierPassage
          (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
          (hostLetterRho b (finePassRhoOf (FP []) b)))
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded []))) := by
  obtain ⟨-, -, hcen⟩ := isPlace_facts hpc
  set e := letterEquiv (d := d) b with he
  set c := finePassOf (FP []) b with hc
  set Q := returning (shoreKindCharts M) sort pc (padded []) with hQ
  have hblk : ∀ a b' : stringWire d [(b, false)],
      passageBlock (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]) a b' =
        passageBlock c (e a) (e b') * Q := by
    intro a b'
    ext x y
    simp only [passageBlock, cutStringThrough, stringThrough]
    erw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [cutStringThrough, stringThrough, stringPass, letterPass, passageBlock, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, successiveCablePassage, Fintype.sum_prod_type, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Bool.false_eq_true, ite_false,
      Fintype.univ_punit, Finset.sum_singleton, Prod.mk.injEq, and_true]
    rfl
  have hQl : ∀ η, Q * adjLeft (Y := strType q (padded [])) (shoreFamily M) sort η =
      adjLeft (Y := strType q (padded [])) (shoreFamily M) sort η * Q := by
    intro η
    simp only [hQ, returning, returnProj, Matrix.mul_assoc]
    rw [← adjLeft_adjRight_comm, ← Matrix.mul_assoc, ← adjLeft_mul, hcen, adjLeft_mul, Matrix.mul_assoc]
  have hQr : ∀ η, Q * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded [])) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded [])) η * Q := by
    intro η
    simp only [hQ, returning, returnProj, Matrix.mul_assoc]
    rw [← adjRight_mul, ← hcen, adjRight_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjLeft_adjRight_comm]
  obtain ⟨hL, hR⟩ := finePass_actions_of (FP []) b
  rw [commutesPass_leftAct_iff_blocks] at hL
  rw [commutesPass_rightAct_iff_blocks] at hR
  constructor
  · rw [commutesPass_leftAct_iff_blocks]
    intro a b' g
    rw [hblk, Matrix.mul_assoc, hQl, ← Matrix.mul_assoc, hL, Matrix.sum_mul, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc]
    rfl
  · rw [commutesPass_rightAct_iff_blocks]
    intro a b' g
    rw [hblk, Matrix.mul_assoc, hQr, ← Matrix.mul_assoc, hR, Matrix.sum_mul, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc]
    rfl

/-- **The left action carried by `φ_P`, read at the fine wire of the letter** (Lemma 15.43(iv)): the hypothesis
`hφ` of `secondPass_actions`, from the forward square of `φ`. -/
theorem secondPass_phi_hyp {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (ρL : Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hR : CommutesPass (successiveCarrierPassage (hostLetterRho b ρL)
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]))
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (leftActMap (F := shoreFamily M) sort (strType q (padded []))))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (k₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort) :
    phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k₀) * adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g 1) =
      ∑ k, ∑ g', passageBlock ρL k k₀ g' g •
        ((adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g' 1) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
          phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k)) := by
  have h := phi_leftAct_forward Pw (hostLetterRho b ρL) hR lam hlam hgram hP hQ ((letterEquiv (d := d) b).symm k₀) g
  have e1 : ∀ x, phiCol Pw.Λ.φ x = Pw.Λ.φ.submatrix id (fun m₀ => (x, m₀)) := fun x => rfl
  simp only [e1]
  rw [h, ← (letterEquiv (d := d) b).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
  simp only [hostLetterRho, passageBlock, Matrix.submatrix_apply, Equiv.apply_symm_apply]

/-- **The right action carried by `ψ_P`, read at the fine wire of the letter**: the hypothesis `hψ` of
`secondPass_actions`, from `psi_right_forward`. -/
theorem secondPass_psi_hyp_of {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (ρL : Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hR : CommutesPass (successiveCarrierPassage
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]) (hostLetterRho b ρL))
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier (padded []))))
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (lam : ℂ)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (a₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort) :
    psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm a₀) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock ρL a₀ k g' g •
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single g' 1) *
          psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm k)) := by
  rw [secondPass_psi_hyp b Pw hP lam hgram hlam (hostLetterRho b ρL) hR a₀ g]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
  simp only [hostLetterRho, passageBlock, Matrix.submatrix_apply, Equiv.apply_symm_apply]

end SecondHost

end SymPlGH.Paper.Section15Steps
