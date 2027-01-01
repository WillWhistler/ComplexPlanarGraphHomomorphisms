module

public import SymPlGH.Evaluation.Ordinary.StructuralAlphabet
public import SymPlGH.Evaluation.Ordinary.Host
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The odd strand in class coordinates

See Section 17. For a
chosen nonzero odd field `f` the odd strand `X` is presented on the even word `A A` by
`j(x) = T* vec(x f*) / ‖f‖`. With `φ = U f̄ / ‖f‖`, a unit vector, this is
`j e_C = e_C ⊗ (S̄(C, ·) φ)` (`oddIso`); the oriented dual `Xᵛ` is presented on the reversed word by
the conjugate (`oddDualIso`). Both are isometries.

The roles of the odd strand are compressions of maps between even words:
* the cups and caps of the oriented duality, with one class label, of the nested cup and COPY
  (`cup_compress`, `cap_compress`, `capDual_compress`); the cup `A → Xᵛ X` is the left action on
  `Xᵛ` (an extra generator, the mirror of the right action on `X`) applied to the pure nested cup
  (`cupDualPlane_compress`, `cupDualPlane_generated`, `nestedCupDual_compress`);
* the split on `Xᵛ`, of COPY on its class strand (`splitDual_compress`), and the left action on
  `X`, of the COPY product on its class strand (`leftAct_compress`);
* the edge `U` on `X`, of left multiplication by `U` in host coordinates (`edge_compress`), which
  is the host product `m = (μ ⊗ μ)(1 ⊗ R* ⊗ 1)` with the host state `T* vec U = R* Ω_A`
  (`edgeTilde_eq_hostMul`); on `Xᵛ`, of its mirror (`edgeDual_compress`);
* the split on `X`, of its own tilde `j split j*` (`split_compress`), a star around its class
  vertex (`splitTilde_apply`).
The range projection `j j*` is the host product with the field state `T* vec Q_f`, that is right
multiplication by `Q_f` in host coordinates (`oddIso_range`); the range of the dual presentation is
its mirror (`oddDualIso_range`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ)

/-- The presenting isometry of the odd strand: `j e_C = e_C ⊗ (S̄(C, ·) φ)`. -/
def oddIso : Matrix (Fin n × Fin n) (Fin n) ℂ :=
  fun p C => if p.1 = C then star (D.H C p.2) * φ p.2 else 0

/-- The presenting isometry of the oriented dual on the reversed word: the conjugate of `j`. -/
def oddDualIso : Matrix (Fin n × Fin n) (Fin n) ℂ :=
  fun p C => if p.2 = C then D.H C p.1 * star (φ p.1) else 0

/-- The class-diagonal map `e_C ↦ e_C ⊗ e_C` (COPY in class coordinates: the cups with one
class label and the splits). -/
def classCopy : Matrix (Fin n × Fin n) (Fin n) ℂ := fun p C => if p.1 = C ∧ p.2 = C then 1 else 0

/-- The class pairing `e_C ⊗ e_D ↦ [C = D]`. -/
def classCap : Matrix Unit (Fin n × Fin n) ℂ := fun _ p => if p.1 = p.2 then 1 else 0

/-- The tilde of the split on `X`: `j split j*`. -/
def splitTilde : Matrix ((Fin n × Fin n) × Fin n) (Fin n × Fin n) ℂ :=
  (oddIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * (oddIso D φ)ᴴ

/-- The left balanced action `A X → X` in class coordinates, `e_D ⊗ e_C ↦ [C = D] e_C`. -/
def classLeftAct : Matrix (Fin n) (Fin n × Fin n) ℂ :=
  fun C p => if p.1 = C ∧ p.2 = C then 1 else 0

/-- The pure class cup `1 ↦ Σ_C e_C ⊗ e_C`. -/
def classDiag : Matrix (Fin n × Fin n) Unit ℂ := fun p _ => if p.1 = p.2 then 1 else 0

/-- The tilde of the left action on `Xᵛ`, `jᵛ λ (1 ⊗ jᵛ)*`: the mirror of the right action on `X`
(`leftActDualTilde_mirror`). -/
def leftActDualTilde : Matrix (Fin n × Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
  oddDualIso D φ * classLeftAct (n := n) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddDualIso D φ)ᴴ

/-- The tilde of the odd cup `A → Xᵛ X`, `(jᵛ ⊗ j) Δ`. Its generated form is the left action on
`Xᵛ` applied to the pure nested cup (`cupDualPlane_generated`). -/
def cupDualPlane : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (Fin n) ℂ :=
  (oddDualIso D φ ⊗ₖ oddIso D φ) * classCopy (n := n)

variable {φ}

/-- Conjugation commutes with `if`. -/
theorem star_ite_odd {p : Prop} [Decidable p] (a b : ℂ) :
    star (if p then a else b) = if p then star a else star b := by
  split_ifs <;> rfl

section Unit

variable (hφ : ∑ b, star (φ b) * φ b = 1)
include hφ

/-- The squared norms of the columns of `j`. -/
theorem oddIso_col (C : Fin n) :
    ∑ b, star (star (D.H C b) * φ b) * (star (D.H C b) * φ b) = 1 := by
  rw [← hφ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_star]
  calc D.H C b * star (φ b) * (star (D.H C b) * φ b)
      = (D.H C b * star (D.H C b)) * (star (φ b) * φ b) := by ring
    _ = _ := by rw [D.entry_unit, one_mul]

/-- For a unit vector `φ`, each column of the dual odd embedding has norm one. -/
theorem oddDualIso_col (C : Fin n) :
    ∑ b, star (D.H C b * star (φ b)) * (D.H C b * star (φ b)) = 1 := by
  rw [← hφ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_star]
  calc star (D.H C b) * φ b * (D.H C b * star (φ b))
      = (D.H C b * star (D.H C b)) * (star (φ b) * φ b) := by ring
    _ = _ := by rw [D.entry_unit, one_mul]

/-- The simp set of the class-coordinate compressions. -/
syntax "odd_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| odd_simp [$ls,*]) => `(tactic| simp only [$ls,*, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    star_mul', star_ite_odd, star_zero, star_one, ite_and, ite_mul, mul_ite, zero_mul, mul_zero,
    mul_one, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_self])

omit hφ in
/-- For a unit vector `φ`, the weighted column sum of the odd strand equals `1`. -/
theorem oddCol_eq (hφ : ∑ b, star (φ b) * φ b = 1) (C : Fin n) (g : Fin n → ℂ)
    (hg : ∀ b, g b = D.H C b * star (D.H C b) * (star (φ b) * φ b)) : ∑ b, g b = 1 := by
  rw [← hφ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hg, D.entry_unit, one_mul]

/-- The odd strand embedding is an isometry. -/
theorem oddIso_isometry : (oddIso D φ)ᴴ * oddIso D φ = 1 := by
  ext C C'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, oddIso, Fintype.sum_prod_type,
    Matrix.one_apply, star_ite_odd, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_self, and_self]
  split_ifs <;> first
    | (subst_vars; exact oddIso_col D hφ _)
    | rfl
    | (exfalso; (subst_vars; simp_all))

/-- The dual odd strand embedding is an isometry. -/
theorem oddDualIso_isometry : (oddDualIso D φ)ᴴ * oddDualIso D φ = 1 := by
  ext C C'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, oddDualIso, Fintype.sum_prod_type,
    Matrix.one_apply, star_ite_odd, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_self]
  split_ifs <;> first
    | (subst_vars; exact oddDualIso_col D hφ _)
    | rfl
    | (exfalso; (subst_vars; simp_all))

omit hφ in
/-- The nested cup with COPY, `e_C ↦ e_C ⊗ Ω_A ⊗ e_C`. -/
def cupTilde : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (Fin n) ℂ :=
  fun q C => if q.1.1 = C ∧ q.2.2 = C ∧ q.1.2 = q.2.1 then 1 else 0

/-- **The odd cup** `A → X Xᵛ`, `e_C ↦ e_C ⊗ e_C`, is the compression of the nested cup with
COPY. -/
theorem cup_compress :
    (oddIso D φ ⊗ₖ oddDualIso D φ)ᴴ * cupTilde (n := n) = classCopy (n := n) := by
  ext ⟨C₁, C₂⟩ C
  odd_simp [oddIso, oddDualIso, cupTilde, classCopy]
  split_ifs with h1 h2 <;> try rfl
  · subst_vars
    exact oddCol_eq D hφ C _ fun b => by simp only [star_star]; ring
  all_goals exfalso; (subst_vars; simp_all)

omit hφ in
/-- The pure nested cup of the reversed pair `Xᵛ X`, `1 ↦ Σ (b, D, D, b)` (no input). -/
def nestedCupDual : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) Unit ℂ :=
  fun q _ => if q.1.2 = q.2.1 ∧ q.1.1 = q.2.2 then 1 else 0

/-- **The odd cup** `A → Xᵛ X`, `e_C ↦ e_C ⊗ e_C`, is the compression of `cupDualPlane`. -/
theorem cupDualPlane_compress :
    (oddDualIso D φ ⊗ₖ oddIso D φ)ᴴ * cupDualPlane D φ = classCopy (n := n) := by
  rw [cupDualPlane, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    oddDualIso_isometry D hφ, oddIso_isometry D hφ, Matrix.one_kronecker_one, Matrix.one_mul]

omit hφ in
/-- The nested cap `(a, b, b', c) ↦ [a = c] [b = b']`. -/
def capTilde : Matrix Unit ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  fun _ q => if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then 1 else 0

/-- **The odd cap** `X Xᵛ → 1`, `e_C ⊗ e_D ↦ [C = D]`, is the compression of the nested cap. -/
theorem cap_compress :
    capTilde (n := n) * (oddIso D φ ⊗ₖ oddDualIso D φ) = classCap (n := n) := by
  ext u ⟨C₁, C₂⟩
  odd_simp [oddIso, oddDualIso, capTilde, classCap]
  split_ifs <;> try rfl
  all_goals first
    | (exfalso; (subst_vars; simp_all); done)
    | (subst_vars; exact oddCol_eq D hφ C₂ _ (fun b => by ring))

omit hφ in
/-- The nested cap for the reversed pair, `(b, a, a', b') ↦ [a = a'] [b = b']`. -/
def capDualTilde : Matrix Unit ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  fun _ q => if q.1.2 = q.2.1 ∧ q.1.1 = q.2.2 then 1 else 0

/-- **The odd cap** `Xᵛ X → 1`. -/
theorem capDual_compress :
    capDualTilde (n := n) * (oddDualIso D φ ⊗ₖ oddIso D φ) = classCap (n := n) := by
  ext u ⟨C₁, C₂⟩
  odd_simp [oddIso, oddDualIso, capDualTilde, classCap]
  split_ifs <;> try rfl
  all_goals first
    | (exfalso; (subst_vars; simp_all); done)
    | (subst_vars; exact oddCol_eq D hφ C₂ _ (fun b => by ring))

omit hφ in
/-- COPY on the class strand of the reversed pair, `(b, C) ↦ (b, C, C)`. -/
def splitDualTilde : Matrix ((Fin n × Fin n) × Fin n) (Fin n × Fin n) ℂ :=
  fun q p => if q.1.1 = p.1 ∧ q.1.2 = p.2 ∧ q.2 = p.2 then 1 else 0

/-- **The split on `Xᵛ`**, `e_C ↦ e_C ⊗ e_C`, is the compression of COPY on the class strand. -/
theorem splitDual_compress :
    (oddDualIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * splitDualTilde (n := n) *
      oddDualIso D φ = classCopy (n := n) := by
  ext ⟨C₁, E⟩ C
  odd_simp [oddDualIso, splitDualTilde, classCopy]
  split_ifs <;> try rfl
  all_goals first
    | (exfalso; (subst_vars; simp_all); done)
    | (subst_vars; exact oddCol_eq D hφ C _ (fun b => by simp only [star_star]; ring))

omit hφ in
/-- The COPY product on the class strand of `X`, `(D, (a, b)) ↦ [D = a] (a, b)`. -/
def leftActTilde : Matrix (Fin n × Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
  fun o p => if o.1 = p.1 ∧ p.2.1 = p.1 ∧ o.2 = p.2.2 then 1 else 0

/-- **The left action on `X`** is the compression of the COPY product on the class strand. -/
theorem leftAct_compress :
    (oddIso D φ)ᴴ * leftActTilde (n := n) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddIso D φ) =
      classLeftAct (n := n) := by
  ext C ⟨E, C'⟩
  odd_simp [oddIso, leftActTilde, classLeftAct]
  split_ifs <;> try rfl
  all_goals first
    | (exfalso; (subst_vars; simp_all); done)
    | (subst_vars; exact oddCol_eq D hφ C' _ (fun b => by simp only [star_star]; ring))

/-- **The split on `X`**, `e_C ↦ e_C ⊗ e_C`, is the compression of its tilde. -/
theorem split_compress :
    (oddIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * splitTilde D φ * oddIso D φ =
      classCopy (n := n) := by
  have h1 : (oddIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      (oddIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, oddIso_isometry D hφ,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  simp only [splitTilde, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, oddIso_isometry D hφ, Matrix.mul_one]

omit hφ in
/-- The entries of the tilde of the split on `X`, a star around its class vertex. -/
theorem splitTilde_apply (a' b' c a b : Fin n) :
    splitTilde D φ ((a', b'), c) (a, b) =
      if a' = a ∧ c = a then star (D.H a b') * φ b' * (D.H a b * star (φ b)) else 0 := by
  odd_simp [splitTilde, oddIso, classCopy]
  split_ifs <;> first | rfl | (subst_vars; simp only [star_star])

omit hφ in
/-- The host product of the even pair, `m = (μ ⊗ μ)(1 ⊗ R* ⊗ 1)`: in host coordinates the matrix
product divided by `s` (Lemma 17.7). -/
def hostMul : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  fun o q => if o.1 = q.1.1 ∧ o.2 = q.2.2 then
    star (fourCycle D (q.1.2, q.2.1) (q.1.1, q.2.2)) else 0

omit hφ in
/-- The host state `T* vec U = R* Ω_A` (Lemma 17.7). -/
def hostUnitState : Fin n × Fin n → ℂ := fun x => ∑ z, star (fourCycle D (z, z) x)

omit hφ in
/-- Left multiplication by `U` in host coordinates. -/
def edgeTilde : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun o p => if o.2 = p.2 then star (D.H o.1 p.2) * D.H p.1 p.2 * (D.scale⁻¹ * D.H o.1 p.1) else 0

omit hφ in
/-- The square of the scale of the triangle data is `n`. -/
theorem triangle_scale_mul_scale : D.scale * D.scale = n := by rw [← sq]; exact D.scale_sq

omit hφ in
/-- `H a b * star (H b a) = 1` for the host matrix of the triangle data. -/
theorem H_mul_star_symm (a b : Fin n) : D.H a b * star (D.H b a) = 1 := by
  rw [D.symmetric b a]; exact D.entry_unit a b

omit hφ in
/-- `Σ_y S̄(y, a) Σ_z S(z, c) S(z, y) = n S(a, c)`. -/
theorem H_inner_sum (a c : Fin n) :
    ∑ y, star (D.H y a) * ∑ z, D.H z c * D.H z y = n * D.H a c := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ z, ∑ y, star (D.H y a) * (D.H z c * D.H z y) =
      D.H z c * ∑ y, D.H z y * star (D.H a y) := fun z => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [D.symmetric y a]; ring
  simp only [this, H_rows', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit hφ in
/-- **The edge tilde is structural**: left multiplication by `U` is `s m (R* Ω_A ⊗ 1)`. -/
theorem edgeTilde_eq_hostMul :
    edgeTilde D = fun o p => D.scale * ∑ x, hostMul D o (x, p) * hostUnitState D x := by
  ext ⟨o₁, o₂⟩ ⟨a, b⟩
  simp only [edgeTilde, hostMul, hostUnitState, fourCycle, Fintype.sum_prod_type, ite_and,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  split_ifs with hb
  · have hn := D.n_ne_zero
    have key : ∀ x, star (D.H x a * D.H o₁ b * star (D.H x o₁) * star (D.H a b) / (n : ℂ)) *
        ∑ z, star (D.H z z * D.H o₁ x * star (D.H z o₁) * star (D.H z x) / (n : ℂ)) =
        (star (D.H o₁ b) * D.H a b / ((n : ℂ) * n)) *
          (star (D.H x a) * ∑ z, D.H z o₁ * D.H z x) := by
      intro x
      simp only [star_mul', star_div₀, star_star, star_natCast, D.diagonal_one, star_one, one_mul]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 := H_mul_star_symm D x o₁
      calc _ = (star (D.H o₁ b) * D.H a b / ((n : ℂ) * n)) * (star (D.H x a) *
            (D.H z o₁ * D.H z x)) * (D.H x o₁ * star (D.H o₁ x)) := by field_simp
        _ = _ := by rw [h1, mul_one]
    rw [Finset.sum_congr rfl fun x _ => key x, ← Finset.mul_sum, H_inner_sum, D.symmetric a o₁]
    have hs := D.scale_ne_zero
    have e : D.scale⁻¹ = D.scale / n := by
      rw [← triangle_scale_mul_scale D]; field_simp
    rw [e]
    field_simp
  · simp

omit hφ in
/-- A weighted column sum of the odd strand at two classes. -/
theorem oddCol_eq₂ (hφ : ∑ b, star (φ b) * φ b = 1) (C C' : Fin n) (K : ℂ) (g : Fin n → ℂ)
    (hg : ∀ b, g b = (D.H C b * star (D.H C b)) * (D.H C' b * star (D.H C' b)) *
      (star (φ b) * φ b) * K) : ∑ b, g b = K := by
  simp only [hg, D.entry_unit, one_mul, ← Finset.sum_mul, hφ]

/-- **The edge on `X`** is the compression of left multiplication by `U`. -/
theorem edge_compress :
    (oddIso D φ)ᴴ * edgeTilde D * oddIso D φ = D.scale⁻¹ • D.H := by
  ext C' C
  odd_simp [oddIso, edgeTilde, Matrix.smul_apply, smul_eq_mul]
  exact oddCol_eq₂ D hφ C' C _ _ fun b => by simp only [star_star]; ring

omit hφ in
/-- Left multiplication by `U` read on the reversed pair (the mirror of `edgeTilde`). -/
def edgeDualTilde : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun o p => edgeTilde D (p.2, p.1) (o.2, o.1)

/-- **The edge on `Xᵛ`** is the compression of the mirror of left multiplication by `U`. -/
theorem edgeDual_compress :
    (oddDualIso D φ)ᴴ * edgeDualTilde D * oddDualIso D φ = D.scale⁻¹ • D.H := by
  ext C' C
  odd_simp [oddDualIso, edgeDualTilde, edgeTilde, Matrix.smul_apply, smul_eq_mul]
  rw [D.symmetric C C']
  exact oddCol_eq₂ D hφ C C' _ _ fun b => by simp only [star_star]; ring

omit hφ in
/-- The host state of the field, `T* vec Q_f = S̄(a, b) (U φ̄)(a) φ(b)`. -/
def fieldState (φ : Fin n → ℂ) : Fin n × Fin n → ℂ :=
  fun x => star (D.H x.1 x.2) * (∑ c, D.scale⁻¹ * D.H x.1 c * star (φ c)) * φ x.2

/-- **The range of `j`** is the host product with the field state: right multiplication by
`Q_f` in host coordinates. -/
theorem oddIso_range :
    oddIso D φ * (oddIso D φ)ᴴ =
      fun o p => D.scale * ∑ x, hostMul D o (p, x) * fieldState D φ x := by
  ext ⟨o₁, o₂⟩ ⟨a, b⟩
  odd_simp [oddIso, hostMul, fieldState, fourCycle]
  by_cases h : o₁ = a
  · simp only [h, ite_true]
    have hn := D.n_ne_zero
    have hs := D.scale_ne_zero
    have key : ∀ x, star (D.H b x * D.H a o₂ * star (D.H b a) * star (D.H x o₂) / (n : ℂ)) *
        ((star (D.H x o₂) * ∑ c, D.scale⁻¹ * D.H x c * star (φ c)) * φ o₂) =
        (star (D.H a o₂) * D.H b a * φ o₂ / n) *
          (star (D.H b x) * ∑ c, D.H c x * star (φ c)) * D.scale⁻¹ := by
      intro x
      simp only [star_mul', star_div₀, star_star, star_natCast]
      have h1 := D.entry_unit x o₂
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [D.symmetric c x]
      calc _ = (star (D.H a o₂) * D.H b a * φ o₂ / n) * (star (D.H b x) *
            (D.H x c * star (φ c))) * D.scale⁻¹ * (D.H x o₂ * star (D.H x o₂)) := by ring
        _ = _ := by rw [h1, mul_one]
    have inner : ∑ x, star (D.H b x) * ∑ c, D.H c x * star (φ c) = n * star (φ b) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ c, ∑ x, star (D.H b x) * (D.H c x * star (φ c)) =
          star (φ c) * ∑ x, D.H c x * star (D.H b x) := fun c => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      simp only [this, H_rows', mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [Finset.sum_congr rfl fun x _ => key x, ← Finset.sum_mul, ← Finset.mul_sum, inner,
      D.symmetric b a, star_star]
    field_simp
  · simp only [h, ite_false]

omit hφ in
/-- **The range of the dual presentation** is the mirror of the range of `j`. -/
theorem oddDualIso_range :
    oddDualIso D φ * (oddDualIso D φ)ᴴ =
      fun o p => (oddIso D φ * (oddIso D φ)ᴴ) (p.2, p.1) (o.2, o.1) := by
  ext ⟨o₁, o₂⟩ ⟨a, b⟩
  odd_simp [oddIso, oddDualIso]
  by_cases h : o₂ = b
  · subst h
    simp only [ite_true, star_star]
    ring
  · simp only [h, Ne.symm h, ite_false]

omit hφ in
/-- The left action on `Xᵛ` is the mirror of the right action on `X`: conjugate entries, each word
read backwards. -/
theorem leftActDualTilde_mirror (o : Fin n × Fin n) (p : Fin n × (Fin n × Fin n)) :
    leftActDualTilde D φ o p = star (splitTilde D φ ((o.2, o.1), p.1) (p.2.2, p.2.1)) := by
  obtain ⟨b', a'⟩ := o
  obtain ⟨c, b, a⟩ := p
  rw [splitTilde_apply]
  odd_simp [leftActDualTilde, oddDualIso, classLeftAct]
  split_ifs <;> first
    | rfl
    | (subst_vars; simp only [star_star]; done)
    | (exfalso; subst_vars; contradiction)

omit hφ in
/-- **The generated form of the odd cup** `A → Xᵛ X`: the left action on `Xᵛ` applied to the pure
nested cup, `(λ̃ᵛ ⊗ 1)(1 ⊗ nestedCupDual)`. -/
theorem cupDualPlane_generated (q : (Fin n × Fin n) × (Fin n × Fin n)) (C : Fin n) :
    cupDualPlane D φ q C = ∑ p, leftActDualTilde D φ q.1 (C, p) * nestedCupDual (p, q.2) () := by
  obtain ⟨⟨b', a'⟩, ⟨c, d⟩⟩ := q
  odd_simp [cupDualPlane, leftActDualTilde, oddIso, oddDualIso, classCopy, classLeftAct,
    nestedCupDual]
  split_ifs <;> first | rfl | (subst_vars; simp only [star_star])

end Unit

section Host

open SymPlGH.Evaluation.Frames

variable {n : ℕ}

/-- `U` is unitary. -/
theorem HostCore.U_conjTranspose_mul (H : HostCore n) : (H.U)ᴴ * H.U = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, HostCore.U, Matrix.smul_apply,
    smul_eq_mul, star_mul', star_inv₀, H.s_star, Matrix.one_apply]
  have e : ∀ y, H.s⁻¹ * star (H.S y a) * (H.s⁻¹ * H.S y c) =
      (H.s * H.s)⁻¹ * (star (H.S y a) * H.S y c) := fun y => by
    rw [mul_inv]; ring
  simp only [e, ← Finset.mul_sum, H.sum_star_mul, H.s_sq]
  split_ifs
  · exact inv_mul_cancel₀ H.n_ne_zero
  · exact mul_zero _

end Host

end SymPlGH.Evaluation.Ordinary
