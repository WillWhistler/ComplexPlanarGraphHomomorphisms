module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlaceWitness
public import SymPlGH.Paper.Section15StepsLiftsRuleL3CutPassages

/-!
# Section 15.11, Lemma 15.43, rule (L3): the passage of the lift, cut by the place, is the passage of the object

At a place `p = p_c`, for an object `X` with its cut passages `c_T` through the strings `T^c` returning to the place,
unitary on `T^c` and passing the junctions at the place, a lift `X^♮` whose passages through the padded strings are
those of `X` through `T⁺ = (V T Vᵛ)^c`, and the identification `v : X → p X^♮` of the corner (`φ C^* = (P ⊗ 1) B (1 ⊗ v)`
and `ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`, with `C = c_V`), the passage of the lift through every string `T` cut by
the place is that of `X`: `R_T (v ⊗ Q_T) = B (1 ⊗ v) c_T` (`cut_passage_rule`). The padding of `R_T`, restricted to
`V^c ⊗ T^c ⊗ (Vᵛ)^c`, is the passage of `X` through the corners and `T^c` (two junctions at the place); after the
corner `V^c` is cancelled, the partial trace over the leg `M` and then over the leg `H` leave the claim.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- Closes an equality of nested finite sums of products that agree up to the order of the sums. -/
syntax "l3_sum_solve" : tactic
macro_rules
  | `(tactic| l3_sum_solve) => `(tactic| first
      | ring1
      | (rw [Finset.sum_comm]; done)
      | (apply Finset.sum_congr rfl; intro _ _; l3_sum_solve)
      | (rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; l3_sum_solve)
      | (symm; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; l3_sum_solve)
      | (rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; l3_sum_solve)
      | ((conv_lhs => enter [2, a]; rw [Finset.sum_comm]); rw [Finset.sum_comm]; apply Finset.sum_congr rfl;
          intro _ _; l3_sum_solve)
      | ((conv_rhs => enter [2, a]; rw [Finset.sum_comm]); rw [Finset.sum_comm]; apply Finset.sum_congr rfl;
          intro _ _; l3_sum_solve)
      | ((conv_rhs => enter [2, a]; rw [Finset.sum_comm]); symm; rw [Finset.sum_comm]; apply Finset.sum_congr rfl;
          intro _ _; l3_sum_solve)
      | ((conv_lhs => enter [2, a]; rw [Finset.sum_comm]); rw [Finset.sum_comm];
          (conv_rhs => enter [2, a]; rw [Finset.sum_comm]); symm; rw [Finset.sum_comm]; apply Finset.sum_congr rfl;
          intro _ _; l3_sum_solve))

section PeelGeneric

variable {Mt Ut Ht Lt Xt : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut] [Fintype Ht]
  [DecidableEq Ht] [Fintype Lt] [DecidableEq Lt] [Fintype Xt] [DecidableEq Xt]

/-- A map of the first two legs `M ⊗ U`, then a map `Δ` of the legs `U ⊗ H` and the object, on `M U H X`. -/
def threeLeg (Tm : Matrix (Mt × Ut) (Mt × Ut) ℂ) (Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ) :
    Matrix (((Mt × Ut) × Ht) × Xt) (Mt × ((Ut × Ht) × Xt)) ℂ :=
  Matrix.of fun i j => ∑ u, Tm (i.1.1.1, i.1.1.2) (j.1, u) * Δ (u, (i.1.2, i.2)) j.2

/-- `Z ⊗ Q_W`, read from `U ⊗ L ⊗ H` to `(U ⊗ H) ⊗ X`, for `Z : X ⊗ U → U ⊗ L`. -/
def legWire (QW : Matrix Ht Ht ℂ) (Z : Matrix (Ut × Lt) (Xt × Ut) ℂ) : Matrix (Ut × (Lt × Ht)) ((Ut × Ht) × Xt) ℂ :=
  Matrix.of fun i j => Z (i.1, i.2.1) (j.2, j.1.1) * QW i.2.2 j.1.2

/-- The passage through `U` followed by that through `H`, read from `(U ⊗ H) ⊗ X` to `U ⊗ H ⊗ X`. -/
def pass2 (cT : Matrix (Ut × Xt) (Xt × Ut) ℂ) (cW : Matrix (Ht × Xt) (Xt × Ht) ℂ) :
    Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ :=
  Matrix.of fun i j => ∑ x, cT (i.1, x) (j.2, j.1.1) * cW (i.2.1, i.2.2) (x, j.1.2)

/-- `A ⊗ Q_T ⊗ Q_W` from `M X U H` to `M L U H`. -/
def liftCorner (A : Matrix (Mt × Lt) (Mt × Xt) ℂ) (QT : Matrix Ut Ut ℂ) (QW : Matrix Ht Ht ℂ) :
    Matrix (((Mt × Lt) × Ut) × Ht) (Mt × ((Ut × Ht) × Xt)) ℂ :=
  Matrix.of fun i j => A (i.1.1.1, i.1.1.2) (j.1, j.2.2) * QT i.1.2 j.2.1.1 * QW i.2 j.2.1.2

/-- `Cs ⊗ 1 ⊗ 1` from `M U H X` to `X M U H`. -/
def cutSrc (Cs : Matrix (Xt × Mt) (Mt × Xt) ℂ) : Matrix (Xt × ((Mt × Ut) × Ht)) (Mt × ((Ut × Ht) × Xt)) ℂ :=
  Matrix.of fun i j => Cs (i.1, i.2.1.1) (j.1, j.2.2) * (if i.2.1.2 = j.2.1.1 then 1 else 0) *
    (if i.2.2 = j.2.1.2 then 1 else 0)

theorem padA4_cutSrc (φ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (Q1 : Matrix Mt Mt ℂ) (QT : Matrix Ut Ut ℂ)
    (QW : Matrix Ht Ht ℂ) (Cs : Matrix (Xt × Mt) (Mt × Xt) ℂ) :
    padA4 (Ut := Ut) (Ht := Ht) φ * ((1 : Matrix Xt Xt ℂ) ⊗ₖ ((Q1 ⊗ₖ QT) ⊗ₖ QW)) * cutSrc Cs =
      liftCorner (φ * (((1 : Matrix Xt Xt ℂ) ⊗ₖ Q1) * Cs)) QT QW := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨m', ⟨⟨u', h'⟩, x'⟩⟩
  simp only [padA4, cutSrc, liftCorner, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

theorem liftCorner_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (A : ι → Matrix (Mt × Lt) (Mt × Xt) ℂ)
    (QT : Matrix Ut Ut ℂ) (QW : Matrix Ht Ht ℂ) :
    liftCorner (∑ i, c i • A i) QT QW = ∑ i, c i • liftCorner (A i) QT QW := by
  ext i j
  simp only [liftCorner, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  l3_sum_solve

theorem padA2_padA3_liftCorner (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (R : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (Xm : Matrix Mt Mt ℂ) (Ym : Matrix Lt Xt ℂ) (QT : Matrix Ut Ut ℂ) (QW : Matrix Ht Ht ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) R * liftCorner (Xm ⊗ₖ Ym) QT QW =
      threeLeg (Xm ⊗ₖ (1 : Matrix Ut Ut ℂ))
        (((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * legWire QW (R * (Ym ⊗ₖ QT))) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨⟨u', h'⟩, x'⟩⟩
  simp only [padA2, padA3, liftCorner, threeLeg, legWire, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.trans_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Equiv.coe_refl, Equiv.refl_symm, Prod.map, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

theorem threeLeg_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (Tm : ι → Matrix (Mt × Ut) (Mt × Ut) ℂ)
    (Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ) :
    threeLeg (∑ i, c i • Tm i) Δ = ∑ i, c i • threeLeg (Tm i) Δ := by
  ext i j
  simp only [threeLeg, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem threeLeg_mul_right (Tm : Matrix (Mt × Ut) (Mt × Ut) ℂ) (Wu : Matrix Ut Ut ℂ)
    (Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ) :
    threeLeg Tm ((Wu ⊗ₖ (1 : Matrix (Ht × Xt) (Ht × Xt) ℂ)) * Δ) =
      threeLeg (Tm * ((1 : Matrix Mt Mt ℂ) ⊗ₖ Wu)) Δ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', j⟩
  simp only [threeLeg, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem threeLeg_kron (Xm : Matrix Mt Mt ℂ) (Ym : Matrix Ut Ut ℂ) (Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ) :
    threeLeg (Xm ⊗ₖ Ym) Δ = threeLeg (Xm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ((Ym ⊗ₖ (1 : Matrix (Ht × Xt) (Ht × Xt) ℂ)) * Δ) := by
  rw [threeLeg_mul_right, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem kron_one_threeLeg (W : Matrix (Mt × Ut) (Mt × Ut) ℂ) (Tm : Matrix (Mt × Ut) (Mt × Ut) ℂ)
    (Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ) :
    ((W ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * threeLeg Tm Δ = threeLeg (W * Tm) Δ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', j⟩
  simp only [threeLeg, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem assoc_threeLeg (W2 : Matrix (Ut × Ht) (Ut × Ht) ℂ) (Xm : Matrix Mt Mt ℂ)
    (Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ) :
    (((1 : Matrix Mt Mt ℂ) ⊗ₖ W2).submatrix (Equiv.prodAssoc Mt Ut Ht) (Equiv.prodAssoc Mt Ut Ht) ⊗ₖ
        (1 : Matrix Xt Xt ℂ)) * threeLeg (Xm ⊗ₖ (1 : Matrix Ut Ut ℂ)) Δ =
      threeLeg (Xm ⊗ₖ (1 : Matrix Ut Ut ℂ))
        ((W2 ⊗ₖ (1 : Matrix Xt Xt ℂ)).submatrix (Equiv.prodAssoc Ut Ht Xt).symm (Equiv.prodAssoc Ut Ht Xt).symm * Δ) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', j⟩
  simp only [threeLeg, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

theorem cut_threeLeg (Q1 Xm : Matrix Mt Mt ℂ) (Q2 : Matrix Ut Ut ℂ) (Q3 : Matrix Ht Ht ℂ)
    (Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ) :
    (((Q1 ⊗ₖ Q2) ⊗ₖ Q3) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * threeLeg (Xm ⊗ₖ (1 : Matrix Ut Ut ℂ)) Δ =
      threeLeg ((Q1 * Xm) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ((Q2 ⊗ₖ (Q3 ⊗ₖ (1 : Matrix Xt Xt ℂ))) * Δ) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', j⟩
  simp only [threeLeg, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem succ3_cutSrc (cV : Matrix (Mt × Xt) (Xt × Mt) ℂ) (cT : Matrix (Ut × Xt) (Xt × Ut) ℂ)
    (cW : Matrix (Ht × Xt) (Xt × Ht) ℂ) (Cs : Matrix (Xt × Mt) (Mt × Xt) ℂ) (Q1 : Matrix Mt Mt ℂ)
    (hS : cV * Cs = Q1 ⊗ₖ (1 : Matrix Xt Xt ℂ)) :
    successiveCarrierPassage (successiveCarrierPassage cV cT) cW * cutSrc Cs =
      threeLeg (Q1 ⊗ₖ (1 : Matrix Ut Ut ℂ)) (pass2 cT cW) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨⟨u', h'⟩, x'⟩⟩
  have e : ∀ x₁, ∑ x₀, ∑ m₀, cV (m, x₁) (x₀, m₀) * Cs (x₀, m₀) (m', x') =
      Q1 m m' * (if x₁ = x' then 1 else 0) := by
    intro x₁
    have := congrFun (congrFun hS (m, x₁)) (m', x')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at this
    exact this
  simp only [cutSrc, threeLeg, pass2, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, SymPlGH.CopyPartition.successiveCarrierPassage_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ x₂, ∑ x₁, (∑ x₀, ∑ m₀, cV (m, x₁) (x₀, m₀) * Cs (x₀, m₀) (m', x')) * cT (u, x₂) (x₁, u') *
        cW (h, x) (x₂, h') := by
        simp only [Finset.sum_mul]
        l3_sum_solve
    _ = _ := by
        simp only [e, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        l3_sum_solve

theorem cut_pass2 (Q2 : Matrix Ut Ut ℂ) (Q3 : Matrix Ht Ht ℂ) (cT : Matrix (Ut × Xt) (Xt × Ut) ℂ)
    (cW : Matrix (Ht × Xt) (Xt × Ht) ℂ) :
    (Q2 ⊗ₖ (Q3 ⊗ₖ (1 : Matrix Xt Xt ℂ))) * pass2 cT cW =
      pass2 ((Q2 ⊗ₖ (1 : Matrix Xt Xt ℂ)) * cT) ((Q3 ⊗ₖ (1 : Matrix Xt Xt ℂ)) * cW) := by
  ext ⟨u, ⟨h, x⟩⟩ j
  simp only [pass2, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem pass2_psi (cT : Matrix (Ut × Xt) (Xt × Ut) ℂ) (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (v : Matrix Lt Xt ℂ)
    (QW : Matrix Ht Ht ℂ) :
    pass2 cT (ψ * (v ⊗ₖ (1 : Matrix Ht Ht ℂ)) * ((1 : Matrix Xt Xt ℂ) ⊗ₖ QW)) =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * legWire QW (((1 : Matrix Ut Ut ℂ) ⊗ₖ v) * cT) := by
  ext ⟨u, ⟨h, x⟩⟩ ⟨⟨u', h'⟩, x'⟩
  simp only [pass2, legWire, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem kron_legWire (Wu : Matrix Ut Ut ℂ) (Wl : Matrix Lt Lt ℂ) (QW : Matrix Ht Ht ℂ)
    (Z : Matrix (Ut × Lt) (Xt × Ut) ℂ) :
    (Wu ⊗ₖ (Wl ⊗ₖ (1 : Matrix Ht Ht ℂ))) * legWire QW Z = legWire QW ((Wu ⊗ₖ Wl) * Z) := by
  ext ⟨u, ⟨l, h⟩⟩ j
  simp only [legWire, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem legWire_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (QW : Matrix Ht Ht ℂ)
    (Z : ι → Matrix (Ut × Lt) (Xt × Ut) ℂ) :
    legWire QW (∑ i, c i • Z i) = ∑ i, c i • legWire QW (Z i) := by
  ext a b
  simp only [legWire, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  l3_sum_solve

theorem ptrL_threeLeg_cancel (Tm : Matrix (Mt × Ut) (Mt × Ut) ℂ) (Δ₁ Δ₂ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ)
    (h : threeLeg Tm Δ₁ = threeLeg Tm Δ₂) :
    (ptrL Tm ⊗ₖ (1 : Matrix (Ht × Xt) (Ht × Xt) ℂ)) * Δ₁ = (ptrL Tm ⊗ₖ (1 : Matrix (Ht × Xt) (Ht × Xt) ℂ)) * Δ₂ := by
  have key : ∀ Δ : Matrix (Ut × (Ht × Xt)) ((Ut × Ht) × Xt) ℂ,
      (ptrL Tm ⊗ₖ (1 : Matrix (Ht × Xt) (Ht × Xt) ℂ)) * Δ =
        Matrix.of fun i j => ∑ a, threeLeg Tm Δ (((a, i.1), i.2.1), i.2.2) (a, j) := by
    intro Δ
    ext ⟨u, ⟨h, x⟩⟩ j
    simp only [ptrL, threeLeg, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
    try l3_sum_solve
  rw [key, key, h]

theorem ptrR_legWire_cancel (Tm : Matrix (Lt × Ht) (Lt × Ht) ℂ) (QW : Matrix Ht Ht ℂ)
    (Z₁ Z₂ : Matrix (Ut × Lt) (Xt × Ut) ℂ)
    (h : ((1 : Matrix Ut Ut ℂ) ⊗ₖ Tm) * legWire QW Z₁ = ((1 : Matrix Ut Ut ℂ) ⊗ₖ Tm) * legWire QW Z₂) :
    ((1 : Matrix Ut Ut ℂ) ⊗ₖ ptrR (Tm * ((1 : Matrix Lt Lt ℂ) ⊗ₖ QW))) * Z₁ =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ptrR (Tm * ((1 : Matrix Lt Lt ℂ) ⊗ₖ QW))) * Z₂ := by
  have key : ∀ Z : Matrix (Ut × Lt) (Xt × Ut) ℂ,
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ptrR (Tm * ((1 : Matrix Lt Lt ℂ) ⊗ₖ QW))) * Z =
        Matrix.of fun i j => ∑ h, (((1 : Matrix Ut Ut ℂ) ⊗ₖ Tm) * legWire QW Z) (i.1, (i.2, h)) ((j.2, h), j.1) := by
    intro Z
    ext ⟨u, l⟩ ⟨x', u'⟩
    simp only [ptrR, legWire, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
      Finset.mul_sum]
    l3_sum_solve
  rw [key, key, h]

theorem succ_mul_kron_entry {A A' B X : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (a : Matrix (A × X) (X × A) ℂ) (b : Matrix (B × X) (X × B) ℂ) (f : Matrix A A' ℂ) :
    successiveCarrierPassage a b * ((1 : Matrix X X ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix B B ℂ))) =
      Matrix.of fun i j => ∑ h, (a * ((1 : Matrix X X ℂ) ⊗ₖ f)) (i.1.1, h) (j.1, j.2.1) * b (i.1.2, i.2) (h, j.2.2) := by
  ext ⟨⟨a₁, b₁⟩, x₁⟩ ⟨x₀, ⟨a₀, b₀⟩⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    SymPlGH.CopyPartition.successiveCarrierPassage_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

theorem kron_mul_succ_entry {A A' B X : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (S : Matrix (A' × X) (X × A') ℂ) (b : Matrix (B × X) (X × B) ℂ) (f : Matrix A A' ℂ) :
    ((f ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage S b =
      Matrix.of fun i j => ∑ h, ((f ⊗ₖ (1 : Matrix X X ℂ)) * S) (i.1.1, h) (j.1, j.2.1) * b (i.1.2, i.2) (h, j.2.2) := by
  ext ⟨⟨a₁, b₁⟩, x₁⟩ ⟨x₀, ⟨a₀, b₀⟩⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    SymPlGH.CopyPartition.successiveCarrierPassage_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

/-- **A junction inside the first passage of a successive passage.** -/
theorem succ_junction {A A' B X : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    {a : Matrix (A × X) (X × A) ℂ} {b : Matrix (B × X) (X × B) ℂ} {f : Matrix A A' ℂ}
    {S : Matrix (A' × X) (X × A') ℂ} (h : a * ((1 : Matrix X X ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix X X ℂ)) * S) :
    successiveCarrierPassage a b * ((1 : Matrix X X ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix B B ℂ))) =
      ((f ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage S b := by
  rw [succ_mul_kron_entry, kron_mul_succ_entry, h]

theorem kron_psi_legWire (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (Wu : Matrix Ut Ut ℂ) (QW : Matrix Ht Ht ℂ)
    (Z : Matrix (Ut × Lt) (Xt × Ut) ℂ) :
    (Wu ⊗ₖ (1 : Matrix (Ht × Xt) (Ht × Xt) ℂ)) * (((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * legWire QW Z) =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * legWire QW ((Wu ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Z) := by
  rw [← kron_legWire, Matrix.one_kronecker_one]
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end PeelGeneric

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "QV" => returning (shoreKindCharts M) sort pc [true]
local notation "QW" => returning (shoreKindCharts M) sort pc [false]
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

section Cut

/-- The projection of a string returning to the place: idempotent, self-adjoint, fixed by the place on both
sides. -/
theorem returning_place_facts (hpc : IsPlace M sort pc) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T * returning (shoreKindCharts M) sort pc T =
        returning (shoreKindCharts M) sort pc T ∧
      (returning (shoreKindCharts M) sort pc T)ᴴ = returning (shoreKindCharts M) sort pc T ∧
      adjLeft (Y := strType q T) (shoreFamily M) sort pc * returning (shoreKindCharts M) sort pc T =
        returning (shoreKindCharts M) sort pc T ∧
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc * returning (shoreKindCharts M) sort pc T =
        returning (shoreKindCharts M) sort pc T := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hc := adjLeft_adjRight_comm (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc pc
  obtain ⟨a1, a2, a3, a4⟩ := proj_prod_facts (hl (strType q T)).1 (hl (strType q T)).2
    (hr (strType q T) ((shoreKindCharts M).strCarrier T)).1 (hr (strType q T) ((shoreKindCharts M).strCarrier T)).2 hc
  refine ⟨a1, a2, a3, ?_⟩
  show adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc *
      (adjLeft (Y := strType q T) (shoreFamily M) sort pc *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc) =
    adjLeft (Y := strType q T) (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc
  rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, (hr (strType q T) ((shoreKindCharts M).strCarrier T)).1]

/-- A passage that is unitary onto `Q ⊗ 1` lands in `Q ⊗ 1`. -/
theorem cut_out {A : Type} [Fintype A] [DecidableEq A] {Q : Matrix A A ℂ} (hQ : Q * Q = Q)
    {c : Matrix (A × Xo) (Xo × A) ℂ} (hc : c * cᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ)) :
    (Q ⊗ₖ (1 : Matrix Xo Xo ℂ)) * c = c := by
  have k := fixed_of_partialIsometry cᴴ (by
    rw [Matrix.conjTranspose_conjTranspose, hc, ← Matrix.mul_kronecker_mul, hQ, Matrix.one_mul])
  rw [Matrix.conjTranspose_conjTranspose] at k
  have k2 := congrArg Matrix.conjTranspose k
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at k2
  rw [← hc, ← Matrix.mul_assoc] at *
  exact k2

end Cut

section Peel

/-- **The padding on the cut corners and the cut string**: by two junctions at the place,
`D_T (1 ⊗ Q_V ⊗ Q_T ⊗ Q_W) = (C^* C (Q_V ⊗ Q_T ⊗ Q_W) ⊗ 1)(c_V then c_T then c_{Vᵛ})`. -/
theorem padding_corner_junction (hpc : IsPlace M sort pc)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (T : List Bool) :
    liftStringPass (M := M) (sort := sort) cX T *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ returning (shoreKindCharts M) sort pc T) ⊗ₖ QW)) =
      (((padConc (shoreKindCharts M) sort T)ᴴ * padConc (shoreKindCharts M) sort T *
          ((QV ⊗ₖ returning (shoreKindCharts M) sort pc T) ⊗ₖ QW)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        successiveCarrierPassage (successiveCarrierPassage (cp [true]) (cp T)) (cp [false]) := by
  set QT := returning (shoreKindCharts M) sort pc T with hQT
  set jA : Matrix (Gs × strType q (padded T)) ((Gs × strType q (true :: T)) × Gh) ℂ :=
    strConcatTo (shoreKindCharts M) sort (true :: T) [false] (padded T) rfl *
      (returning (shoreKindCharts M) sort pc (true :: T) ⊗ₖ QW) with hjA
  set jB : Matrix (Gs × strType q (true :: T)) (Gm × (Gs × strType q T)) ℂ :=
    strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl * (QV ⊗ₖ QT) with hjB
  have hA : cp (padded T) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ jA) =
      (jA ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp (true :: T)) (cp [false]) := hJ (true :: T) [false]
  have hB : cp (true :: T) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ jB) =
      (jB ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp T) := hJ [true] T
  have hret : returning (shoreKindCharts M) sort pc (true :: T) * jB = jB :=
    Corner.returning_junctionCut_place M sort hpc [true] T
  have hW : QW * QW = QW := (returning_place_facts hpc [false]).1
  have hCQ : padConc (shoreKindCharts M) sort T * ((QV ⊗ₖ QT) ⊗ₖ QW) = jA * (jB ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    unfold padConc
    rw [hjA, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hret,
      Matrix.one_mul, Matrix.mul_one]
  have hS := succ_junction (b := cp [false]) hB
  unfold liftStringPass
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hCQ, hpadT T,
    show ((1 : Matrix Xo Xo ℂ) ⊗ₖ (jA * (jB ⊗ₖ (1 : Matrix Gh Gh ℂ)))) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ jA) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (jB ⊗ₖ (1 : Matrix Gh Gh ℂ))) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.mul_assoc ((padConc (shoreKindCharts M) sort T)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)),
    ← Matrix.mul_assoc (cp (padded T)), hA, Matrix.mul_assoc, hS, ← Matrix.mul_assoc (jA ⊗ₖ (1 : Matrix Xo Xo ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hCQ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc ((padConc (shoreKindCharts M) sort T)ᴴ)]

/-- **The padding on the cut corners, read through the lift**: with `φ C_s = (P ⊗ 1) B (1 ⊗ v)` and `v = l(p) v`,
`D_T (1 ⊗ Q_V ⊗ Q_T ⊗ Q_W)(C_s ⊗ 1 ⊗ 1)` is `(P ⊗ 1) B_{M U} (1 ⊗ l(p))` followed by `(1 ⊗ ψ)(R_T (v ⊗ Q_T) ⊗ Q_W)`. -/
theorem padding_corner_lift (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Cs : Matrix (Xo × Gm) (Gm × Xo) ℂ) (v : Matrix Y.Λ.L Xo ℂ)
    (hCs : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * Cs = Cs)
    (hphi : Y.Λ.φ * Cs = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ v))
    (hv : Y.Λ.bim.l pc * v = v) (T : List Bool) :
    liftStringPass (M := M) (sort := sort) cX T *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ returning (shoreKindCharts M) sort pc T) ⊗ₖ QW)) * cutSrc Cs =
      threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) *
          balanceWith sort rM (adjLeft (Y := strType q T) (shoreFamily M) sort) *
          ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort pc))
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) *
          legWire QW (Y.R T * (v ⊗ₖ returning (shoreKindCharts M) sort pc T))) := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP : Pm * Pm = Pm := (hl _).1
  set QT := returning (shoreKindCharts M) sort pc T with hQT
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlU
  have hRl : ∀ η, Y.R T * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) =
      (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T := fun η => (Y.isPass T).2.2.1 η
  set Z0 := Y.R T * (v ⊗ₖ QT) with hZ0
  set Δ0 := ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) * legWire QW Z0 with hΔ0
  have hterm : ∀ (a b : Gs), Y.R T * ((Y.Λ.bim.l (Pi.single b 1) * v) ⊗ₖ QT) =
      (lU (Pi.single b 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Z0 := by
    intro a b
    rw [hZ0, ← Matrix.mul_assoc, ← hRl, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hexp : Y.Λ.φ * (((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * Cs) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        ((Pm * rM (Pi.single p.1 1)) ⊗ₖ (Y.Λ.bim.l (Pi.single p.2 1) * v)) := by
    rw [hCs, hphi]
    unfold balanceWith
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hΔ : (lU pc ⊗ₖ (1 : Matrix (Gh × Xo) (Gh × Xo) ℂ)) * Δ0 = Δ0 := by
    rw [hΔ0, kron_psi_legWire, hZ0, ← Matrix.mul_assoc, ← hRl, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hv]
  calc liftStringPass (M := M) (sort := sort) cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ QT) ⊗ₖ QW)) * cutSrc Cs
      = padA2 (Mt := Gm) (Ut := Gs × strType q T) Y.Λ.ψ * padA3 (Ht := Gh) (Y.R T) *
          (padA4 (Ut := Gs × strType q T) (Ht := Gh) Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ QT) ⊗ₖ QW)) *
            cutSrc Cs) := by
        rw [liftStringPass_eq Y hP T]; simp only [Matrix.mul_assoc]
    _ = ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          threeLeg ((Pm * rM (Pi.single p.1 1)) ⊗ₖ lU (Pi.single p.2 1)) Δ0 := by
        rw [padA4_cutSrc, hexp, liftCorner_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_smul, padA2_padA3_liftCorner, hterm p.1 p.2, ← kron_psi_legWire, ← threeLeg_kron]
    _ = threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) *
          balanceWith sort rM lU) Δ0 := by
        rw [← threeLeg_sum]
        congr 1
        unfold balanceWith
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by rw [← threeLeg_mul_right, hΔ]

/-- The balance of `𝒩 ⊗ T` with `H` moves past `1 ⊗ ψ` to the balance of `𝒩 ⊗ T` with the lift. -/
theorem balance_psi_legWire (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool)
    (Z : Matrix ((Gs × strType q T) × Y.Λ.L) (Xo × (Gs × strType q T)) ℂ) :
    (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) lH ⊗ₖ
        (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc (Gs × strType q T) Gh Xo).symm
          (Equiv.prodAssoc (Gs × strType q T) Gh Xo).symm *
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) * legWire QW Z) =
      ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) *
        legWire QW (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l * Z) := by
  have hψl : ∀ η, Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ :=
    fun η => Y.Λ.ψ_left η
  unfold balanceWith
  rw [sum_smul_kronecker_left, sub_sum_smul, Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.smul_mul]
  rw [legWire_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul]
  congr 1
  rw [← kron_kron_one_assoc, ← kron_legWire, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← hψl]

/-- `∂^H (ψ^* ψ (1 ⊗ Q_W)) = m r(p)`. -/
theorem ptrR_psi_cut (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    ptrR (Y.Λ.ψᴴ * Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW)) = legSize M • Y.Λ.bim.r pc := by
  obtain ⟨-, hQi, -, hH, -⟩ := isPlace_legs hpc
  have hψs : Y.Λ.ψᴴ * Y.Λ.ψ = balanceWith sort Y.Λ.bim.r lH * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := Y.Λ.ψ_source
  have hW : QW = lH pc * Qh := rfl
  have hcm : Qh * lH pc = lH pc * Qh := (adjLeft_adjRight_comm _ sort _ pc pc).symm
  have e1 : Qh * QW = lH pc * Qh := by rw [hW, ← Matrix.mul_assoc, hcm, Matrix.mul_assoc, hQi]
  have hk : Y.Λ.ψᴴ * Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW) =
      Y.Λ.ψᴴ * Y.Λ.ψ * (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    calc Y.Λ.ψᴴ * Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW)
        = balanceWith sort Y.Λ.bim.r lH * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW)) := by
          rw [hψs, Matrix.mul_assoc]
      _ = balanceWith sort Y.Λ.bim.r lH * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ lH pc) *
            ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, e1]
      _ = balanceWith sort Y.Λ.bim.r lH * (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
            ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := by
          rw [balanceWith_balance Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))]
      _ = _ := by
          rw [hψs, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [hk, ptrR_mul_kron_one, hψs, ptrR_balance sort _ _ Y.Λ.bim.isRightActionOf _ hH, Matrix.smul_mul,
    Matrix.one_mul]

/-- **(L3), the passage cut by the place** (Lemma 15.43): for cut passages `c_T` of `X` through `T^c`, unitary on
`T^c`, passing the junctions at the place, whose padded passages are those of the lift, at a lift on which the two
actions of `p` agree, with the identification `v = l(p) v` of the corner (`φ c_V^* = (P ⊗ 1) B (1 ⊗ v)` and
`ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`): `R_T (v ⊗ Q_T) = B (1 ⊗ v) c_T` for every string `T`. -/
theorem cut_passage_rule (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (v : Matrix Y.Λ.L Xo ℂ) (hv : Y.Λ.bim.l pc * v = v)
    (hphi : Y.Λ.φ * (cp [true])ᴴ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ v))
    (hpsi : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) = (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false])
    (T : List Bool) :
    Y.R T * (v ⊗ₖ returning (shoreKindCharts M) sort pc T) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) * cp T := by
  set QT := returning (shoreKindCharts M) sort pc T with hQT
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlU
  set rU := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) with hrU
  obtain ⟨hTT, hTh, hlT, hrT⟩ := returning_place_facts hpc T
  obtain ⟨h_vv, hVh, -, -⟩ := returning_place_facts hpc [true]
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  -- the cut source of the corner
  have hCs : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * (cp [true])ᴴ = (cp [true])ᴴ := by
    have k := congrArg Matrix.conjTranspose (hcut [true])
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hVh] at k
  have hL := padding_corner_lift hpc Y (cp [true])ᴴ v hCs hphi hv T
  have hJT := padding_corner_junction hpc cp hpadT hJ T
  have hS := succ3_cutSrc (cp [true]) (cp T) (cp [false]) (cp [true])ᴴ QV (hunit [true])
  have hcT : (QT ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp T = cp T := cut_out hTT (hunit T)
  have hgram := padConc_gram (shoreKindCharts M) sort T
  -- the two readings of the padding on the cut corners
  have hE : threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) * balanceWith sort rM lU *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ lU pc))
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) * legWire QW (Y.R T * (v ⊗ₖ QT))) =
      threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) * balanceWith sort rM lU *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ lU pc))
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) *
          legWire QW (balanceWith sort rU Y.Λ.bim.l * (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) *
            cp T))) := by
    rw [← hL, hJT, Matrix.mul_assoc, hS, hgram,
      show ((balanceWith sort rM lU ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          ((QV ⊗ₖ QT) ⊗ₖ QW)) ⊗ₖ (1 : Matrix Xo Xo ℂ) =
        ((balanceWith sort rM lU ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ⊗ₖ
            (1 : Matrix Xo Xo ℂ)) * (((QV ⊗ₖ QT) ⊗ₖ QW) ⊗ₖ (1 : Matrix Xo Xo ℂ)) by
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, cut_threeLeg, h_vv, assoc_threeLeg, kron_one_threeLeg,
      balance_cut lU (isLeftActionOf_adjLeft (sort := sort)), cut_pass2, hcT, ← hpsi, pass2_psi,
      balance_psi_legWire]
  -- the partial trace over the leg `M`
  have h1 := ptrL_threeLeg_cancel _ _ _ hE
  rw [ptrL_cut hpc lU (isLeftActionOf_adjLeft (sort := sort)), Matrix.smul_kronecker, Matrix.smul_mul,
    Matrix.smul_mul] at h1
  have h2 := smul_right_injective _ hm h1
  simp only at h2
  rw [kron_psi_legWire, kron_psi_legWire] at h2
  -- the partial trace over the leg `H`
  have h3 := congrArg (fun A => ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψᴴ) * A) h2
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h3
  have h4 := ptrR_legWire_cancel _ _ _ _ h3
  rw [ptrR_psi_cut hpc Y, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul] at h4
  have h5 := smul_right_injective _ hm h4
  simp only at h5
  -- reading off the cuts
  have hRr : Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ rU pc) =
      ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) * Y.R T := (Y.isPass T).2.2.2.1 pc
  have hRl : Y.R T * (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) =
      (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T := (Y.isPass T).2.2.1 pc
  have eL : ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) *
      ((lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Y.R T * (v ⊗ₖ QT))) = Y.R T * (v ⊗ₖ QT) := by
    rw [← Matrix.mul_assoc (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) (Y.R T), ← hRl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← hRr]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hv, hrT]
  have hBl : (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rU Y.Λ.bim.l =
      balanceWith sort rU Y.Λ.bim.l * (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) :=
    balanceWith_commute_left (fun η => adjLeft_adjRight_comm _ sort _ pc η)
  have hBr : ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) * balanceWith sort rU Y.Λ.bim.l =
      balanceWith sort rU Y.Λ.bim.l * ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) :=
    balanceWith_commute_right (fun η => (Y.Λ.bim.comm η pc).symm)
  have eR : ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) *
      ((lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (balanceWith sort rU Y.Λ.bim.l *
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) * cp T))) =
      balanceWith sort rU Y.Λ.bim.l * ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) * cp T := by
    rw [← Matrix.mul_assoc (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) (balanceWith sort rU Y.Λ.bim.l), hBl,
      Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc), hBr]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)), ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [← hlr, hv, ← hcT]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hlT]
  rw [← eL, ← eR]
  simpa only [Matrix.mul_assoc] using h5

end Peel

end SymPlGH.Paper.Section15Steps
