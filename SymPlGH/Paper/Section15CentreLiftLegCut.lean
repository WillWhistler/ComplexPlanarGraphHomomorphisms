module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlacePassages
public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange
public import SymPlGH.Paper.Section15StepsLiftsLetterB0
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsDoubledLiftedChart
public import SymPlGH.Paper.Section15StepsLiftsRuleL3Concrete
public import SymPlGH.Paper.Section15StepsBothSidesJunction
public import SymPlGH.Paper.Section15BundlesCentrePairObjects

/-!
# Lemma 15.17(b), Step 6: the lift carried past the dual leg is `ψ`, on all of `X^♮ ⊗_𝒩 H`

For an object with its cut passages `c_T` and its lift at a place `p`, with the corner map `v = l(p) v` of (L3)
(`ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`), the passage of the lift through the dual leg `Vᵛ`, on the leg
`H = r(p)(𝒩 ⊗ Vᵛ)`, is `ψ` followed by the corner map:
`R_{Vᵛ} (1 ⊗ Q_H) = B (1 ⊗ v) ψ` (`dualLeg_pass`). Since `H` ends at the place on its right and the two actions of
the place agree on the lift, `R_{Vᵛ}` lands in the part of the lift at the place, so the cut of the junction by the
place after the passage is no restriction, and `ψ` is the passage followed by the cut, read on the object by `v`.

The proof reads the padding of `R_{Vᵛ}` on `M ⊗ H ⊗ Q_W`: by the junction at the place between the host `V Vᵛ` and
the last letter, the passage of the object through `V Vᵛ Vᵛ` is that through the host followed by `c_{Vᵛ}`; the
first is `ψ` after `φ` (the host), the second is `ψ (v ⊗ 1)` on `Q_W`. So the padding of `R_{Vᵛ}(1 ⊗ Q_H)` is that of
`(1 ⊗ v) ψ`, and the padding is undone by the partial traces over the two legs (`unpadGen_padGen`).

Paper: Lemma 15.17(b), Step 6 (the partial traces; `υ_J` and `R^cut` of Lemma 15.68); (L3); Lemma 15.43(iv).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section LegCutGeneric

variable {A A' B B' Xt : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype Xt] [DecidableEq Xt]

/-- **The successive passage of two maps**, first `a` through the first string, then `b` through the second:
`(a ⋆ b)(((s, t), x), (x₀, (s₀, t₀))) = Σ_y a((s, y), (x₀, s₀)) b((t, x), (y, t₀))`. -/
def legSucc (a : Matrix (A × Xt) (Xt × A') ℂ) (b : Matrix (B × Xt) (Xt × B') ℂ) :
    Matrix ((A × B) × Xt) (Xt × (A' × B')) ℂ :=
  Matrix.of fun i j => ∑ y, a (i.1.1, y) (j.1, j.2.1) * b (i.1.2, i.2) (y, j.2.2)

theorem successiveCarrierPassage_eq_legSucc (a : Matrix (A × Xt) (Xt × A) ℂ) (b : Matrix (B × Xt) (Xt × B) ℂ) :
    successiveCarrierPassage a b = legSucc a b := by
  ext ⟨⟨s, t⟩, x⟩ ⟨x₀, ⟨s₀, t₀⟩⟩
  rw [SymPlGH.CopyPartition.successiveCarrierPassage_apply]
  rfl

theorem legSucc_mul_kron {A'' B'' : Type} [Fintype A''] [DecidableEq A''] [Fintype B''] [DecidableEq B'']
    (a : Matrix (A × Xt) (Xt × A') ℂ) (b : Matrix (B × Xt) (Xt × B') ℂ) (f : Matrix A' A'' ℂ)
    (g : Matrix B' B'' ℂ) :
    legSucc a b * ((1 : Matrix Xt Xt ℂ) ⊗ₖ (f ⊗ₖ g)) =
      legSucc (a * ((1 : Matrix Xt Xt ℂ) ⊗ₖ f)) (b * ((1 : Matrix Xt Xt ℂ) ⊗ₖ g)) := by
  ext ⟨⟨s, t⟩, x⟩ ⟨x₀, ⟨s₀, t₀⟩⟩
  simp only [legSucc, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem kron_mul_legSucc {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    (a : Matrix (A × Xt) (Xt × A') ℂ) (b : Matrix (B × Xt) (Xt × B') ℂ) (f : Matrix A₀ A ℂ)
    (g : Matrix B₀ B ℂ) :
    ((f ⊗ₖ g) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legSucc a b =
      legSucc ((f ⊗ₖ (1 : Matrix Xt Xt ℂ)) * a) ((g ⊗ₖ (1 : Matrix Xt Xt ℂ)) * b) := by
  ext ⟨⟨s, t⟩, x⟩ ⟨x₀, ⟨s₀, t₀⟩⟩
  simp only [legSucc, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

end LegCutGeneric

section PadGeneric

variable {Mt Ut Ht Lt Xt : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut] [Fintype Ht]
  [DecidableEq Ht] [Fintype Lt] [DecidableEq Lt] [Fintype Xt] [DecidableEq Xt]

/-- **The passage through the host read through the lift**: `(1 ⊗ ψ)(φ ⊗ 1)`, from `X ⊗ M ⊗ U` to `M ⊗ U ⊗ X`. -/
def hostThrough (φ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (ψ : Matrix (Ut × Xt) (Lt × Ut) ℂ) :
    Matrix ((Mt × Ut) × Xt) (Xt × (Mt × Ut)) ℂ :=
  ((1 : Matrix Mt Mt ℂ) ⊗ₖ ψ).submatrix (Equiv.prodAssoc Mt Ut Xt) id *
    (φ ⊗ₖ (1 : Matrix Ut Ut ℂ)).submatrix (Equiv.prodAssoc Mt Lt Ut).symm (Equiv.prodAssoc Xt Mt Ut).symm

/-- **The padding of `(1 ⊗ v) ψ₁` is the host followed by `ψ₂ (v ⊗ 1)`.** -/
theorem legSucc_hostThrough (φ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (ψ₁ : Matrix (Ut × Xt) (Lt × Ut) ℂ)
    (ψ₂ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (v : Matrix Lt Xt ℂ) :
    legSucc (hostThrough φ ψ₁) (ψ₂ * (v ⊗ₖ (1 : Matrix Ht Ht ℂ))) =
      padA2 (Mt := Mt) (Ut := Ut) ψ₂ * padA3 (Mt := Mt) (Ht := Ht) (((1 : Matrix Ut Ut ℂ) ⊗ₖ v) * ψ₁) *
        padA4 (Ut := Ut) (Ht := Ht) φ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨x₀, ⟨⟨m₀, u₀⟩, h₀⟩⟩
  simp only [legSucc, hostThrough, padA2, padA3, padA4, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.trans_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Equiv.coe_refl, Equiv.refl_symm, Prod.map, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

/-- Cuts of the three inputs of the padding pass into its three factors. -/
theorem padGen_mul_cuts {Tp : Type} [Fintype Tp] [DecidableEq Tp] (C : Matrix Tp ((Mt × Ut) × Ht) ℂ)
    (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (φ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (Q1 : Matrix Mt Mt ℂ) (Q2 : Matrix Ut Ut ℂ) (Q3 : Matrix Ht Ht ℂ) :
    padGen C ψ φ Y * ((1 : Matrix Xt Xt ℂ) ⊗ₖ ((Q1 ⊗ₖ Q2) ⊗ₖ Q3)) =
      padGen C (ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Q3)) (φ * ((1 : Matrix Xt Xt ℂ) ⊗ₖ Q1))
        (Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Q2)) := by
  have e : padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ *
      ((1 : Matrix Xt Xt ℂ) ⊗ₖ ((Q1 ⊗ₖ Q2) ⊗ₖ Q3)) =
      padA2 (Mt := Mt) (Ut := Ut) (ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Q3)) *
        padA3 (Mt := Mt) (Ht := Ht) (Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Q2)) *
        padA4 (Ut := Ut) (Ht := Ht) (φ * ((1 : Matrix Xt Xt ℂ) ⊗ₖ Q1)) := by
    ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨x₀, ⟨⟨m₀, u₀⟩, h₀⟩⟩
    simp only [padA2, padA3, padA4, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.trans_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
      Equiv.coe_refl, Equiv.refl_symm, Prod.map, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
    l3_sum_solve
  unfold padGen
  simp only [Matrix.mul_assoc] at e ⊢
  rw [e]

/-- A map of the lift on the output of `Y` passes to the input of `ψ`. -/
theorem padGen_out_lift {Tp : Type} [Fintype Tp] [DecidableEq Tp] (C : Matrix Tp ((Mt × Ut) × Ht) ℂ)
    (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (φ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (r : Matrix Lt Lt ℂ) :
    padGen C ψ φ (((1 : Matrix Ut Ut ℂ) ⊗ₖ r) * Y) = padGen C (ψ * (r ⊗ₖ (1 : Matrix Ht Ht ℂ))) φ Y := by
  have e : padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) (((1 : Matrix Ut Ut ℂ) ⊗ₖ r) * Y) =
      padA2 (Mt := Mt) (Ut := Ut) (ψ * (r ⊗ₖ (1 : Matrix Ht Ht ℂ))) * padA3 (Mt := Mt) (Ht := Ht) Y := by
    ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨⟨⟨m₀, l₀⟩, u₀⟩, h₀⟩
    simp only [padA2, padA3, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.trans_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
      Equiv.coe_refl, Equiv.refl_symm, Prod.map, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
    split_ifs
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rfl
  unfold padGen
  rw [Matrix.mul_assoc (C ⊗ₖ (1 : Matrix Xt Xt ℂ)), e, ← Matrix.mul_assoc]

/-- `1 ⊗ B Y ⊗ 1` is `B` beside the other wires after `1 ⊗ Y ⊗ 1`. -/
theorem padA3_bal_mul (Bl : Matrix (Ut × Lt) (Ut × Lt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) (Bl * Y) = onUL (Mt := Mt) (Ht := Ht) Bl * padA3 Y := by
  ext ⟨a, u, l, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  simp only [padA3, onUL, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply,
    Equiv.refl_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]

end PadGeneric

section DualLeg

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
local notation "QW" => returning (shoreKindCharts M) sort pc [false]
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "rH" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [false])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

/-- `ψ` reads its input on the leg `H` and on the product over `𝒩`, and the place acts alike through it on the
lift and on `H`: `ψ (1 ⊗ Q_H) = ψ`, `ψ B = ψ`, `ψ (r(p) ⊗ 1) = ψ (1 ⊗ Q_W)`. -/
theorem psi_leg_facts (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = Y.Λ.ψ ∧
      Y.Λ.ψ * balanceWith sort Y.Λ.bim.r lH = Y.Λ.ψ ∧
      Y.Λ.ψ * (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) = Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW) := by
  obtain ⟨-, hQi, -, -, -⟩ := isPlace_legs hpc
  set B := balanceWith sort Y.Λ.bim.r lH with hB
  have hψs : Y.Λ.ψᴴ * Y.Λ.ψ = B * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := Y.Λ.ψ_source
  have hpi : Y.Λ.ψ * (Y.Λ.ψᴴ * Y.Λ.ψ) = Y.Λ.ψ := by
    have k := fixed_of_partialIsometry Y.Λ.ψᴴ (by
      rw [Matrix.conjTranspose_conjTranspose, Y.Λ.ψ_range, ← Matrix.mul_kronecker_mul, hQi, Matrix.one_mul])
    rw [Matrix.conjTranspose_conjTranspose] at k
    have k2 := congrArg Matrix.conjTranspose k
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at k2
    exact k2
  have hcomm : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * B = B * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) :=
    balanceWith_commute_right (fun η => (adjLeft_adjRight_comm _ sort _ η pc).symm)
  have hBB : B * B = B := balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))
  have hQQ : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) =
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQi]
  have h1 : Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = Y.Λ.ψ := by
    calc Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)
        = Y.Λ.ψ * (Y.Λ.ψᴴ * Y.Λ.ψ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := by rw [hpi]
      _ = Y.Λ.ψ * (B * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh))) := by
          rw [hψs]; simp only [Matrix.mul_assoc]
      _ = Y.Λ.ψ := by rw [hQQ, ← hψs, hpi]
  have h2 : Y.Λ.ψ * B = Y.Λ.ψ := by
    calc Y.Λ.ψ * B = Y.Λ.ψ * (Y.Λ.ψᴴ * Y.Λ.ψ) * B := by rw [hpi]
      _ = Y.Λ.ψ * (B * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * B)) := by rw [hψs]; simp only [Matrix.mul_assoc]
      _ = Y.Λ.ψ * (B * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) := by rw [hcomm, ← Matrix.mul_assoc B B, hBB]
      _ = Y.Λ.ψ := by rw [← hψs, hpi]
  refine ⟨h1, h2, ?_⟩
  have hbal := balanceWith_balance (sort := sort) Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort)
    (Y := strType q [false])) pc
  have hW : QW = lH pc * Qh := rfl
  have hk : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW) =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ lH pc) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := by
    rw [hW, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hlq : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ lH pc) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ lH pc) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      adjLeft_adjRight_comm _ sort _ pc pc]
  calc Y.Λ.ψ * (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix Gh Gh ℂ))
      = Y.Λ.ψ * B * (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by rw [h2]
    _ = Y.Λ.ψ * (B * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ lH pc)) := by rw [Matrix.mul_assoc, hbal]
    _ = Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ lH pc) := by rw [← Matrix.mul_assoc, h2]
    _ = Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW) := by rw [hk, hlq, ← Matrix.mul_assoc, h1]

/-- **The passage of the lift through the dual leg, on `H`, is `ψ` read at the place** (Lemma 15.17(b), Step 6;
Lemma 15.68, `R^cut`; (L3)): for an object with cut passages `c_T` through the strings `T^c`, unitary on `T^c` and
passing the junctions at the place, whose padded passages are those of the lift, at a lift on which the two actions
of the place agree, and a corner map `v = l(p) v` with `ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`:
`R_{Vᵛ} (1 ⊗ Q_H) = B (1 ⊗ v) ψ`, `B` the product over `𝒩` of `𝒩 ⊗ Vᵛ` and the lift. -/
theorem dualLeg_pass (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (v : Matrix Y.Λ.L Xo ℂ) (hv : Y.Λ.bim.l pc * v = v)
    (hpsi : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false]) :
    Y.R [false] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) =
      balanceWith sort rH Y.Λ.bim.l * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * Y.Λ.ψ) := by
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, -, -, -, hPh, -⟩ := place_data hpc
  obtain ⟨hψQ, hψB, hψr⟩ := psi_leg_facts hpc Y
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  have hWW : QW * QW = QW := (returning_place_facts hpc [false]).1
  have hEE : E * E = E := (returning_place_facts hpc (padded [])).1
  set ψ := Y.Λ.ψ with hψdef
  set φ := Y.Λ.φ with hφdef
  set R := Y.R [false] with hRdef
  set Cc := padConc (shoreKindCharts M) sort [false] with hCc
  set Bl := balanceWith sort rH Y.Λ.bim.l with hBl
  set Y₂ := ((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * ψ with hY₂
  set Y₁ := R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) with hY₁
  -- the factors at the place
  have hφP : φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = φ :=
    mul_eq_of_adj_mul _ _ (by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]) Y.Λ.φ_source
  have hcW : (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false] = cp [false] := cut_out hWW (hunit [false])
  have hs : (E ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp (padded []) = cp (padded []) := cut_out hEE (hunit (padded []))
  -- the concatenation on the cut legs is the junction at the place after the host
  have hEε : E * (εE * (Pm ⊗ₖ Qh)) = εE * (Pm ⊗ₖ Qh) := by
    have hl := strConcatTo_adjLeft (shoreKindCharts M) sort [true] [false] (padded []) rfl pc
    have hr := strConcatTo_adjRight (shoreKindCharts M) sort [true] [false] (padded []) rfl pc
    show adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort
      ((shoreKindCharts M).strCarrier (padded [])) pc * (εE * (Pm ⊗ₖ Qh)) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ εE, ← hr, Matrix.mul_assoc, ← Matrix.mul_assoc _ εE, ← hl,
      Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    show εE * ((Pm * Pm) ⊗ₖ (Qh * Qh)) = _
    rw [hP, hQ]
  set SC : Matrix (Gs × strType q (padded [false])) ((Gs × strType q (padded [])) × Gh) ℂ :=
    strConcat (shoreKindCharts M) sort (padded []) [false] with hSC
  set jC : Matrix (Gs × strType q (padded [false])) ((Gs × strType q (padded [])) × Gh) ℂ :=
    junctionCut M sort pc (padded []) [false] with hjCdef
  have hCdef : Cc = SC * (εE ⊗ₖ (1 : Matrix Gh Gh ℂ)) := rfl
  have hjC : jC = SC * (E ⊗ₖ QW) := rfl
  have hCK : Cc * ((Pm ⊗ₖ Qh) ⊗ₖ QW) = jC * ((εE * (Pm ⊗ₖ Qh)) ⊗ₖ QW) := by
    rw [hCdef, hjC, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEε, hWW]
  -- the passage through the padded string, cut at the junction, is the host followed by `c_{Vᵛ}`
  have hJJ : cX [false] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ jC) =
      (jC ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp (padded [])) (cp [false]) := by
    rw [hpadT]; exact hJ (padded []) [false]
  have hhost : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ εE) = (εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) * hostThrough φ ψ := by
    rw [← hpadT, ← Y.Λ.host, hostThrough, Matrix.mul_assoc]
  have hcW2 : (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (cp [false] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW)) =
      ψ * (v ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) := by rw [hcut, hpsi]
  have hgen : padGen Cc ψ φ R = cX [false] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc) := (Y.isPass [false]).2.2.2.2
  have hmain : padGen Cc ψ φ R * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((Pm ⊗ₖ Qh) ⊗ₖ QW)) =
      padGen Cc ψ φ Y₂ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((Pm ⊗ₖ Qh) ⊗ₖ QW)) := by
    rw [hgen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hCK,
      show (1 : Matrix Xo Xo ℂ) ⊗ₖ (jC * ((εE * (Pm ⊗ₖ Qh)) ⊗ₖ QW)) =
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ jC) *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((εE * (Pm ⊗ₖ Qh)) ⊗ₖ QW)) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hJJ, Matrix.mul_assoc, successiveCarrierPassage_eq_legSucc, legSucc_mul_kron,
      hjC, show (SC * (E ⊗ₖ QW)) ⊗ₖ (1 : Matrix Xo Xo ℂ) =
        (SC ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ((E ⊗ₖ QW) ⊗ₖ (1 : Matrix Xo Xo ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, kron_mul_legSucc,
      ← Matrix.mul_assoc, hs, hcW2,
      show (1 : Matrix Xo Xo ℂ) ⊗ₖ (εE * (Pm ⊗ₖ Qh)) =
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ εE) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm ⊗ₖ Qh)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hhost, Matrix.mul_assoc,
      show legSucc ((εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (hostThrough φ ψ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm ⊗ₖ Qh))))
          (ψ * (v ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW)) =
        ((εE ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          legSucc (hostThrough φ ψ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm ⊗ₖ Qh)))
            (ψ * (v ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW)) by
          rw [kron_mul_legSucc, Matrix.one_kronecker_one, Matrix.one_mul],
      ← legSucc_mul_kron, legSucc_hostThrough, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← hCdef]
    unfold padGen
    simp only [Matrix.mul_assoc]
    rfl
  -- reading off: both sides are the padding of a map that lands in `r(p)` on the lift
  have hRr : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ Y.Λ.bim.r pc) * R := (Y.isPass [false]).2.2.2.1 pc
  have hQQ : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) =
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ]
  have hY₁r : ((1 : Matrix Gh Gh ℂ) ⊗ₖ Y.Λ.bim.r pc) * Y₁ = Y₁ := by
    rw [hY₁, ← Matrix.mul_assoc, ← hRr, Matrix.mul_assoc, hQQ]
  have hY₂r : ((1 : Matrix Gh Gh ℂ) ⊗ₖ Y.Λ.bim.r pc) * Y₂ = Y₂ := by
    rw [hY₂, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hlr, hv]
  have hY₂Q : Y₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = Y₂ := by rw [hY₂, Matrix.mul_assoc, hψQ]
  have hpad : padGen Cc ψ φ Y₁ = padGen Cc ψ φ Y₂ := by
    have e := hmain
    rw [padGen_mul_cuts, padGen_mul_cuts, hφP, ← hψr, ← padGen_out_lift, ← padGen_out_lift, hY₂Q] at e
    rw [← hY₁r, ← hY₂r]
    exact e
  -- the product over `𝒩` before the padding does not change it
  have hgram := padConc_gram (shoreKindCharts M) sort [false]
  have hcoi : Cc * Ccᴴ = 1 := padConc_coisometry_gen (shoreKindCharts M) sort [false]
  have hψbal := lift_psi_balance Y.Λ [false]
  have hBal : padGen Cc ψ φ (Bl * Y₂) = padGen Cc ψ φ Y₂ := by
    set Bh := balanceWith sort rH lH with hBh
    set Xm := ((1 : Matrix Gm Gm ℂ) ⊗ₖ Bh).submatrix (Equiv.prodAssoc Gm Gh Gh) (Equiv.prodAssoc Gm Gh Gh) with hXm
    have hXX : Xm * Xm = Xm := by
      rw [hXm, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        balanceWith_idem (isRightActionOf_adjRight _) (isLeftActionOf_adjLeft (sort := sort))]
    have hCX : Cc * Xm = Cc := by
      have h0 : Cc = Cc * (Ccᴴ * Cc) := by rw [← Matrix.mul_assoc, hcoi, Matrix.one_mul]
      rw [h0, hgram, Matrix.mul_assoc, Matrix.mul_assoc, hXX]
    unfold padGen
    rw [padA3_bal_mul, ← Matrix.mul_assoc _ (onUL Bl), Matrix.mul_assoc (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)) (padA2 ψ),
      ← padA2_onUL ψ Bh Bl hψbal, ← Matrix.mul_assoc (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)), ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hCX]
  -- the padding is undone by the partial traces over the two legs
  have hBB : Bl * Bl = Bl := balanceWith_idem (isRightActionOf_adjRight _) Y.Λ.bim.isLeftActionOf
  have htrM : ptrL ((Pm ⊗ₖ (1 : Matrix Gh Gh ℂ)) * balanceWith sort rM lH) = legSize M • 1 :=
    ptrL_balance sort _ _ (isLeftActionOf_adjLeft (sort := sort)) _ hM
  have htrH : ptrR (ψᴴ * ψ) = legSize M • 1 := by
    rw [hψdef, Y.Λ.ψ_source]; exact ptrR_balance sort _ _ Y.Λ.bim.isRightActionOf _ hH
  have hPc : ∀ η, Pm * rM η = rM η * Pm := fun η => adjLeft_adjRight_comm _ sort _ pc η
  have hY₁l : ∀ η, Y₁ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y₁ := by
    intro η
    calc Y₁ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ))
        = R * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
          rw [hY₁, Matrix.mul_assoc]
      _ = R * ((Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one]
      _ = (lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y₁ := by
          rw [← Matrix.mul_assoc, (Y.isPass [false]).2.2.1 η, Matrix.mul_assoc]
  have hRfix : Bl * R = R := by
    have hRR : Rᴴ * R = balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
      (Y.isPass [false]).1
    have k := fixed_of_partialIsometry R (by
      rw [hRR]; exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort)))
    rw [hBl, ← (Y.isPass [false]).2.1]; exact k
  have hY₁t : Bl * Y₁ = Y₁ := by rw [hY₁, ← Matrix.mul_assoc, hRfix]
  have hY₃l : ∀ η, (Bl * Y₂) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Bl * Y₂) := by
    intro η
    have hc : (lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bl = Bl * (lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) :=
      balanceWith_commute_left (fun η' => adjLeft_adjRight_comm _ sort _ η η')
    have hψl : ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ := Y.Λ.ψ_left η
    have hvl : ((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
        (lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ v) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    calc Bl * Y₂ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ))
        = Bl * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * (ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)))) := by
          rw [hY₂]; simp only [Matrix.mul_assoc]
      _ = Bl * ((lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y₂) := by
          rw [hψl, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ v), hvl, Matrix.mul_assoc]
      _ = (lH η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Bl * Y₂) := by
          rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
  have hY₃t : Bl * (Bl * Y₂) = Bl * Y₂ := by rw [← Matrix.mul_assoc, hBB]
  have k₁ := unpadGen_padGen sort Cc ψ φ Y₁ Pm rM lH rH Y.Λ.bim.l lH (isRightActionOf_adjRight _)
    (isLeftActionOf_adjLeft (sort := sort)) hPc hgram hψbal Y.Λ.φ_range hY₁l hY₁t _ _ htrM htrH
  have k₃ := unpadGen_padGen sort Cc ψ φ (Bl * Y₂) Pm rM lH rH Y.Λ.bim.l lH (isRightActionOf_adjRight _)
    (isLeftActionOf_adjLeft (sort := sort)) hPc hgram hψbal Y.Λ.φ_range hY₃l hY₃t _ _ htrM htrH
  rw [hBal, ← hpad, k₁] at k₃
  exact smul_right_injective _ (mul_ne_zero hm hm) k₃

/-- **`dualLeg_pass` at the corner map of (L3)** (Lemma 15.17(b), Step 6; Lemma 15.68, `R^cut`): with
`v = l(p) w`, `w = cornerW` the corner map of the cut passage `c_{Vᵛ}`, `R_{Vᵛ} (1 ⊗ Q_H) = B (1 ⊗ v) ψ`. -/
theorem dualLeg_pass_corner (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c₀ : ℂ) • 1) :
    Y.R [false] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) =
      balanceWith sort rH Y.Λ.bim.l *
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]))) * Y.Λ.ψ) := by
  obtain ⟨-, -, -, hpp, -, -, -, -, -⟩ := place_data hpc
  have hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) :=
    hJ [true] [false]
  have hpad : cX [] = cp (padded []) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc [true])) *
      (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc [true]))ᴴ =
      returning (shoreKindCharts M) sort pc [true] ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [hcut]; exact hunit [true]
  have hv : Y.Λ.bim.l pc * (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) = Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) := by
    rw [← Matrix.mul_assoc, ← (Y.Λ.bim.isLeftActionOf).mul, hpp]
  exact dualLeg_pass hpc Y cp hcut hunit hpadT hJ hlr _ hv (psi_corner hpc Y cp hj hpad hC c₀ hc hgram)

end DualLeg

section DualLegAtPlace

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}

include lxfer in
/-- **The lift of an object of grade zero carried past the dual leg, on `H`, is `ψ` read at the place** (Lemma
15.17(b), Step 6; Lemma 15.68, `R^cut`; (L3)), at the passages of Lemma 15.39: with the corner map
`v = l(p) w` of the cut passages, `R_{Vᵛ} (1 ⊗ Q_H) = B (1 ⊗ v) ψ`. -/
theorem dualLeg_pass_lifted (hpc : IsPlace M bundleSort pc)
    {X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))} (Y : Lifted X)
    (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) bundleSort pc * (legCap (shoreKindCharts M) bundleSort pc)ᴴ = (c₀ : ℂ) • 1) :
    Y.R [false] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          Y.Λ.bim.l *
        (((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false])
            (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]) ℂ) ⊗ₖ
          (Y.Λ.bim.l pc * cornerW Y c₀ (cutComp d X.word X.incl
            (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false]))
            (returning (shoreKindCharts M) bundleSort pc [false])))) * Y.Λ.ψ) := by
  have hk : ∀ T, CutKeeps d X.word X.incl
      (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) :=
    fun T => X.cutKeepsAt xfer conj keep ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)
  set cp : ∀ T : List Bool, Matrix (((shoreFamily M).Tup bundleSort × strType q T) × X.Xo)
      (X.Xo × ((shoreFamily M).Tup bundleSort × strType q T)) ℂ :=
    fun T => cutComp d X.word X.incl
      (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) with hcp
  have hcut : ∀ T, cp T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = cp T := by
    intro T
    simp only [hcp, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_place_facts hpc T).1]
  have hU : ∀ T, (cp T)ᴴ * cp T = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T ∧
      cp T * (cp T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) :=
    fun T => cutComp_unitary_at X.iso ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T) (hk T)
  have hpadT : ∀ T, X.pass T = cp (padded T) := fun T => rfl
  have hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * successiveCarrierPassage (cp T) (cp T') :=
    fun T T' => cutComp_junction hpc
      (Corner.bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d bundleSort hpc) X.iso T T' (hk T)
  have hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc :=
    (Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y).2.2.1
  exact dualLeg_pass_corner hpc Y cp hcut (fun T => (hU T).2) hpadT hJ hlr c₀ hc hgram

include lxfer in
/-- **`dualLeg_pass_lifted` at the lift of a bundle**, for instance that of the pairs of loops `pairLoopsBundle … true`
(the lift of `J`). -/
theorem dualLeg_pass_bundle (hpc : IsPlace M bundleSort pc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) bundleSort pc * (legCap (shoreKindCharts M) bundleSort pc)ᴴ = (c₀ : ℂ) • 1) :
    B.base.R [false] * ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          B.base.Λ.bim.l *
        (((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false])
            (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]) ℂ) ⊗ₖ
          (B.base.Λ.bim.l pc * cornerW B.base c₀ (cutComp d B.X.word B.X.incl
            (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false]))
            (returning (shoreKindCharts M) bundleSort pc [false])))) * B.base.Λ.ψ) :=
  dualLeg_pass_lifted M lxfer xfer roots conj keep positive d hpc B.base c₀ hc hgram

end DualLegAtPlace

end SymPlGH.Paper.Section15Steps
