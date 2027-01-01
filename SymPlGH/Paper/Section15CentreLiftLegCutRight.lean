module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlacePassages
public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange
public import SymPlGH.Paper.Section15StepsLiftsLetterB0
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsStringsAssoc
public import SymPlGH.Paper.Section15CentreLiftLegCut

/-!
# Lemma 15.17(b), Step 6: the lift carried past the leg is `φ`, on all of `X^♮ ⊗_𝒩 M`

For an object with its cut passages `c_T` and its lift at a place `p` that is a single point of the lists, with the
corner map `v` of (L3), the passage of the lift through the leg `V`, read on the object by `v` and cut on the leg by
`M = l(p)(𝒩 ⊗ V)`, is `φ`: `R_V (r(p) ⊗ P) = φ (v^* ⊗ 1)` (`leg_pass`), hence `R_V (v ⊗ P) = φ` (`leg_pass_corner`).
So `φ` is the passage of the lift through `V` followed by the cut of the junction by the place (`R^cut` of
Lemma 15.68), read on the object.

The proof reads the padding of `R_V` on `Q_V ⊗ M ⊗ H`: by the junction at the place between the first letter and the
host `V Vᵛ`, the passage of the object through `V V Vᵛ` is `c_V` followed by that through the host; the first is
`(1 ⊗ v^*) φ` on `Q_V`, the second is `ψ` after `φ` (the host). So the padding of `R_V (1 ⊗ P)` is that of
`φ (v^* ⊗ 1)`, and the padding is undone by the partial traces over the two legs (`unpadGen_padGen`).

Paper: Lemma 15.17(b), Step 6 (the partial traces; `υ′` and `b′`); Lemma 15.68 (`R^cut`); (L3); Lemma 15.43(iv).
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

section LegGeneric

variable {A A' B B' Xt : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype Xt] [DecidableEq Xt]

/-- **The successive passage of two maps** through two strings, `a` first:
`(a ⋆ b)(((s, t), x), (x₀, (s₀, t₀))) = Σ_y a((s, y), (x₀, s₀)) b((t, x), (y, t₀))`. -/
def legSuccR (a : Matrix (A × Xt) (Xt × A') ℂ) (b : Matrix (B × Xt) (Xt × B') ℂ) :
    Matrix ((A × B) × Xt) (Xt × (A' × B')) ℂ :=
  Matrix.of fun i j => ∑ y, a (i.1.1, y) (j.1, j.2.1) * b (i.1.2, i.2) (y, j.2.2)

theorem successiveCarrierPassage_eq_legSuccR (a : Matrix (A × Xt) (Xt × A) ℂ) (b : Matrix (B × Xt) (Xt × B) ℂ) :
    successiveCarrierPassage a b = legSuccR a b := by
  ext ⟨⟨s, t⟩, x⟩ ⟨x₀, ⟨s₀, t₀⟩⟩
  rw [SymPlGH.CopyPartition.successiveCarrierPassage_apply]
  rfl

theorem legSuccR_mul_kron {A'' B'' : Type} [Fintype A''] [DecidableEq A''] [Fintype B''] [DecidableEq B'']
    (a : Matrix (A × Xt) (Xt × A') ℂ) (b : Matrix (B × Xt) (Xt × B') ℂ) (f : Matrix A' A'' ℂ)
    (g : Matrix B' B'' ℂ) :
    legSuccR a b * ((1 : Matrix Xt Xt ℂ) ⊗ₖ (f ⊗ₖ g)) =
      legSuccR (a * ((1 : Matrix Xt Xt ℂ) ⊗ₖ f)) (b * ((1 : Matrix Xt Xt ℂ) ⊗ₖ g)) := by
  ext ⟨⟨s, t⟩, x⟩ ⟨x₀, ⟨s₀, t₀⟩⟩
  simp only [legSuccR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

theorem kron_mul_legSuccR {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    (a : Matrix (A × Xt) (Xt × A') ℂ) (b : Matrix (B × Xt) (Xt × B') ℂ) (f : Matrix A₀ A ℂ)
    (g : Matrix B₀ B ℂ) :
    ((f ⊗ₖ g) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legSuccR a b =
      legSuccR ((f ⊗ₖ (1 : Matrix Xt Xt ℂ)) * a) ((g ⊗ₖ (1 : Matrix Xt Xt ℂ)) * b) := by
  ext ⟨⟨s, t⟩, x⟩ ⟨x₀, ⟨s₀, t₀⟩⟩
  simp only [legSuccR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  l3_sum_solve

end LegGeneric

section PadGenericR

variable {Mt Ut Ht Lt Xt : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut] [Fintype Ht]
  [DecidableEq Ht] [Fintype Lt] [DecidableEq Lt] [Fintype Xt] [DecidableEq Xt]

/-- **The passage through the host read through the lift**: `(1 ⊗ ψ)(φ ⊗ 1)`, from `X ⊗ U ⊗ H` to `U ⊗ H ⊗ X`. -/
def hostThroughR (φ : Matrix (Ut × Lt) (Xt × Ut) ℂ) (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) :
    Matrix ((Ut × Ht) × Xt) (Xt × (Ut × Ht)) ℂ :=
  ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ).submatrix (Equiv.prodAssoc Ut Ht Xt) id *
    (φ ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix (Equiv.prodAssoc Ut Lt Ht).symm (Equiv.prodAssoc Xt Ut Ht).symm

/-- **The padding of `φ (v^* ⊗ 1)` is `(1 ⊗ v^*) φ₁` followed by the host**, the first letter and the host
reassociated. -/
theorem pad_phi_eq_legSuccR (φ₁ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (φ : Matrix (Ut × Lt) (Xt × Ut) ℂ)
    (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (v : Matrix Lt Xt ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) (φ * (vᴴ ⊗ₖ (1 : Matrix Ut Ut ℂ))) *
        padA4 (Ut := Ut) (Ht := Ht) φ₁ =
      (legSuccR (((1 : Matrix Mt Mt ℂ) ⊗ₖ vᴴ) * φ₁) (hostThroughR φ ψ)).submatrix
        (Equiv.prodCongr (Equiv.prodAssoc Mt Ut Ht) (Equiv.refl Xt))
        (Equiv.prodCongr (Equiv.refl Xt) (Equiv.prodAssoc Mt Ut Ht)) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨x₀, ⟨⟨m₀, u₀⟩, h₀⟩⟩
  simp only [legSuccR, hostThroughR, padA2, padA3, padA4, Matrix.mul_apply, Matrix.of_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, id, Prod.map_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Equiv.coe_refl, Equiv.refl_symm, Prod.map, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

/-- Cuts of the inputs of the host pass into its two factors. -/
theorem hostThroughR_mul_cuts (φ : Matrix (Ut × Lt) (Xt × Ut) ℂ) (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ)
    (Q2 : Matrix Ut Ut ℂ) (Q3 : Matrix Ht Ht ℂ) :
    hostThroughR φ ψ * ((1 : Matrix Xt Xt ℂ) ⊗ₖ (Q2 ⊗ₖ Q3)) =
      hostThroughR (φ * ((1 : Matrix Xt Xt ℂ) ⊗ₖ Q2)) (ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Q3)) := by
  ext ⟨⟨u, h⟩, x⟩ ⟨x₀, ⟨u₀, h₀⟩⟩
  simp only [hostThroughR, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  l3_sum_solve

/-- A map of the lift on the output of `φ` passes to the input of `Y`. -/
theorem padGen_in_lift {Tp : Type} [Fintype Tp] [DecidableEq Tp] (C : Matrix Tp ((Mt × Ut) × Ht) ℂ)
    (ψ : Matrix (Ht × Xt) (Lt × Ht) ℂ) (φ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (r : Matrix Lt Lt ℂ) :
    padGen C ψ (((1 : Matrix Mt Mt ℂ) ⊗ₖ r) * φ) Y = padGen C ψ φ (Y * (r ⊗ₖ (1 : Matrix Ut Ut ℂ))) := by
  have e : padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) (((1 : Matrix Mt Mt ℂ) ⊗ₖ r) * φ) =
      padA3 (Mt := Mt) (Ht := Ht) (Y * (r ⊗ₖ (1 : Matrix Ut Ut ℂ))) * padA4 (Ut := Ut) (Ht := Ht) φ := by
    ext ⟨m, u, l, h⟩ ⟨x₀, ⟨⟨m₀, u₀⟩, h₀⟩⟩
    simp only [padA3, padA4, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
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
  rw [Matrix.mul_assoc _ (padA3 Y), e, ← Matrix.mul_assoc]

/-- Cuts of the three inputs of the padding pass into its three factors. -/
theorem padGen_mul_cutsR {Tp : Type} [Fintype Tp] [DecidableEq Tp] (C : Matrix Tp ((Mt × Ut) × Ht) ℂ)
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

end PadGenericR

section DualCut

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "rH" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [false])

/-- **The lift at the junction, cut on the dual leg, leaves the dual leg alone** (Lemma 15.17(b), Step 6, `υ′ = υ c^*`;
(5′)): if the passage through `Vᵛ` on `H` is `ψ` read at the place, `R_{Vᵛ} (1 ⊗ Q_H) = B (1 ⊗ v) ψ`
(`dualLeg_pass`), then `ψ R_{Vᵛ}^* ((1 ⊗ v)(Q_H ⊗ 1)) = Q_H ⊗ 1`. -/
theorem dualLeg_cut_one (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (v : Matrix Y.Λ.L Xo ℂ)
    (hA : Y.R [false] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) =
      balanceWith sort rH Y.Λ.bim.l * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * Y.Λ.ψ)) :
    Y.Λ.ψ * ((Y.R [false])ᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)))) =
      Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  obtain ⟨-, hQi, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, -, -, hQh, -, -⟩ := place_data hpc
  set R := Y.R [false] with hRdef
  set ψ := Y.Λ.ψ with hψdef
  set B := balanceWith sort rH Y.Λ.bim.l with hB
  obtain ⟨hRR, hRR', -, -, -⟩ := Y.isPass [false]
  have hBB : B * B = B := balanceWith_idem (isRightActionOf_adjRight _) Y.Λ.bim.isLeftActionOf
  -- `R^* B = R^*`
  have hRb : Rᴴ * B = Rᴴ := by
    have := mul_eq_of_adj_mul Rᴴ (R * Rᴴ) (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
      (by rw [hRR', hBB]) (by rw [Matrix.conjTranspose_conjTranspose])
    rwa [hRR'] at this
  -- `ψ^* ψ ψ^* = ψ^*`
  have hQ2 : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hQi, Matrix.one_mul]
  have hQ2h : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ))ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh]
  have hψp : ψᴴ * (ψ * ψᴴ) = ψᴴ := by
    have := mul_eq_of_adj_mul ψᴴ (ψ * ψᴴ) (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
      (by rw [Y.Λ.ψ_range, hQ2]) (by rw [Matrix.conjTranspose_conjTranspose])
    exact this
  -- `R^* (1 ⊗ v)(Q_H ⊗ 1) = ψ^*`
  have key : Rᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ))) = ψᴴ := by
    calc Rᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)))
        = Rᴴ * B * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * ψ) * ψᴴ := by
          rw [hRb, show (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = ψ * ψᴴ from Y.Λ.ψ_range.symm]
          simp only [Matrix.mul_assoc]
      _ = Rᴴ * (R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) * ψᴴ := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = ψᴴ * ψ * ψᴴ := by rw [← Matrix.mul_assoc, hRR, ← Y.Λ.ψ_source]
      _ = ψᴴ := by rw [Matrix.mul_assoc, hψp]
  rw [key, Y.Λ.ψ_range]

end DualCut

section LegPass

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
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lU" => adjLeft (Y := strType q [true]) (shoreFamily M) sort
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

/-- **The passage of the lift through the leg, cut on `M`, is `φ` read at the place** (Lemma 15.17(b), Step 6;
Lemma 15.68, `R^cut`; (L3)): for an object with cut passages `c_T`, unitary on `T^c`, passing the junctions at the place,
whose padded passages are those of the lift, at a lift on which the two actions of a single-point place agree, and a
corner map `v` with `(1 ⊗ v^*) φ (1 ⊗ Q_V) = c_V`: `R_V (r(p) ⊗ P) = φ (v^* ⊗ 1)`. -/
theorem leg_pass (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (v : Matrix Y.Λ.L Xo ℂ) (g₀ : Gs)
    (hphi1 : ((1 : Matrix Gm Gm ℂ) ⊗ₖ vᴴ) * (Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) = cp [true])
    (hlv : ∀ η, vᴴ * Y.Λ.bim.l η = η g₀ • vᴴ) (hvr : vᴴ * Y.Λ.bim.r pc = vᴴ)
    (hPη : ∀ η, lU η * Pm = η g₀ • Pm) :
    Y.R [true] * (Y.Λ.bim.r pc ⊗ₖ Pm) = Y.Λ.φ * (vᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, -, -, hQh, hPh, -⟩ := place_data hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  set ψ := Y.Λ.ψ with hψdef
  set φ := Y.Λ.φ with hφdef
  set R := Y.R [true] with hRdef
  set Cc := padConc (shoreKindCharts M) sort [true] with hCc
  set r := Y.Λ.bim.r pc with hrdef
  set Y₁ := R * (r ⊗ₖ Pm) with hY₁
  set Y₂ := φ * (vᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) with hY₂
  -- the factors at the place
  have hφP : φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = φ :=
    mul_eq_of_adj_mul _ _ (by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]) Y.Λ.φ_source
  have hψQ : ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = ψ := (psi_leg_facts hpc Y).1
  have hφB : balanceWith sort rM Y.Λ.bim.l * φ = φ := lift_phi_balance Y hP
  have hPφ : (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * φ = φ := by
    have h1 : φ * (φᴴ * φ) = φ := by rw [Y.Λ.φ_source, hφP]
    calc (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * φ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (φ * φᴴ) * φ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h1]
      _ = φ * φᴴ * φ := by
          rw [Y.Λ.φ_range, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]
      _ = φ := by rw [Matrix.mul_assoc, h1]
  -- the padding read on the cut corners
  have hgen : padGen Cc ψ φ R = cX [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc) := (Y.isPass [true]).2.2.2.2
  have hmain : padGen Cc ψ φ R * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ Pm) ⊗ₖ Qh)) =
      padGen Cc ψ φ Y₂ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ Pm) ⊗ₖ Qh)) := by
    have hVV : QV * QV = QV := (returning_place_facts hpc [true]).1
    have hEE : E * E = E := (returning_place_facts hpc (padded [])).1
    set e := Equiv.prodAssoc Gm Gm Gh with he
    set SC : Matrix (Gs × strType q (padded [true])) (Gm × (Gs × strType q (padded []))) ℂ :=
      strConcatTo (shoreKindCharts M) sort [true] (padded []) (padded [true]) rfl with hSC
    set jC : Matrix (Gs × strType q (padded [true])) (Gm × (Gs × strType q (padded []))) ℂ :=
      junctionCut M sort pc [true] (padded []) with hjCdef
    have hjC : jC = SC * (QV ⊗ₖ E) := rfl
    -- the padding concatenation, the first letter apart from the host
    have hassoc : Cc = (SC * ((1 : Matrix Gm Gm ℂ) ⊗ₖ εE)).submatrix id e := by
      have ha := strConcat_assoc (shoreKindCharts M) sort [true] [true] [false] (padded [true]) rfl rfl
      have h1 : SC * ((1 : Matrix Gm Gm ℂ) ⊗ₖ εE) = Cc.submatrix id e.symm := ha
      rw [h1, Matrix.submatrix_submatrix]
      ext i j
      simp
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
    have hK : (QV ⊗ₖ Pm) ⊗ₖ Qh = (QV ⊗ₖ (Pm ⊗ₖ Qh)).submatrix e e := by
      ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
      simp [he, Matrix.kroneckerMap_apply, mul_assoc]
    have hCK : Cc * ((QV ⊗ₖ Pm) ⊗ₖ Qh) = (jC * (QV ⊗ₖ (εE * (Pm ⊗ₖ Qh)))).submatrix id e := by
      rw [hassoc, hK, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hjC,
        Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hVV, hEε]
    -- the passage through the padded string, cut at the junction, is `c_V` followed by the host
    have hJJ : cX [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ jC) =
        (jC ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp (padded [])) := by
      rw [hpadT]; exact hJ [true] (padded [])
    have hhost : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ εE) =
        (εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) * hostThroughR φ ψ := by
      rw [← hpadT, ← Y.Λ.host, hostThroughR, Matrix.mul_assoc]
    have hc1 : (QV ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [true] = cp [true] := cut_out hVV (hunit [true])
    have hcE : (E ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp (padded []) = cp (padded []) := cut_out hEE (hunit (padded []))
    set W := legSuccR (cp [true]) (hostThroughR φ ψ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm ⊗ₖ Qh))) with hW
    -- the left side
    have hL : padGen Cc ψ φ R * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ Pm) ⊗ₖ Qh)) =
        (((SC * ((1 : Matrix Gm Gm ℂ) ⊗ₖ εE)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * W).submatrix id
          (Equiv.prodCongr (Equiv.refl Xo) e) := by
      have hsub : (1 : Matrix Xo Xo ℂ) ⊗ₖ ((jC * (QV ⊗ₖ (εE * (Pm ⊗ₖ Qh)))).submatrix id e) =
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ (jC * (QV ⊗ₖ (εE * (Pm ⊗ₖ Qh))))).submatrix id
            (Equiv.prodCongr (Equiv.refl Xo) e) := by
        ext ⟨x, a⟩ ⟨x', b⟩
        simp [Matrix.kroneckerMap_apply]
      rw [hgen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hCK, hsub, mul_submatrix_id_right]
      congr 1
      rw [show (1 : Matrix Xo Xo ℂ) ⊗ₖ (jC * (QV ⊗ₖ (εE * (Pm ⊗ₖ Qh)))) =
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ jC) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ (εE * (Pm ⊗ₖ Qh)))) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
        ← Matrix.mul_assoc, hJJ, Matrix.mul_assoc, successiveCarrierPassage_eq_legSuccR, legSuccR_mul_kron, hcut,
        hjC, show (SC * (QV ⊗ₖ E)) ⊗ₖ (1 : Matrix Xo Xo ℂ) =
          (SC ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ((QV ⊗ₖ E) ⊗ₖ (1 : Matrix Xo Xo ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
        Matrix.mul_assoc, kron_mul_legSuccR, hc1, ← Matrix.mul_assoc, hcE,
        show (1 : Matrix Xo Xo ℂ) ⊗ₖ (εE * (Pm ⊗ₖ Qh)) =
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ εE) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm ⊗ₖ Qh)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
        ← Matrix.mul_assoc, hhost, Matrix.mul_assoc,
        show legSuccR (cp [true]) ((εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            (hostThroughR φ ψ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm ⊗ₖ Qh)))) =
          (((1 : Matrix Gm Gm ℂ) ⊗ₖ εE) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * W by
            rw [hW, kron_mul_legSuccR, Matrix.one_kronecker_one, Matrix.one_mul],
        ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    -- the right side
    have hR : padGen Cc ψ φ Y₂ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ Pm) ⊗ₖ Qh)) =
        (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * W.submatrix (Equiv.prodCongr e (Equiv.refl Xo))
          (Equiv.prodCongr (Equiv.refl Xo) e) := by
      have hY₂c : Y₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pm) =
          (φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm)) * (vᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
        rw [hY₂, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      rw [padGen_mul_cutsR, hY₂c]
      unfold padGen
      rw [Matrix.mul_assoc (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)), Matrix.mul_assoc (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)),
        pad_phi_eq_legSuccR, hphi1, ← hostThroughR_mul_cuts]
    rw [hL, hR, hassoc]
    have hk : (SC * ((1 : Matrix Gm Gm ℂ) ⊗ₖ εE)).submatrix id e ⊗ₖ (1 : Matrix Xo Xo ℂ) =
        ((SC * ((1 : Matrix Gm Gm ℂ) ⊗ₖ εE)) ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix id
          (Equiv.prodCongr e (Equiv.refl Xo)) := by
      ext ⟨a, x⟩ ⟨b, x'⟩
      simp [Matrix.kroneckerMap_apply]
    rw [hk, Matrix.submatrix_mul_equiv]
  -- the cut on `M` read on the lift
  have hφQ : φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ r) * φ := by
    have e : (1 : Matrix Xo Xo ℂ) ⊗ₖ QV =
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM pc) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; rfl
    rw [e, ← Matrix.mul_assoc, hφP]
    exact Y.Λ.φ_right pc
  have hY₂P : Y₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pm) * (r ⊗ₖ (1 : Matrix Gm Gm ℂ)) = Y₂ := by
    rw [hY₂, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    rw [hvr, show vᴴ ⊗ₖ Pm = ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * (vᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hφP]
  have hY₁P : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pm) * (r ⊗ₖ (1 : Matrix Gm Gm ℂ)) = Y₁ := by
    rw [hY₁, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hpad : padGen Cc ψ φ Y₁ = padGen Cc ψ φ Y₂ := by
    have e := hmain
    rw [padGen_mul_cutsR, padGen_mul_cutsR, hψQ, hφQ, padGen_in_lift, padGen_in_lift, hY₁P, hY₂P] at e
    exact e
  -- the padding is undone by the partial traces over the two legs
  have hgram := padConc_gram (shoreKindCharts M) sort [true]
  have hψbal := lift_psi_balance Y.Λ [true]
  have htrM : ptrL ((Pm ⊗ₖ (1 : Matrix Gm Gm ℂ)) * balanceWith sort rM lU) = legSize M • 1 :=
    ptrL_balance sort _ _ (isLeftActionOf_adjLeft (sort := sort)) _ hM
  have htrH : ptrR (ψᴴ * ψ) = legSize M • 1 := by
    rw [hψdef, Y.Λ.ψ_source]; exact ptrR_balance sort _ _ Y.Λ.bim.isRightActionOf _ hH
  have hPc : ∀ η, Pm * rM η = rM η * Pm := fun η => adjLeft_adjRight_comm _ sort _ pc η
  have hRfix : balanceWith sort rM Y.Λ.bim.l * R = R := by
    have hRR : Rᴴ * R = balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q [true]) (shoreFamily M) sort) :=
      (Y.isPass [true]).1
    have k := fixed_of_partialIsometry R (by
      rw [hRR]; exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort)))
    rw [← (Y.isPass [true]).2.1]; exact k
  have hY₁l : ∀ η, Y₁ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gm Gm ℂ)) = (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y₁ := by
    intro η
    rw [hY₁, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hrdef, ← Y.Λ.bim.comm η pc,
      show (Y.Λ.bim.l η * Y.Λ.bim.r pc) ⊗ₖ Pm =
        (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Y.Λ.bim.r pc ⊗ₖ Pm) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, (Y.isPass [true]).2.2.1 η, Matrix.mul_assoc]
  have hY₁t : balanceWith sort rM Y.Λ.bim.l * Y₁ = Y₁ := by rw [hY₁, ← Matrix.mul_assoc, hRfix]
  have hY₂l : ∀ η, Y₂ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gm Gm ℂ)) = (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y₂ := by
    intro η
    have e1 : Y₂ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gm Gm ℂ)) = η g₀ • Y₂ := by
      rw [hY₂, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hlv, Matrix.smul_kronecker,
        Matrix.mul_smul]
    have e2 : (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y₂ = η g₀ • Y₂ := by
      calc (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y₂
          = ((lU η * Pm) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * φ * (vᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
            rw [hY₂, show (lU η * Pm) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
                (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
                  rw [← Matrix.mul_kronecker_mul (lU η) Pm (1 : Matrix Y.Λ.L Y.Λ.L ℂ) (1 : Matrix Y.Λ.L Y.Λ.L ℂ),
                    Matrix.one_mul],
              Matrix.mul_assoc (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)), hPφ,
              Matrix.mul_assoc]
        _ = η g₀ • Y₂ := by
            rw [hPη, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, hPφ]
    rw [e1, e2]
  have hY₂t : balanceWith sort rM Y.Λ.bim.l * Y₂ = Y₂ := by rw [hY₂, ← Matrix.mul_assoc, hφB]
  have k₁ := unpadGen_padGen sort Cc ψ φ Y₁ Pm rM lU rM Y.Λ.bim.l lH (isRightActionOf_adjRight _)
    (isLeftActionOf_adjLeft (sort := sort)) hPc hgram hψbal Y.Λ.φ_range hY₁l hY₁t _ _ htrM htrH
  have k₂ := unpadGen_padGen sort Cc ψ φ Y₂ Pm rM lU rM Y.Λ.bim.l lH (isRightActionOf_adjRight _)
    (isLeftActionOf_adjLeft (sort := sort)) hPc hgram hψbal Y.Λ.φ_range hY₂l hY₂t _ _ htrM htrH
  rw [← hpad, k₁] at k₂
  exact smul_right_injective _ (mul_ne_zero hm hm) k₂

end LegPass

end SymPlGH.Paper.Section15Steps
