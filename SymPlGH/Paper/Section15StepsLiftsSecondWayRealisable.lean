module

public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15StepsLiftsSecondWay

/-!
# Section 15.11, Lemmas 15.47 and 15.48 ((10c), (10d)): realisability at lists of both kinds

* `liftCross_realisable_kinds`: Lemma 15.47, `c_{X,Y}` read through the two realisations is realisable, at lists of
  both kinds (so at a place).
* `padConc_realisable`: the concatenation `M ⊗ (𝒩 ⊗ T) ⊗ H → T⁺` of the padding.
* `zRange_realisable`: the range `Q_Z = ν⁻¹ ρ⁺ (l(p_c) ⊗ 1 ⊗ r(p_c)) ρ⁺*` of the second way is realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open WordChart
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr}
  {Mt Ut Lt Lt' Ht Xo Tp : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Lt'] [DecidableEq Lt'] [Fintype Ht] [DecidableEq Ht]
  [Fintype Xo] [DecidableEq Xo] [Fintype Tp] [DecidableEq Tp]
  {Mc : WordChart R Mt} {Uc : WordChart R Ut} {Lc : WordChart R Lt} {Hc : WordChart R Ht} {Xc : WordChart R Xo}
  {Tc : WordChart R Tp}

/-- **`1 ⊗ 1 ⊗ ψ` is realisable** when `ψ` is. -/
theorem padA2_realisable (hM : Mc.Realisable Mc 1) (hU : Uc.Realisable Uc 1) (hH : Hc.Realisable Hc 1)
    (hX : Xc.Realisable Xc 1) {ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ}
    (hψ : (Lc.tensor Hc).Realisable (Hc.tensor Xc) ψ) :
    (Mc.tensor (Uc.tensor (Lc.tensor Hc))).Realisable (((Mc.tensor Uc).tensor Hc).tensor Xc)
      (padA2 (Mt := Mt) (Ut := Ut) ψ) := by
  have s1 := hM.tensor (hU.tensor hψ)
  have s2 := Realisable.assocL hM hU (hH.tensor_one hX)
  have s3 := Realisable.assocL (hM.tensor_one hU) hH hX
  refine ((s1.comp s2).comp s3).of_eq ?_
  rw [coordRelabel_mul_coordRelabel_assoc, coordRelabel_mul]
  rfl

/-- **`1 ⊗ Y ⊗ 1` is realisable** when `Y` is. -/
theorem padA3_realisable (hM : Mc.Realisable Mc 1) (hU : Uc.Realisable Uc 1) (hL : Lc.Realisable Lc 1)
    (hH : Hc.Realisable Hc 1) {Y : Matrix (Ut × Lt) (Lt × Ut) ℂ}
    (hY : (Lc.tensor Uc).Realisable (Uc.tensor Lc) Y) :
    (((Mc.tensor Lc).tensor Uc).tensor Hc).Realisable (Mc.tensor (Uc.tensor (Lc.tensor Hc)))
      (padA3 (Mt := Mt) (Ht := Ht) Y) := by
  have s1 := (Realisable.assocR hM hL hU).tensor hH
  have s2 := (hM.tensor hY).tensor hH
  have s3 := Realisable.assocR hM (hU.tensor_one hL) hH
  have s4 := hM.tensor (Realisable.assocR hU hL hH)
  refine (((s1.comp s2).comp s3).comp s4).of_eq ?_
  ext ⟨m, u, l, h⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_apply, Equiv.refl_symm, Equiv.trans_apply, Prod.map,
    Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  try (split_ifs <;> simp_all)

/-- **`φ ⊗ 1 ⊗ 1` is realisable** when `φ` is. -/
theorem padA4_realisable (hM : Mc.Realisable Mc 1) (hU : Uc.Realisable Uc 1) (hH : Hc.Realisable Hc 1)
    (hX : Xc.Realisable Xc 1) {φ : Matrix (Mt × Lt) (Xo × Mt) ℂ}
    (hφ : (Xc.tensor Mc).Realisable (Mc.tensor Lc) φ) :
    (Xc.tensor ((Mc.tensor Uc).tensor Hc)).Realisable (((Mc.tensor Lc).tensor Uc).tensor Hc)
      (padA4 (Ut := Ut) (Ht := Ht) φ) := by
  have s1 := Realisable.assocL hX (hM.tensor_one hU) hH
  have s2 := (Realisable.assocL hX hM hU).tensor hH
  have s3 := (hφ.tensor hU).tensor hH
  refine ((s1.comp s2).comp s3).of_eq ?_
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨m', u'⟩, h'⟩
  simp only [padA4, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_apply, Equiv.refl_symm, Equiv.trans_apply, Prod.map,
    Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  try (split_ifs <;> simp_all)

/-- **The padding `(C ⊗ 1)(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)` is realisable** when its pieces are. -/
theorem padGen_realisable (hM : Mc.Realisable Mc 1) (hU : Uc.Realisable Uc 1) (hL : Lc.Realisable Lc 1)
    (hH : Hc.Realisable Hc 1) (hX : Xc.Realisable Xc 1) {C : Matrix Tp ((Mt × Ut) × Ht) ℂ}
    (hC : ((Mc.tensor Uc).tensor Hc).Realisable Tc C) {ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ}
    (hψ : (Lc.tensor Hc).Realisable (Hc.tensor Xc) ψ) {φ : Matrix (Mt × Lt) (Xo × Mt) ℂ}
    (hφ : (Xc.tensor Mc).Realisable (Mc.tensor Lc) φ) {Y : Matrix (Ut × Lt) (Lt × Ut) ℂ}
    (hY : (Lc.tensor Uc).Realisable (Uc.tensor Lc) Y) :
    (Xc.tensor ((Mc.tensor Uc).tensor Hc)).Realisable (Tc.tensor Xc) (padGen C ψ φ Y) := by
  have s4 := padA4_realisable hM hU hH hX hφ
  have s3 := padA3_realisable hM hU hL hH hY
  have s2 := padA2_realisable hM hU hH hX hψ
  have s1 := hC.tensor hX
  exact (((s4.comp s3).comp s2).comp s1).of_eq (by simp only [padGen, Matrix.mul_assoc])

/-- **Maps of the lifted wire pass to the padding**: the padding of `Y` with `ψ (B ⊗ 1)` and `(1 ⊗ A) φ` is the padding
of `(1 ⊗ B) Y (A ⊗ 1)` with `ψ` and `φ`. -/
theorem padGen_lift_conj (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt' × Ht) ℂ)
    (φ : Matrix (Mt × Lt') (Xo × Mt) ℂ) (A : Matrix Lt Lt' ℂ) (B : Matrix Lt' Lt ℂ)
    (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padGen C (ψ * (B ⊗ₖ (1 : Matrix Ht Ht ℂ))) (((1 : Matrix Mt Mt ℂ) ⊗ₖ A) * φ) Y =
      padGen C ψ φ (((1 : Matrix Ut Ut ℂ) ⊗ₖ B) * Y * (A ⊗ₖ (1 : Matrix Ut Ut ℂ))) := by
  have e2 : padA2 (Mt := Mt) (Ut := Ut) (ψ * (B ⊗ₖ (1 : Matrix Ht Ht ℂ))) =
      padA2 (Mt := Mt) (Ut := Ut) ψ *
        ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix Ht Ht ℂ)))) := by
    unfold padA2
    rw [show (1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ (ψ * (B ⊗ₖ (1 : Matrix Ht Ht ℂ)))) =
        ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ)) *
          ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix Ht Ht ℂ)))) by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
  have e4 : padA4 (Ut := Ut) (Ht := Ht) (((1 : Matrix Mt Mt ℂ) ⊗ₖ A) * φ) =
      ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
        padA4 (Ut := Ut) (Ht := Ht) φ := by
    unfold padA4
    rw [show ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) * φ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ) =
        ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
          ((φ ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
  have e3 : ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix Ht Ht ℂ)))) *
        padA3 (Mt := Mt) (Ht := Ht) Y *
        ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) =
      padA3 (Mt := Mt) (Ht := Ht) (((1 : Matrix Ut Ut ℂ) ⊗ₖ B) * Y * (A ⊗ₖ (1 : Matrix Ut Ut ℂ))) := by
    ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
    simp only [padA3, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id,
      Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
      Finset.sum_mul]
    try (split_ifs <;> ring)
  unfold padGen
  rw [e2, e4, ← e3]
  simp only [Matrix.mul_assoc]

/-- The padding is linear in the passage. -/
theorem padGen_smul (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (t : ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padGen C ψ φ (t • Y) = t • padGen C ψ φ Y := by
  have h : padA3 (Mt := Mt) (Ht := Ht) (t • Y) = t • padA3 (Mt := Mt) (Ht := Ht) Y := by
    unfold padA3
    rw [Matrix.kronecker_smul, Matrix.smul_kronecker]
    rfl
  unfold padGen
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

/-- **A passage read through a relabelling of the passing wire.** -/
theorem relabel_passage {Tq Uq Vq Wq Sw Fw' : Type} [Fintype Tq] [DecidableEq Tq] [Fintype Uq] [Fintype Vq]
    [Fintype Wq] [DecidableEq Wq] [Fintype Sw] [DecidableEq Sw] [Fintype Fw'] [DecidableEq Fw']
    (e : Sw ≃ Fw') (A : Matrix Tq Uq ℂ) (Z : Matrix (Uq × Sw) (Sw × Vq) ℂ) (B : Matrix Vq Wq ℂ) :
    ((1 : Matrix Tq Tq ℂ) ⊗ₖ coordRelabel e.symm) *
        (((A ⊗ₖ (1 : Matrix Sw Sw ℂ)) * Z * ((1 : Matrix Sw Sw ℂ) ⊗ₖ B)) * (coordRelabel e ⊗ₖ (1 : Matrix Wq Wq ℂ))) =
      (A ⊗ₖ (1 : Matrix Fw' Fw' ℂ)) * Z.submatrix (fun p => (p.1, e.symm p.2)) (fun p => (e.symm p.1, p.2)) *
        ((1 : Matrix Fw' Fw' ℂ) ⊗ₖ B) := by
  ext ⟨t, f⟩ ⟨f', w⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, coordRelabel_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  rw [Fintype.sum_eq_single (e.symm f') (fun x hx => if_neg (fun h => hx (by rw [← h, Equiv.symm_apply_apply])))]
  simp

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M

include xfer roots conj keep in
/-- **Lemma 15.47, realisability, at lists of both kinds**: read through the realisations of the two lifts, the
passage of one lift of grade zero through another is realisable, when the passages of the first lift read through
its realisation are. -/
theorem liftCross_realisable_kinds (positive : 0 < q) {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
    [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ)
    (h₂ : IsRealisation Y₂ n ρ ν) (h₁ : IsRealisation Y₁ n₁ ρ₁ ν₁) (hp : PassagesRealised Y₁ n₁ ρ₁ ν₁) :
    (K).Realisable sort (realPow n₁ ++ realPow n) (realPow n ++ realPow n₁)
      (liftCrossRealised Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁) := by
  rw [liftCrossRealised_eq Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ h₂ h₁]
  have hX1 := kindList_concat_realisable_one M xfer roots conj keep sort positive (realPow n) (realPow n₁) _
    h₂.2.2.2
  have hX2 := hp (realPow n)
  have hX3 := kindList_concat_one_realisable M xfer roots conj keep sort positive (realPow n₁) (realPow n) _
    h₂.2.2.2
  exact ((hX3.comp hX2).comp hX1).of_eq (by simp only [Matrix.mul_assoc])

include xfer roots conj keep in
/-- **The concatenation `C : M ⊗ (𝒩 ⊗ T) ⊗ H → T⁺` of the padding is realisable.** -/
theorem padConc_realisable (positive : 0 < q) (T : List Bool) :
    ((((K).listChart sort).tensor ((K).legString [true])).tensor
        (((K).listChart sort).tensor ((K).legString T))).tensor
        (((K).listChart sort).tensor ((K).legString [false])) |>.Realisable
      (((K).listChart sort).tensor ((K).legString (padded T))) (padConc (K) sort T) := by
  have h1 := kindList_strConcat_realisable M xfer roots conj keep sort positive [true] T
  have h2 := kindList_strConcat_realisable M xfer roots conj keep sort positive (true :: T) [false]
  have w := Realisable.tensor_one (kindList_one_realisable M xfer sort) (legString_wire (M := M) C positive [false])
  exact (h1.tensor w).comp h2

include xfer roots conj keep in
/-- **Lemma 15.48 ((10d)), the range of the second way is realisable**: at a place `p_c`, for a map `ρ` into
`𝒩 ⊗ T` whose range projection `ν⁻¹ ρ ρ^*` is realisable, `Q_Z = ν⁻¹ ρ⁺ (l(p_c) ⊗ 1 ⊗ r(p_c)) ρ⁺*` is realisable on
the padded string `T⁺`. -/
theorem zRange_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) {L : Type} [Fintype L]
    [DecidableEq L] (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L)
    (T : List Bool) (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ)
    (hE : (K).Realisable sort T T (((ν : ℂ)⁻¹) • (ρ * ρᴴ))) :
    (K).Realisable sort (padded T) (padded T) (zRange M sort pc B T ρ ν) := by
  have pC := padConc_realisable M xfer roots conj keep sort positive T
  have hM := (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((K).strCarrier [true])
    ((K).legString [true]) (legString_wire (M := M) C positive [true])
    (fun s => strCarrier_pass_mem_side M xfer C positive s [true])).1
  have hH := (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((K).strCarrier [false])
    ((K).legString [false]) (legString_wire (M := M) C positive [false])
    (fun s => strCarrier_pass_mem_side M xfer C positive s [false])).2
  refine (((pC.adjoint C conj keep).comp ((hM.tensor hE).tensor hH)).comp pC).of_eq ?_
  simp only [zRange, realPad, zLegs, legMs, legHs, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_assoc, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 2
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]


/-- **The passage `u_{Y,P}^*` read through the two realisations** is `c_{Y,P}` read through them, adjoint, between
the concatenations: `(ρ_Y ⊗ ρ_P) u^* (ρ_P ⊗ ρ_Y)^* = ν_P ν_Y ε^* c^ρ_{Y,P}{}^* ε`, the product over `𝒩` being kept by
the realisations. -/
theorem liftCross_adjoint_realised {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
    [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (ρP : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hY : IsRealisation Y n ρ ν) (hP : IsRealisation Pw 1 ρP νP) :
    (ρ ⊗ₖ ρP) * (liftCross Y Pw 1 ρP νP)ᴴ * (ρPᴴ ⊗ₖ ρᴴ) =
      (((νP * ν : ℝ) : ℂ)) • ((strConcat (K) sort (realPow n) (realPow 1))ᴴ *
        (liftCrossRealised Y Pw 1 ρP νP n ρ ν)ᴴ * strConcat (K) sort (realPow 1) (realPow n)) := by
  set R := Y.R (realPow 1) with hR
  set E : Matrix (G × strType q (realPow 1)) (G × strType q (realPow 1)) ℂ := ((νP : ℂ)⁻¹) • (ρP * ρPᴴ) with hE
  set ε₁ := strConcat (K) sort (realPow 1) (realPow n) with hε₁
  set ε₂ := strConcat (K) sort (realPow n) (realPow 1) with hε₂
  have hνP : (νP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hP.1)
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hY.1)
  obtain ⟨hRR, hRR', -, -, -⟩ := Y.isPass (realPow 1)
  -- the two products over `𝒩`
  have hB1 := balanceWith_idem (sort := sort) Y.Λ.bim.isRightActionOf
    (isLeftActionOf_adjLeft (Y := strType q (realPow 1)) (F := shoreFamily M) (sort := sort))
  have hB2 := balanceWith_idem (sort := sort)
    (isRightActionOf_adjRight (F := shoreFamily M) (sort := sort) ((K).strCarrier (realPow 1))) Y.Λ.bim.isLeftActionOf
  have gR : R * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort) = R :=
    mul_balance_of_gram R _ hRR hB1
  have gR' : Rᴴ * balanceWith sort (adjRight (shoreFamily M) sort ((K).strCarrier (realPow 1))) Y.Λ.bim.l = Rᴴ :=
    mul_balance_of_gram Rᴴ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact hRR') hB2
  have gRl : balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort) * Rᴴ = Rᴴ := by
    have h := congrArg Matrix.conjTranspose gR
    rwa [Matrix.conjTranspose_mul, ← hRR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hRR] at h
  -- the output is in the product over `𝒩`
  have hout : ε₂ᴴ * ε₂ * (ρ ⊗ₖ E) * Rᴴ = (ρ ⊗ₖ E) * Rᴴ := by
    rw [hε₂, strConcat_adjoint_mul_succ]
    have i1 := balanceWith_intertwine_left (sort := sort) Y.Λ.bim.r
      (adjRight (shoreFamily M) sort ((K).strCarrier (realPow n)))
      (adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort) ρ (fun g => (hY.2.2.1 _).2)
    have c1 := balanceWith_commute_right (sort := sort) (rX := Y.Λ.bim.r)
      (lX' := adjLeft (Y := strType q (realPow 1)) (shoreFamily M) sort) (A := E)
      (fun η => (realisation_comm hP η).1)
    have split : ρ ⊗ₖ E = (ρ ⊗ₖ (1 : Matrix (G × strType q (realPow 1)) _ ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ E) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [split, ← Matrix.mul_assoc, ← i1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Rᴴ, ← c1,
      Matrix.mul_assoc, gRl, Matrix.mul_assoc]
  -- the input is in the product over `𝒩`
  have hin : Rᴴ * (E ⊗ₖ ρᴴ) * (ε₁ᴴ * ε₁) = Rᴴ * (E ⊗ₖ ρᴴ) := by
    rw [hε₁, strConcat_adjoint_mul_succ]
    have i2 := balanceWith_intertwine_right (sort := sort)
      (adjRight (shoreFamily M) sort ((K).strCarrier (realPow 1)))
      Y.Λ.bim.l (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort) ρᴴ (fun g => (realisation_comm hY _).2.1)
    have c2 := balanceWith_commute_left (sort := sort)
      (rX := adjRight (shoreFamily M) sort ((K).strCarrier (realPow 1))) (lX' := Y.Λ.bim.l) (A := E)
      (fun η => (realisation_comm hP η).2.2.1)
    have split : E ⊗ₖ ρᴴ = (E ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix (G × strType q (realPow 1)) _ ℂ) ⊗ₖ ρᴴ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [split, Matrix.mul_assoc, Matrix.mul_assoc, i2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc Rᴴ, c2, ← Matrix.mul_assoc Rᴴ, gR']
  -- the left side
  have hX : (ρ ⊗ₖ ρP) * (liftCross Y Pw 1 ρP νP)ᴴ * (ρPᴴ ⊗ₖ ρᴴ) = (νP : ℂ) • ((ρ ⊗ₖ E) * Rᴴ * (E ⊗ₖ ρᴴ)) := by
    have k1 : (ρ ⊗ₖ ρP) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρPᴴ) = (νP : ℂ) • (ρ ⊗ₖ E) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hE, Matrix.kronecker_smul, smul_smul, mul_inv_cancel₀ hνP,
        one_smul]
    have k2 : (ρP ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (ρPᴴ ⊗ₖ ρᴴ) = (νP : ℂ) • (E ⊗ₖ ρᴴ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hE, Matrix.smul_kronecker, smul_smul, mul_inv_cancel₀ hνP,
        one_smul]
    have hs : star ((νP : ℂ)⁻¹) = (νP : ℂ)⁻¹ := by simp [Complex.conj_ofReal]
    unfold liftCross
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hs]
    rw [k2, ← Matrix.mul_assoc (ρ ⊗ₖ ρP), k1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  -- the right side
  have hs : star ((((νP * ν : ℝ) : ℂ))⁻¹) = (((νP * ν : ℝ) : ℂ))⁻¹ := by simp [Complex.conj_ofReal]
  have hL : (liftCrossRealised Y Pw 1 ρP νP n ρ ν)ᴴ = (((νP * ν : ℝ) : ℂ))⁻¹ •
      (ε₂ * ((ρ ⊗ₖ ρP) * (liftCross Y Pw 1 ρP νP)ᴴ * (ρPᴴ ⊗ₖ ρᴴ)) * ε₁ᴴ) := by
    unfold liftCrossRealised
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hs, ← hε₁, ← hε₂]
  have hZ : ε₂ᴴ * (ε₂ * ((ρ ⊗ₖ E) * Rᴴ * (E ⊗ₖ ρᴴ)) * ε₁ᴴ) * ε₁ = (ρ ⊗ₖ E) * Rᴴ * (E ⊗ₖ ρᴴ) := by
    calc ε₂ᴴ * (ε₂ * ((ρ ⊗ₖ E) * Rᴴ * (E ⊗ₖ ρᴴ)) * ε₁ᴴ) * ε₁
        = (ε₂ᴴ * ε₂ * (ρ ⊗ₖ E) * Rᴴ) * (E ⊗ₖ ρᴴ) * (ε₁ᴴ * ε₁) := by simp only [Matrix.mul_assoc]
      _ = (ρ ⊗ₖ E) * (Rᴴ * (E ⊗ₖ ρᴴ) * (ε₁ᴴ * ε₁)) := by rw [hout]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hin, Matrix.mul_assoc]
  rw [hL, hX]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [hZ]
  congr 1
  have hνν : (((νP * ν : ℝ) : ℂ)) ≠ 0 := by push_cast; exact mul_ne_zero hνP hν
  rw [← mul_assoc, mul_inv_cancel₀ hνν, one_mul]

/-! ### One fine letter as a wire -/

section Letter

variable {d : FineCodeData M.X S.charts.right S.charts.left}

/-- **The fine wire of the side `b`** on one terminal of its shore, at its chart. -/
def fineWordAt (d : FineCodeData M.X S.charts.right S.charts.left) (b : Bool) :
    WordChart (FramedCyclicPresentation.localPalette D period) (fineWire d b) :=
  ⟨1, fun _ => d.F.shore b, 0, d.F.chart b, d.F.isometry b⟩

include xfer in
/-- The identity of a fine wire is realisable. -/
theorem fineWordAt_wire (b : Bool) : (fineWordAt M d b).Realisable (fineWordAt M d b) 1 :=
  fineToLocal_zero xfer (d.F.wire b)

include xfer in
/-- **The string of one fine letter is the fine wire of its side.** -/
theorem letter_split_realisable (b : Bool) :
    (stringWC M (d := d) [(b, false)]).Realisable (fineWordAt M d b) (coordRelabel (letterEquiv (d := d) b).symm) := by
  have h := fineWordAt_wire M xfer (d := d) b
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
    (u' := (stringWC M (d := d) [(b, false)]).side) (v' := (fineWordAt M d b).side)
    (p' := (stringWC M (d := d) [(b, false)]).current) (q' := (fineWordAt M d b).current)
    (by funext i; fin_cases i; rfl) rfl (by funext i; fin_cases i; rfl) rfl
    (letterEquiv (d := d) b) (Equiv.refl _) (A' := (stringWC M (d := d) [(b, false)]).chart)
    (B' := (fineWordAt M d b).chart)
    (by
      ext w ⟨x, u⟩
      change d.F.chart b (w ∘ Fin.cast _) x = d.F.chart b (fun i => w (Fin.castAdd 0 i)) x * 1
      rw [mul_one]; rfl)
    (by ext; rfl)
  refine Realisable.of_eq h2 ?_
  ext y s
  simp only [Matrix.submatrix_apply, coordRelabel, Matrix.one_apply, Equiv.refl_apply, id, Equiv.symm_apply_eq]
  by_cases h : y = letterEquiv (d := d) b s <;> by_cases h' : letterEquiv (d := d) b s = y <;> simp_all

include xfer in
/-- **The fine wire of a side is the string of that one letter.** -/
theorem letter_join_realisable (b : Bool) :
    (fineWordAt M d b).Realisable (stringWC M (d := d) [(b, false)]) (coordRelabel (letterEquiv (d := d) b)) := by
  have h := fineWordAt_wire M xfer (d := d) b
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
    (u' := (fineWordAt M d b).side) (v' := (stringWC M (d := d) [(b, false)]).side)
    (p' := (fineWordAt M d b).current) (q' := (stringWC M (d := d) [(b, false)]).current)
    rfl (by funext i; fin_cases i; rfl) rfl (by funext i; fin_cases i; rfl)
    (Equiv.refl _) (letterEquiv (d := d) b) (A' := (fineWordAt M d b).chart)
    (B' := (stringWC M (d := d) [(b, false)]).chart) (by ext; rfl)
    (by
      ext w ⟨x, u⟩
      change d.F.chart b (w ∘ Fin.cast _) x = d.F.chart b (fun i => w (Fin.castAdd 0 i)) x * 1
      rw [mul_one]; rfl)
  refine Realisable.of_eq h2 ?_
  ext s y
  simp only [Matrix.submatrix_apply, coordRelabel, Matrix.one_apply, Equiv.refl_apply, id]
  by_cases h : y = letterEquiv (d := d) b s <;> by_cases h' : letterEquiv (d := d) b s = y <;> simp_all

include xfer in
/-- The identity of the string of one fine letter is realisable. -/
theorem letter_wire (b : Bool) : (stringWC M (d := d) [(b, false)]).Realisable (stringWC M (d := d) [(b, false)]) 1 :=
  ((letter_split_realisable M xfer b).comp (letter_join_realisable M xfer b)).of_eq (by
    rw [coordRelabel_mul_coordRelabel]
    ext x y
    rw [coordRelabel_apply, Matrix.one_apply]
    by_cases h : x = y <;> simp [h])

end Letter

/-! ### The second way is realisable -/

section Second

variable {d : FineCodeData M.X S.charts.right S.charts.left} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The paddings of the lift of a string are realisable when read through its realisation** (Lemma 15.46, for the
paddings): `ψ (ρ^* ⊗ 1) : (𝒩 ⊗ T_L) ⊗ H → H ⊗ L` and `ν⁻¹ (1 ⊗ ρ) φ : L ⊗ M → M ⊗ (𝒩 ⊗ T_L)` are realisable. -/
def PaddingsRealised {L : List FineLetter} (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) L) (n : ℕ)
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Pw.Λ.L ℂ) (νP : ℝ) : Prop :=
  ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow n))).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [false]))).Realisable ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [false])).tensor (stringWC M (d := d) L))
      (Pw.Λ.ψ * (ρPᴴ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ))) ∧
    ((stringWC M (d := d) L).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true]))).Realisable ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true])).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow n))))
      (((νP : ℂ)⁻¹) • (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρP) * Pw.Λ.φ))

include xfer roots conj keep in
/-- **Lemma 15.48 ((10d)), the second way is realisable**: realised in the padded string `T_Y⁺`, the passage
`ν_Y⁻¹ (ρ_Y⁺ ⊗ 1) c^Z_D (1 ⊗ ρ_Y⁺*)` of a fine letter `D` is realisable, when the realisation `ρ_Y` of `Y`
carries realisable passages and the paddings of the lift `P` of `D` are realisable read through `ρ_P`. -/
theorem secondPass_realisable (positive : 0 < q) (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (b : Bool)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hY : IsRealisation Y n ρ ν) (hYp : PassagesRealised Y n ρ ν) (hP : IsRealisation Pw 1 ρP νP)
    (hpad : PaddingsRealised M sort (d := d) Pw 1 ρP νP) :
    ((fineWordAt M d b).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n))))).Realisable ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))).tensor (fineWordAt M d b)) (secondPass Y n ρ ν b Pw ρP νP) := by
  set Cc := padConc (shoreKindCharts M) sort (realPow n) with hCc
  set ψh := Pw.Λ.ψ * (ρPᴴ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
    (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) with hψh
  set φh := ((νP : ℂ)⁻¹) • (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
    (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρP) * Pw.Λ.φ) with hφh
  set W := (strConcat (shoreKindCharts M) sort (realPow n) (realPow 1))ᴴ *
    (liftCrossRealised Y Pw 1 ρP νP n ρ ν)ᴴ * strConcat (shoreKindCharts M) sort (realPow 1) (realPow n) with hW
  have hνP : (νP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hP.1)
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hY.1)
  -- the pieces are realisable
  have wl := kindList_one_realisable M xfer sort
  have wM := Realisable.tensor_one wl (legString_wire (M := M) C positive [true])
  have wH := Realisable.tensor_one wl (legString_wire (M := M) C positive [false])
  have wU := Realisable.tensor_one wl (legString_wire (M := M) C positive (realPow n))
  have wL := Realisable.tensor_one wl (legString_wire (M := M) C positive (realPow 1))
  have wT := Realisable.tensor_one wl (legString_wire (M := M) C positive (padded (realPow n)))
  have wX := letter_wire M xfer (d := d) b
  have hCr := padConc_realisable M xfer roots conj keep sort positive (realPow n)
  have hWr : ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow 1))).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow n)))).Realisable ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow n))).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow 1)))) W :=
    ((kindList_strConcat_realisable M xfer roots conj keep sort positive (realPow 1) (realPow n)).comp
      ((liftCross_realisable_kinds M xfer roots conj keep sort positive Y Pw 1 ρP νP n ρ ν hP hY hYp).adjoint
        C conj keep)).comp
      ((kindList_strConcat_realisable M xfer roots conj keep sort positive (realPow n) (realPow 1)).adjoint C conj keep)
      |>.of_eq (by rw [hW, Matrix.mul_assoc])
  have hcore := padGen_realisable wM wU wL wH wX hCr hpad.1 hpad.2 hWr
  have h1 := (letter_join_realisable M xfer (d := d) b).tensor wT
  have h2 := wX.tensor (hCr.adjoint C conj keep)
  have h4 := wT.tensor (letter_split_realisable M xfer (d := d) b)
  have h23 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert ((stringWC M (d := d) [(b, false)]).tensor (((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true])).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow n)))).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [false])))).iso) h2 hcore
  have h123 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert ((stringWC M (d := d) [(b, false)]).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n))))).iso) h1 h23
  have h1234 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))).tensor (stringWC M (d := d) [(b, false)])).iso) h123 h4
  refine Realisable.of_eq h1234 ?_
  -- the identity
  have eψ : Pw.Λ.ψ = ψh * ((((νP : ℂ)⁻¹) • ρP) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) := by
    rw [hψh, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_smul, hP.2.1, smul_smul,
      inv_mul_cancel₀ hνP, one_smul, Matrix.one_kronecker_one, Matrix.mul_one]
  have eφ : Pw.Λ.φ = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρPᴴ) * φh := by
    rw [hφh, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP.2.1,
      Matrix.kronecker_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hνP, one_smul, Matrix.one_kronecker_one,
      Matrix.one_mul]
  have eY : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) ℂ) ⊗ₖ (((νP : ℂ)⁻¹) • ρP)) *
      ((ρ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * (liftCross Y Pw 1 ρP νP)ᴴ * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ρᴴ)) *
      (ρPᴴ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) ℂ)) = (ν : ℂ) • W := by
    have k := liftCross_adjoint_realised M sort Y Pw n ρ ν ρP νP hY hP
    have a1 : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))
        (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) ℂ) ⊗ₖ (((νP : ℂ)⁻¹) • ρP)) *
        (ρ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) = ((νP : ℂ)⁻¹) • (ρ ⊗ₖ ρP) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_smul]
    have a2 : ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ρᴴ) * (ρPᴴ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort ×
        strType q (realPow n)) (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) ℂ)) = ρPᴴ ⊗ₖ ρᴴ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    calc _ = ((νP : ℂ)⁻¹) • ((ρ ⊗ₖ ρP) * (liftCross Y Pw 1 ρP νP)ᴴ * (ρPᴴ ⊗ₖ ρᴴ)) := by
          rw [← a2, ← Matrix.smul_mul, ← Matrix.smul_mul, ← a1]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [k, smul_smul, hW]
          congr 1
          push_cast
          field_simp
  have key : padGen Cc ψh φh W * ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ Ccᴴ) =
      ((ν : ℂ)⁻¹) • ((realPad M sort (realPow n) ρ ⊗ₖ (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)) *
        (padA2 (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (Ut := Y.Λ.L) Pw.Λ.ψ *
          padA3 (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true])
            (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (liftCross Y Pw 1 ρP νP)ᴴ *
          padA4 (Ut := Y.Λ.L) (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) Pw.Λ.φ) *
        ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ (realPad M sort (realPow n) ρ)ᴴ)) := by
    rw [show W = ((ν : ℂ)⁻¹) • ((ν : ℂ) • W) by rw [smul_smul, inv_mul_cancel₀ hν, one_smul], padGen_smul,
      Matrix.smul_mul, ← eY, ← padGen_lift_conj, ← eψ, ← eφ, padGen_conj]
    congr 1
    unfold padGen realPad
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one]
    rw [show (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
        ((((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρᴴ) ⊗ₖ
          (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
            (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) * Ccᴴ) =
        ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
          (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
            (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρᴴ) ⊗ₖ
            (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
              (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ))) *
        ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ Ccᴴ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
    rw [← hCc]
    simp only [Matrix.mul_assoc]
  rw [← hCc, ← hψh, ← hφh, key, Matrix.smul_mul, Matrix.mul_smul]
  unfold secondPass secondPassZ
  congr 1
  rw [relabel_passage]

include xfer roots conj keep in
/-- **The field `realL` of the second way**: the adjoint of the passage of the fine classes of rows is realisable. -/
theorem secondPass_realL (positive : 0 < q) (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(false, false)])
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hY : IsRealisation Y n ρ ν) (hYp : PassagesRealised Y n ρ ν) (hP : IsRealisation Pw 1 ρP νP)
    (hpad : PaddingsRealised M sort (d := d) Pw 1 ρP νP) :
    ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))).tensor (shoreFineWires M d).wordL).Realisable ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))))
      (secondPass Y n ρ ν false Pw ρP νP)ᴴ :=
  (secondPass_realisable M xfer roots conj keep sort positive Y n ρ ν false Pw ρP νP hY hYp hP hpad).adjoint
    C conj keep

include xfer roots conj keep in
/-- **The field `realR` of the second way**: the adjoint of the passage of the fine classes of columns is
realisable. -/
theorem secondPass_realR (positive : 0 < q) (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(true, false)])
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hY : IsRealisation Y n ρ ν) (hYp : PassagesRealised Y n ρ ν) (hP : IsRealisation Pw 1 ρP νP)
    (hpad : PaddingsRealised M sort (d := d) Pw 1 ρP νP) :
    ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))).tensor (shoreFineWires M d).wordR).Realisable ((shoreFineWires M d).wordR.tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))))
      (secondPass Y n ρ ν true Pw ρP νP)ᴴ :=
  (secondPass_realisable M xfer roots conj keep sort positive Y n ρ ν true Pw ρP νP hY hYp hP hpad).adjoint
    C conj keep

end Second

end SymPlGH.Paper.Section15Steps
