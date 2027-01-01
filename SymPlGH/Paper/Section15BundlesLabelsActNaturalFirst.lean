module

public import SymPlGH.Paper.Section15BundlesLabelsActNaturalAlgebra
public import SymPlGH.Paper.Section15StepsBundlesCrossRealised
public import SymPlGH.Paper.Section15StepsStringsAppend
public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHat
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsBundlesPairEqualCross

/-!
# Lemma 15.68: a map of strings respected by the lift at the first numbers, read on the bundle

Lemma 15.68 ((5d), the anchor rule over the lists of the family), Lemmas 15.56, 15.57.

For a map `f : 𝒪 ⊗ T → 𝒪 ⊗ T'` read at the second numbers of `𝒪 ⊗ 𝒪'` (`secondNumbersMap`), if the lift `X^♮₁` of a
bundle at the first numbers respects the adjoint of that map, then the bundle passes the strings naturally for
`Φ = c f^* (𝟙 ⊗ ·) : T' → T ⊗ 𝒪`, the list `𝒪` passing the bundle by `τ_X`:
`(R̲_{X,T} ⊗ 1)(1 ⊗ Φ) = (1 ⊗ τ_X)(Φ ⊗ 1) R̲_{X,T'}` (`bundlePass_free_of_anchor`).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The vector map `Φ = c f^* (𝟙 ⊗ ·) : T' → T ⊗ 𝒪`** of a map of strings `f : 𝒪 ⊗ T → 𝒪 ⊗ T'`. -/
abbrev stringsFreeCol {T T' : List Bool}
    (f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ) :
    Matrix (strType q T × (shoreFamily M).Tup bundleSort) (strType q T') ℂ :=
  (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort * fᴴ *
    unitIns (F := shoreFamily M) bundleSort (strType q T')

/-- **A map of strings respected by the lift at the first numbers, read on the bundle** (Lemmas 15.56, 15.57, the
anchor rule over the longer lists): `(R̲_{X,T} ⊗ 1)(1 ⊗ Φ) = (1 ⊗ τ_X)(Φ ⊗ 1) R̲_{X,T'}`, `Φ = c f^* (𝟙 ⊗ ·)`. -/
theorem bundlePass_free_of_anchor (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ)
    (hanch : anchorRule B.first T' T
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)ᴴ)
    (hfr : ∀ η, (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T')
        f)ᴴ * adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T') η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T) η *
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)ᴴ) :
    (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)).submatrix
        (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup bundleSort)).symm
        (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup bundleSort)).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ stringsFreeCol M f) =
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleTauPair M xfer roots conj keep positive d B) *
      (stringsFreeCol M f ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L).symm id *
      bundlePassB M xfer roots conj keep positive d B T' := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hm : ∀ z x y : (shoreFamily M).Tup bundleSort, (shoreFamily M).frameMul bundleSort z (x, y) =
      if x = z ∧ y = z then 1 else 0 := fun z x y => frameMul_bundleSort hM z x y
  obtain ⟨hrt, hlt, -, -⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.hk
    B.i B.hi B.hii
  have hBh : (balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T))
      B.first.Λ.bim.l)ᴴ = balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4
        ((shoreKindCharts M).strCarrier T)) B.first.Λ.bim.l := by
    rw [← (B.first.isPass T).2.1, conjTranspose_mul, conjTranspose_conjTranspose]
  have hkey := bundleFirst_key_of (B := B) T (bundleFirst_pass_free M xfer roots conj keep positive d B T)
  have hkey' := bundleFirst_key_of (B := B) T' (bundleFirst_pass_free M xfer roots conj keep positive d B T')
  have hw := secondNumbersMap_adj_unitIns bundleSort hm (blockBraid_listIso (shoreFamily M) bundleSort bundleSort)
    ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f
  have A := anchor_free bundleSort4 ((shoreKindCharts M).strCarrier T') ((shoreKindCharts M).strCarrier T)
    B.first.Λ.bim.isLeftActionOf B.first.Λ.bim.comm (B.first.R T') (B.first.R T) (B.first.isPass T).2.2.2.1 hBh
    (pairOnesIns bundleSort B.L) (bundlePass B.base T') (bundlePass B.base T) hkey' hkey _ hanch hfr
    (fun b => tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1))
    (fun b => (pointInsR (F := shoreFamily M) bundleSort (strType q T) b)ᴴ * stringsFreeCol M f) hw
  have hl1 : ∀ b, B.first.Λ.bim.l (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) *
      (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L) =
      tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) b := fun b => by
    rw [hlt]; exact passLeftAct_pairOnesIns bundleSort _ b
  have hr1 : ∀ b, B.first.Λ.bim.r (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) *
      (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L) =
      Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = b then (1 : ℂ) else 0 :=
    fun b => by rw [hrt]; exact listRight_pairOnesIns bundleSort b
  simp only [hl1, hr1] at A
  rw [← sum_pointIns_kron_tauCol (F := shoreFamily M) bundleSort, ← sum_rcol_pass (F := shoreFamily M) bundleSort,
    Matrix.sum_mul]
  exact A

/-- **The anchored map read on the bundle, `τ` absorbed**: `H_{X,T} (1 ⊗ Φ) = (Φ ⊗ 1) R̲_{X,T'}`,
`H_{X,T} = (1 ⊗ τ_X^*)(R̲_{X,T} ⊗ 1)`. -/
theorem bundleCompressH_free_of_anchor (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ)
    (hanch : anchorRule B.first T' T
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)ᴴ)
    (hfr : ∀ η, (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T')
        f)ᴴ * adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T') η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T) η *
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)ᴴ) :
    bundleCompressH M xfer roots conj keep positive d B T * ((1 : Matrix B.L B.L ℂ) ⊗ₖ stringsFreeCol M f) =
      (stringsFreeCol M f ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundlePassB M xfer roots conj keep positive d B T' := by
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X B.hk B.i B.hi B.hii
  have h := bundlePass_free_of_anchor M xfer roots conj keep positive d B lxfer f hanch hfr
  have h2 := congrArg (fun Zm => ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
    (bundleTauPair M xfer roots conj keep positive d B)ᴴ) * Zm) h
  simp only [← Matrix.mul_assoc] at h2
  rw [← mul_kronecker_mul, Matrix.one_mul, hτ.2, one_kronecker_one, Matrix.one_mul] at h2
  have hrow : ∀ {I I' J K : Type} [Fintype J] (g : I' → I) (A : Matrix I J ℂ) (Bm : Matrix J K ℂ),
      A.submatrix g id * Bm = (A * Bm).submatrix g id := by
    intro I I' J K _ g A Bm
    ext i k
    simp [Matrix.mul_apply]
  have hz : (stringsFreeCol M f ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      ((stringsFreeCol M f ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L).symm id).submatrix
        (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L) id := by
    ext i j
    simp
  rw [bundleCompressH, hrow, h2, ← hrow, ← hz]

/-- **The adjoint of the anchored map is natural for the passages** (the action read on the bundle):
`R̲_{X,T'} (1 ⊗ Φ^*) = (Φ^* ⊗ 1) H_{X,T}`. -/
theorem bundlePass_adj_free_of_anchor (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ)
    (hanch : anchorRule B.first T' T
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)ᴴ)
    (hfr : ∀ η, (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T')
        f)ᴴ * adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T') η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T) η *
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)ᴴ) :
    bundlePassB M xfer roots conj keep positive d B T' * ((1 : Matrix B.L B.L ℂ) ⊗ₖ (stringsFreeCol M f)ᴴ) =
      ((stringsFreeCol M f)ᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundleCompressH M xfer roots conj keep positive d B T := by
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X B.hk B.i B.hi B.hii
  have hu := (bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).1.2.1
  have hτ' : (bundleTauPair M xfer roots conj keep positive d B)ᴴᴴ * (bundleTauPair M xfer roots conj keep positive d B)ᴴ
      = 1 := by rw [conjTranspose_conjTranspose]; exact hτ.1
  refine intertwine_adjoint _ _ _ (bundleCompressH_free_of_anchor M xfer roots conj keep positive d B lxfer f hanch hfr)
    (hu T').2 ?_
  rw [bundleCompressH_eq]
  exact throughTwo_adj_mul _ _ (hu T).1 hτ'

section Zeta

variable {M}

/-- The concatenation after the units of the second string: `ε (A ⊗ (𝟙 ⊗ ·))` is `A` beside the second string. -/
theorem strConcat_mul_kron_unitIns (T₁ T₂ : List Bool) {Z : Type} [Fintype Z]
    (A : Matrix ((shoreFamily M).Tup bundleSort × strType q T₁) Z ℂ) :
    strConcat (shoreKindCharts M) bundleSort T₁ T₂ * (A ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q T₂)) =
      Matrix.of fun (p : (shoreFamily M).Tup bundleSort × strType q (T₁ ++ T₂)) (r : Z × strType q T₂) =>
        if (strAppendEquiv T₁ T₂ p.2).2 = r.2 then A (p.1, (strAppendEquiv T₁ T₂ p.2).1) r.1 else 0 := by
  have hs := adjRight_sum_single_one (F := shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T₁)
  rw [strConcat_eq_submatrix]
  ext ⟨g, t⟩ ⟨z, y⟩
  have e : ∑ a, (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T₁) (Pi.single a 1) * A)
      (g, (strAppendEquiv T₁ T₂ t).1) z = A (g, (strAppendEquiv T₁ T₂ t).1) z := by
    rw [← Matrix.sum_apply, ← Matrix.sum_mul, hs, Matrix.one_mul]
  simp only [Matrix.mul_apply] at e
  simp only [concatSplit, strSplit, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, unitIns, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    Equiv.prodAssoc_symm_apply, id_eq, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hy
  · rw [← e]
    simp only [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  · rfl

/-- **The insertion of the lists back through the first string, concatenated with the second and passed through the
whole**, is the passage of the further list through the second string beside the first:
`c_{T₁ T₂} ε (c₁^* ⊗ (𝟙 ⊗ ·)) = 1 ⊗ c₂`. -/
theorem framePassage_concat_besideOf (T₁ T₂ : List Bool) :
    (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (T₁ ++ T₂)) bundleSort *
        strConcat (shoreKindCharts M) bundleSort T₁ T₂ *
        (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₁) bundleSort)ᴴ ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q T₂)) =
      (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₂) bundleSort)).submatrix
        (fun p => (strAppendEquiv T₁ T₂ p.1, p.2)) id := by
  set c₁ := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₁) bundleSort with hc₁
  set c₂ := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₂) bundleSort with hc₂
  have hu : c₁ * c₁ᴴ = 1 := framePassage_mul_adj _
  have hcyc : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℂ),
      ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
    intro A B C _ _ _ f
    calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  ext ⟨t, k⟩ ⟨⟨s, h⟩, y⟩
  rw [Matrix.mul_assoc, strConcat_mul_kron_unitIns]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, besideOf, Matrix.submatrix_apply, id]
  calc ∑ g, ∑ t', (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (T₁ ++ T₂)) bundleSort (t, k) (g, t') *
          (if (strAppendEquiv T₁ T₂ t').2 = y then c₁ᴴ (g, (strAppendEquiv T₁ T₂ t').1) (s, h) else 0)
      = ∑ g, ∑ t₁, (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (T₁ ++ T₂)) bundleSort (t, k)
          (g, (strAppendEquiv T₁ T₂).symm (t₁, y)) * c₁ᴴ (g, t₁) (s, h) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Equiv.sum_comp (strAppendEquiv T₁ T₂).symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [hy']) (by simp)]
        simp
    _ = ∑ g, ∑ t₁, ∑ H, c₁ ((strAppendEquiv T₁ T₂ t).1, H) (g, t₁) * c₂ ((strAppendEquiv T₁ T₂ t).2, k) (H, y) *
          c₁ᴴ (g, t₁) (s, h) := by
        simp only [framePassage_append, Equiv.apply_symm_apply, Finset.sum_mul, hc₁, hc₂]
    _ = ∑ H, c₂ ((strAppendEquiv T₁ T₂ t).2, k) (H, y) *
          ∑ g, ∑ t₁, c₁ ((strAppendEquiv T₁ T₂ t).1, H) (g, t₁) * c₁ᴴ (g, t₁) (s, h) := by
        rw [hcyc]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ H, c₂ ((strAppendEquiv T₁ T₂ t).2, k) (H, y) * (1 : Matrix _ _ ℂ) ((strAppendEquiv T₁ T₂ t).1, H) (s, h) := by
        rw [← hu]
        simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    _ = _ := by
        simp only [Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
        split_ifs with hs
        · simp
        · simp

end Zeta

end SymPlGH.Paper.Section15Steps
