module

public import SymPlGH.Paper.Section15StepsBundlesPairF2
public import SymPlGH.Paper.Section15StepsBundlesCrossCompress
public import SymPlGH.Paper.Section15StepsBundlesCrossUnits
public import SymPlGH.Paper.Section15StepsBundlesWireLemma
public import SymPlGH.Paper.Section15StepsBundlesLongerJoinRealisation

/-!
# Section 15.11, Lemma 15.57: the passage of one bundle through another, read through the realisation of the second

For two bundles `X̲`, `Z̲` let `ρ_Z` be the realisation of `Z̲` (`bundleReal`, into `𝒪 ⊗ T_Z`), `c` the passage of the
list wire `𝒪` through the string `T_Z` and `z = c ρ_Z : Z̲ → T_Z ⊗ 𝒪`. Let `τ_X : 𝒪 ⊗ X̲ → X̲ ⊗ 𝒪` be the passage of the
two coarse numbers through `X̲` (Lemma 15.56). Then the passage `R̲_{X,Z}` of the two bundles is read through `z` as the
passage `R̲_{X,T_Z}` of `X̲` through the string followed by the passage of the coarse numbers back through `X̲`:
`(z ⊗ 1) R̲_{X,Z} = (1 ⊗ τ_X^*)(R̲_{X,T_Z} ⊗ 1)(1 ⊗ z)` (proof of Lemma 15.57, from (15.liftcross) at `𝒪 ⊗ 𝒪'`).

* `bundleRealPass`, `bundleTauPair`, `bundleCompressH`: `z`, `τ_X` and `(1 ⊗ τ_X^*)(R̲_{X,T} ⊗ 1)`;
* `pointInsR_adj_mul_apply`, `sum_pointIns_kron_tauCol`, `sum_rcol_pass`: the algebra of the coarse coordinates;
* `secondReal_ones`: the realisation of the lift at the second numbers on the inserted units;
* `bundleCross_compress_tau`, `bundleCross_compress`: **the passage of one bundle through another, read through the
  realisation of the second**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coords

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {T X Z : Type} [Fintype T] [DecidableEq T] [Fintype X]
  [DecidableEq X] [Fintype Z] [DecidableEq Z]

theorem pointInsR_adj_mul_apply (z : Matrix (T × F.Tup σ) Z ℂ) (b : F.Tup σ) (t : T) (w : Z) :
    ((pointInsR (F := F) σ T b)ᴴ * z) t w = z (t, b) w := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t (fun t' _ ht => ?_) (by simp)]
  · rw [Finset.sum_eq_single b (fun o _ ho => by simp [pointInsR, ho]) (by simp)]
    simp [pointInsR]
  · exact Finset.sum_eq_zero fun o _ => by simp [pointInsR, ht]

/-- **The columns of `τ` at the coarse coordinates of `z`**:
`∑_b (e_b-component of z) ⊗ τ(e_b ⊗ ·) = (1 ⊗ τ)(z ⊗ 1)`. -/
theorem sum_pointIns_kron_tauCol (z : Matrix (T × F.Tup σ) Z ℂ) (τ : Matrix (X × F.Tup σ) (F.Tup σ × X) ℂ) :
    ∑ b, (((pointInsR (F := F) σ T b)ᴴ * z) ⊗ₖ tauCol σ τ b) =
      ((1 : Matrix T T ℂ) ⊗ₖ τ) * (z ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T (F.Tup σ) X).symm id := by
  ext ⟨t, ⟨w, o⟩⟩ ⟨zz, x⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, pointInsR_adj_mul_apply, tauCol, Matrix.of_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t (fun t' _ ht => ?_) (by simp)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single x (fun x' _ hx => ?_) (by simp)]
    · simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
    · simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hx]
  · refine Finset.sum_eq_zero fun p _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ht]

/-- **The right actions of the coarse points beside the string**:
`∑_b (1 ⊗ (x ↦ x ⊗ e_b)) R (1 ⊗ (e_b-component of z)) = (R ⊗ 1)(1 ⊗ z)`. -/
theorem sum_rcol_pass (Rb : Matrix (T × X) (X × T) ℂ) (z : Matrix (T × F.Tup σ) Z ℂ) :
    ∑ b, ((1 : Matrix T T ℂ) ⊗ₖ (Matrix.of fun (p : X × F.Tup σ) (x : X) => if p.1 = x ∧ p.2 = b then (1 : ℂ) else 0)) *
        Rb * ((1 : Matrix X X ℂ) ⊗ₖ ((pointInsR (F := F) σ T b)ᴴ * z)) =
      (Rb ⊗ₖ (1 : Matrix (F.Tup σ) (F.Tup σ) ℂ)).submatrix (Equiv.prodAssoc T X (F.Tup σ)).symm
        (Equiv.prodAssoc X T (F.Tup σ)).symm * ((1 : Matrix X X ℂ) ⊗ₖ z) := by
  ext ⟨t, ⟨w, o⟩⟩ ⟨x, zz⟩
  have hterm : ∀ b, (((1 : Matrix T T ℂ) ⊗ₖ (Matrix.of fun (p : X × F.Tup σ) (x : X) =>
      if p.1 = x ∧ p.2 = b then (1 : ℂ) else 0)) * Rb * ((1 : Matrix X X ℂ) ⊗ₖ ((pointInsR (F := F) σ T b)ᴴ * z)))
      (t, (w, o)) (x, zz) = if o = b then ∑ t', Rb (t, w) (x, t') * z (t', b) zz else 0 := by
    intro b
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t (fun t'' _ ht => Finset.sum_eq_zero fun w' _ => by
      simp [Matrix.kroneckerMap_apply, Ne.symm ht]) (by simp)]
    rw [Finset.sum_eq_single w (fun w' _ hw => by simp [Matrix.kroneckerMap_apply, Ne.symm hw]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, if_true, true_and, one_mul]
    by_cases hob : o = b
    · subst hob
      simp only [if_true]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x (fun x' _ hx => Finset.sum_eq_zero fun t' _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx]) (by simp)]
      simp [Matrix.kroneckerMap_apply, pointInsR_adj_mul_apply]
    · simp [hob]
  rw [Matrix.sum_apply]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun x' _ hx => Finset.sum_eq_zero fun p _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx]) (by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.sum_eq_single o (fun o' _ ho => by
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ho]) (by simp)]
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

end Coords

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
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **`z = c ρ_Z`**: the realisation of the bundle `Z̲` into `𝒪 ⊗ T_Z`, followed by the passage `c` of the list wire `𝒪`
through the string `T_Z`, into `T_Z ⊗ 𝒪`. -/
abbrev bundleRealPass :
    Matrix (strType q (realPow (wordLen B'.X.word)) × (shoreFamily M).Tup bundleSort) B'.L ℂ :=
  (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word))) bundleSort *
    bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii

/-- **`τ_X : 𝒪 ⊗ X̲ → X̲ ⊗ 𝒪`**, the passage of the two coarse numbers through the bundle (Lemma 15.56). -/
abbrev bundleTauPair : Matrix (B.L × (shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort × B.L) ℂ :=
  longTau M bundleSort bundleSort (longerPassN M xfer roots conj keep positive d bundleSort bundleSort hpc B.X) B.i

/-- **`H_X = (1 ⊗ τ_X^*)(R̲_{X,T} ⊗ 1) : X̲ ⊗ (T ⊗ 𝒪) → (T ⊗ 𝒪) ⊗ X̲`**: the bundle passes the string `T`, then the two
coarse numbers. -/
abbrev bundleCompressH (T : List Bool) :
    Matrix ((strType q T × (shoreFamily M).Tup bundleSort) × B.L) (B.L × (strType q T × (shoreFamily M).Tup bundleSort)) ℂ :=
  (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (bundleTauPair M xfer roots conj keep positive d B)ᴴ) *
    (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ
      (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)).submatrix
      (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup bundleSort)).symm
      (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup bundleSort)).symm).submatrix
    (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L) id

/-- **The realisation of the lift at the second numbers on the inserted units**: `ρ_{Z,2} (z ⊗ 𝟙) = β Γ^* (ρ_Z z ⊗ 𝟙)`,
`Γ` the passage of the further list through `T_Z` and `β` the block braid (Lemmas 15.46, 15.56). -/
theorem secondReal_ones :
    (show Matrix ((shoreFamily M).Tup bundleSort4 × strType q (realPow (wordLen B'.X.word)))
          (B'.L × (shoreFamily M).Tup bundleSort) ℂ from
      realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
        (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) B'.second) * pairOnesIns bundleSort B'.L =
      renumW (pairBraid M) (strType q (realPow (wordLen B'.X.word))) *
        (longOut (shoreFamily M) bundleSort bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word))))ᴴ *
        pairOnesIns bundleSort ((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen B'.X.word))) *
        bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii := by
  have hren := Corner.realOf_renumber M xfer roots conj keep positive d
    (blockBraid_listIso (shoreFamily M) bundleSort bundleSort)
    (blockBraid_listPassNatural (shoreFamily M) bundleSort bundleSort) (pairPlace₁ M hpc) (pairPlace₂ M hpc)
    (bundleBraid_realisable M xfer conj keep) (bundleBraid_adjoint_realisable M xfer conj keep)
    (pairLonger M xfer roots conj keep positive d hpc B'.X) B'.first
  have hlong := realOf_longer M xfer roots conj keep positive d (n := 0) (Pt := 1) bundleSort bundleSort hpc B'.X B'.i
    B'.hi B'.hii
  have e : (show Matrix ((shoreFamily M).Tup bundleSort4 × strType q (realPow (wordLen B'.X.word)))
          (B'.L × (shoreFamily M).Tup bundleSort) ℂ from
      realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
        (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) B'.second) =
      renumW (pairBraid M) (strType q (realPow (wordLen B'.X.word))) *
        longerReal M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X B'.i B'.hi B'.hii :=
    hren.trans (congrArg (fun Zm : Matrix ((shoreFamily M).Tup bundleSort4 × strType q (realPow (wordLen B'.X.word)))
      (B'.L × (shoreFamily M).Tup bundleSort) ℂ => renumW (pairBraid M) (strType q (realPow (wordLen B'.X.word))) * Zm)
      hlong)
  rw [e, longerReal, Matrix.mul_assoc, Matrix.mul_assoc, kron_one_mul_pairOnesIns, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

/-- **The passage of one bundle through another, read through the realisation of the second**, `τ`-form:
`(1 ⊗ τ_X)(z ⊗ 1) R̲_{X,Z} = (R̲_{X,T_Z} ⊗ 1)(1 ⊗ z)`, `z = c ρ_Z`. -/
theorem bundleCross_compress_tau (lxfer : LocalToFine D period M.X hl hr) :
    ((1 : Matrix (strType q (realPow (wordLen B'.X.word))) (strType q (realPow (wordLen B'.X.word))) ℂ) ⊗ₖ
        bundleTauPair M xfer roots conj keep positive d B) *
      (bundleRealPass M xfer roots conj keep positive d B' ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc (strType q (realPow (wordLen B'.X.word))) ((shoreFamily M).Tup bundleSort) B.L).symm id *
      bundleCross M xfer roots conj keep positive d B B' =
    (bundlePassB M xfer roots conj keep positive d B (realPow (wordLen B'.X.word)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)).submatrix
        (Equiv.prodAssoc (strType q (realPow (wordLen B'.X.word))) B.L ((shoreFamily M).Tup bundleSort)).symm
        (Equiv.prodAssoc B.L (strType q (realPow (wordLen B'.X.word))) ((shoreFamily M).Tup bundleSort)).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundleRealPass M xfer roots conj keep positive d B') := by
  set T := realPow (wordLen B'.X.word) with hT
  have hM := shoreFamily_mixedLiteral (M := M)
  have hm : ∀ z x y : (shoreFamily M).Tup bundleSort, (shoreFamily M).frameMul bundleSort z (x, y) =
      if x = z ∧ y = z then 1 else 0 := fun z x y => frameMul_bundleSort hM z x y
  obtain ⟨hrt, hlt, -, -⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.hk
    B.i B.hi B.hii
  have hρ := Corner.pair_placeRealisation M xfer roots conj keep positive d (pairPlace₂ M hpc) B'.second
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive (pairPlace₁ M hpc) B.first
  obtain ⟨-, -, -, hc⟩ := liftCross_laws B.first B'.second hL4 _ _ _ hρ
  have hyps := bundleCrossL_hyps M xfer roots conj keep positive d B B' lxfer
  have hJ' := hyps.2.2
  unfold pairIsoSwapL at hJ'
  rw [bundlePairIso_swap_eq_balance (B := B) (B' := B')] at hJ'
  have hBh : (balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T))
      B.first.Λ.bim.l)ᴴ = balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4
        ((shoreKindCharts M).strCarrier T)) B.first.Λ.bim.l := by
    rw [← (B.first.isPass T).2.1, conjTranspose_mul, conjTranspose_conjTranspose]
  have hkey := bundleFirst_key_of (B := B) T (bundleFirst_pass_free M xfer roots conj keep positive d B T)
  have hw := secondReal_ones M xfer roots conj keep positive d B'
  rw [tail_free_decomposition bundleSort hm, Matrix.sum_mul] at hw
  simp only [Matrix.mul_assoc] at hw
  have S := cross_compress_free bundleSort4 ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.isRightActionOf
    B.first.Λ.bim.isLeftActionOf B.first.Λ.bim.comm B'.second.Λ.bim.isRightActionOf B'.second.Λ.bim.isLeftActionOf
    (B.first.R T) (B.first.isPass T).1 (B.first.isPass T).2.2.2.1 hBh (pairOnesIns bundleSort B.L)
    (bundlePass B.base T) hkey _ (fun η => (hρ.2.2.1 η).1) (fun η => (hρ.2.2.1 η).2) _ hc
    (pairOnesIns bundleSort B'.L) hJ' (fun b => tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1))
    (fun b => (pointInsR (F := shoreFamily M) bundleSort (strType q T) b)ᴴ * bundleRealPass M xfer roots conj keep
      positive d B') (hw.trans (by simp only [Matrix.mul_assoc]; rfl))
  rw [← bundlePairIso_swap_eq_balance (B := B) (B' := B'), ← bundlePairIso_eq_balance (B := B) (B' := B')] at S
  have hl1 : ∀ b, B.first.Λ.bim.l (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) *
      (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L) =
      tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) b := fun b => by
    rw [hlt]; exact passLeftAct_pairOnesIns bundleSort _ b
  have hr1 : ∀ b, B.first.Λ.bim.r (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) *
      (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L) =
      Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = b then (1 : ℂ) else 0 :=
    fun b => by rw [hrt]; exact listRight_pairOnesIns bundleSort b
  simp only [hl1, hr1] at S
  rw [← Matrix.sum_mul] at S
  rw [← sum_pointIns_kron_tauCol (F := shoreFamily M) bundleSort, ← sum_rcol_pass (F := shoreFamily M) bundleSort]
  exact S

/-- **Lemma 15.57, the passage of one bundle through another, read through the realisation of the second**: for
`z = c ρ_Z`, `(z ⊗ 1) R̲_{X,Z} = H_X (1 ⊗ z)`, `H_X = (1 ⊗ τ_X^*)(R̲_{X,T_Z} ⊗ 1)`. -/
theorem bundleCross_compress (lxfer : LocalToFine D period M.X hl hr) :
    (bundleRealPass M xfer roots conj keep positive d B' ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        bundleCross M xfer roots conj keep positive d B B' =
      bundleCompressH M xfer roots conj keep positive d B (realPow (wordLen B'.X.word)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundleRealPass M xfer roots conj keep positive d B') := by
  set T := realPow (wordLen B'.X.word) with hT
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X B.hk B.i B.hi B.hii
  have h := bundleCross_compress_tau M xfer roots conj keep positive d B B' lxfer
  have h2 := congrArg (fun Zm => ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
    (bundleTauPair M xfer roots conj keep positive d B)ᴴ) * Zm) h
  simp only at h2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hτ.2, one_kronecker_one,
    Matrix.one_mul] at h2
  have hrow : ∀ {I I' J K : Type} [Fintype J] (f : I' → I) (A : Matrix I J ℂ) (Bm : Matrix J K ℂ),
      A.submatrix f id * Bm = (A * Bm).submatrix f id := by
    intro I I' J K _ f A Bm
    ext i k
    simp [Matrix.mul_apply]
  have hz : (bundleRealPass M xfer roots conj keep positive d B' ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      ((bundleRealPass M xfer roots conj keep positive d B' ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L).symm id).submatrix
        (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L) id := by
    ext i j
    simp
  rw [hz, hrow, h2, bundleCompressH, hrow]
  simp only [Matrix.mul_assoc]
  rfl

end SymPlGH.Paper.Section15Steps
