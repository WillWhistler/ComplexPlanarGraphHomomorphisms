module

public import SymPlGH.Paper.Section15ZeroAlgSummandLift
public import SymPlGH.Paper.Section15BundlesJuxtWordMap
public import SymPlGH.Paper.Section15PiecesChartSingleMap
public import SymPlGH.Paper.Section15PiecesChartSingleProd
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# Lemma 15.72(ii): the projection onto the domain of the chart is a map of the calculus at the cut

The projection `chartDomainProj` onto the domain `𝖠` of the chart, on `𝒩 ⊗ 𝖠₀^♮`, is a map of the calculus of the
lifts at the cut `e` on the one-letter word of the bundle of `𝖠₀ = 𝔄 ⊗ 𝔄`: it is `(L_e ⊗ 1) g` for the map of the lifts
`g = (1 ⊗ U^*) (𝔭_i ⊗_𝒩 1) (1 ⊗_𝒩 𝔭_j) (1 ⊗ U)`, the numbered summands being maps of the lifts on `[𝔄̲]`
(`zeroAlgSummand_isLiftMap`), the product over `𝒩` of maps of the lifts being one, and the identification `U` of rule
(L2) and its adjoint being maps of the bundles of words beside the identity of `𝒩`.

* `passedBy_smul_word`, `isWordLiftMap_juxt`, `isWordLiftMap_juxtAdj`: `1 ⊗ U` and `1 ⊗ U^*`, up to nonzero factors, are maps
  of the lifts;
* `chartDomainLift`, `chartDomainLift_isWordLiftMap`: the map `g`, up to a nonzero factor, is a map of the lifts;
* `chartDomainProj_mem_cutLiftCalc`: **the projection onto the domain of the chart is a map of the calculus at `e`**.

Paper: Lemma 15.72 (ii), Step 8; Lemmas 15.71, 15.75; rule (L2).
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The cut by `L_e` passes the identification**: `(1 ⊗ U)^* (((L ⊗ 1) P ⊗ 1) Y) (1 ⊗ U) = (L ⊗ 1)(1 ⊗ U)^* ((P ⊗ 1) Y)
(1 ⊗ U)`, the middles read on `𝒩 ⊗ A ⊗ A`. -/
theorem cut_conj_juxt {K A J : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype J]
    [DecidableEq J] (L : Matrix K K ℂ) (P : Matrix (K × A) (K × A) ℂ) (Y : Matrix ((K × A) × A) ((K × A) × A) ℂ)
    (U : Matrix (A × A) J ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ U)ᴴ * ((((L ⊗ₖ (1 : Matrix A A ℂ)) * P) ⊗ₖ (1 : Matrix A A ℂ)) * Y).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * ((1 : Matrix K K ℂ) ⊗ₖ U) =
      (L ⊗ₖ (1 : Matrix J J ℂ)) * (((1 : Matrix K K ℂ) ⊗ₖ U)ᴴ *
        ((P ⊗ₖ (1 : Matrix A A ℂ)) * Y).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix K K ℂ) ⊗ₖ U)) := by
  have e1 : (((L ⊗ₖ (1 : Matrix A A ℂ)) * P) ⊗ₖ (1 : Matrix A A ℂ)) =
      ((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix A A ℂ)) * (P ⊗ₖ (1 : Matrix A A ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : ((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc K A A).symm
      (Equiv.prodAssoc K A A).symm = L ⊗ₖ (1 : Matrix (A × A) (A × A) ℂ) := by
    ext ⟨a, x, y⟩ ⟨a', x', y'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have e3 : ((1 : Matrix K K ℂ) ⊗ₖ U)ᴴ * (L ⊗ₖ (1 : Matrix (A × A) (A × A) ℂ)) =
      (L ⊗ₖ (1 : Matrix J J ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ U)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have e4 : (((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix A A ℂ)) * (P ⊗ₖ (1 : Matrix A A ℂ)) * Y).submatrix
      (Equiv.prodAssoc K A A).symm (Equiv.prodAssoc K A A).symm =
      ((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc K A A).symm
        (Equiv.prodAssoc K A A).symm *
      ((P ⊗ₖ (1 : Matrix A A ℂ)) * Y).submatrix (Equiv.prodAssoc K A A).symm (Equiv.prodAssoc K A A).symm := by
    rw [Matrix.mul_assoc, Matrix.submatrix_mul_equiv]
  rw [e1, e4, e2, ← Matrix.mul_assoc, e3]
  simp only [Matrix.mul_assoc]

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

/-! ### Maps of words scaled -/

section Scaled

variable {U U' : List LO}

/-- The passage of the bundles past a map of words survives a scalar. -/
theorem passedBy_smul_word {f : Matrix (WL U') (WL U) ℂ} {Z : LO}
    (h : PassedBy M xfer roots conj keep positive d hpc f Z) (c : ℂ) :
    PassedBy M xfer roots conj keep positive d hpc (c • f) Z := by
  unfold PassedBy at h ⊢
  have e1 : ((c • f) ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (wordAppend M xfer roots conj keep positive d hpc U' [Z])
      (wordAppend M xfer roots conj keep positive d hpc U [Z]) =
      c • (f ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (wordAppend M xfer roots conj keep positive d hpc U' [Z])
        (wordAppend M xfer roots conj keep positive d hpc U [Z]) := by
    rw [Matrix.smul_kronecker]; rfl
  have e2 : ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (c • f)) = c • ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ f) := Matrix.kronecker_smul _ _ _
  rw [e1, e2, Matrix.mul_smul, h, Matrix.smul_mul]

/-- A map of carriers survives a scalar. -/
theorem frobHom_smul' {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {V : (Fp).Carrier X} {V' : (Fp).Carrier Y} {T : Matrix Y X ℂ} (h : FrobCodeFamily.Carrier.Hom V V' T) (c : ℂ) :
    FrobCodeFamily.Carrier.Hom V V' (c • T) := by
  intro s a b
  rw [Matrix.mul_smul, Matrix.smul_mul, h s a b]

end Scaled

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The identification of rule (L2) beside the identity of `𝒩` -/

section Juxt

variable (B B' : LO) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
  (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)

include hU in
/-- **`1 ⊗ U` is a map of the lifts**, up to a nonzero factor. -/
theorem isWordLiftMap_juxt : ∃ c : ℂ, c ≠ 0 ∧ IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (c • juxtWordMap M xfer roots conj keep positive d hpc B B' U)) := by
  obtain ⟨c, hc, h⟩ := juxtWordMap_realisable M xfer roots conj keep positive d lxfer hpc B B' hU
  refine ⟨c, hc, isWordLiftMap_one_kron M xfer roots conj keep positive d lxfer hpc hper R _ h
    (frobHom_smul' M xfer roots conj keep positive d lxfer hpc
      (juxtWordMap_carrierHom M xfer roots conj keep positive d lxfer hpc B B' hU) c) fun Z => ?_⟩
  exact passedBy_smul_word M xfer roots conj keep positive d hpc
    (juxtWordMap_pass M xfer roots conj keep positive d lxfer hpc B B' hU Z) c

include hU in
/-- **`1 ⊗ U^*` is a map of the lifts**, up to a nonzero factor. -/
theorem isWordLiftMap_juxtAdj : ∃ c : ℂ, c ≠ 0 ∧ IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (c • juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U)) := by
  obtain ⟨c, hc, h⟩ := juxtWordMapAdj_realisable M xfer roots conj keep positive d lxfer hpc B B' hU
  refine ⟨c, hc, isWordLiftMap_one_kron M xfer roots conj keep positive d lxfer hpc hper R _ h
    (frobHom_smul' M xfer roots conj keep positive d lxfer hpc
      (juxtWordMapAdj_carrierHom M xfer roots conj keep positive d lxfer hpc B B' hU) c) fun Z => ?_⟩
  exact passedBy_smul_word M xfer roots conj keep positive d hpc
    (juxtWordMapAdj_pass M xfer roots conj keep positive d lxfer hpc B B' hU Z) c

end Juxt

/-! ### Reindexing the lifts of the words -/

section Reindex

/-- The coordinates `𝒩 ⊗ X̲ ⊗ Y̲` of the lift of a two-letter word, the empty tail erased. -/
def pairLiftFlat (k : ℕ) (B B' : LO) : LL k [B, B'] ≃ Fin k × (B.L × B'.L) :=
  Equiv.prodCongr (Equiv.refl (Fin k))
    (Equiv.prodCongr (Equiv.refl B.L) (chartSingleWord M xfer roots conj keep positive d hpc B'))

variable (B B' : LO) (U : Matrix (B.L × B'.L) (B.juxt B').L ℂ)

theorem one_kron_juxtWordMap_reindex (c : ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (c • juxtWordMap M xfer roots conj keep positive d hpc B B' U)) =
      (c • ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)).submatrix (pairLiftFlat M xfer roots conj keep positive d hpc k B B')
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B')) := by
  ext ⟨a, x, y, ⟨⟩⟩ ⟨a', j, ⟨⟩⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  rw [juxtWordMap_apply]
  show (1 : Matrix (Fin k) (Fin k) ℂ) a a' * (c * U (x, y) j) = c * ((1 : Matrix (Fin k) (Fin k) ℂ) a a' * U (x, y) j)
  ring

theorem one_kron_juxtWordMapAdj_reindex (c : ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (c • juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U)) =
      (c • ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)ᴴ).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B'))
        (pairLiftFlat M xfer roots conj keep positive d hpc k B B') := by
  ext ⟨a', j, ⟨⟩⟩ ⟨a, x, y, ⟨⟩⟩
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [juxtWordMapAdj, Matrix.kroneckerMap_apply, Matrix.one_apply, chartSingleLift, chartSingleWord, pairLiftFlat]
  rfl

end Reindex

/-! ### The map of the lifts behind the domain of the chart -/

section PairLift

variable (B : LO) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)

/-- The product `(P ⊗_𝒩 1)(1 ⊗_𝒩 Q)` of two maps of the lift of `X` on the lift of the word `[X, X]`. -/
def pairWordMid (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) : Matrix (LL k [B, B]) (LL k [B, B]) ℂ :=
  liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (P.submatrix (chartSingleLift M xfer roots conj keep positive d hpc k B)
        (chartSingleLift M xfer roots conj keep positive d hpc k B))
      (1 : Matrix (LL k [B]) (LL k [B]) ℂ) *
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL k [B]) (LL k [B]) ℂ)
      (Q.submatrix (chartSingleLift M xfer roots conj keep positive d hpc k B)
        (chartSingleLift M xfer roots conj keep positive d hpc k B))

/-- **The map of the lifts behind a product of two summands**, up to the factors `c, c'`:
`(1 ⊗ c' U^*) (P ⊗_𝒩 1) (1 ⊗_𝒩 Q) (1 ⊗ c U)` on the lift of the word of the bundle of `X ⊗ X`, for maps `P`, `Q` of
the lift of `X`. -/
def pairWordLift (c c' : ℂ) (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) :
    Matrix (LL k [B.juxt B]) (LL k [B.juxt B]) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (c' • juxtWordMapAdj M xfer roots conj keep positive d hpc B B U)) *
    pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q *
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (c • juxtWordMap M xfer roots conj keep positive d hpc B B U))

end PairLift

section PairLiftLaws

variable (B : LO) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
  (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)

include hU in
/-- **The map of the lifts behind a product of two summands is a map of the lifts**, for suitable nonzero factors, when
the two summands are maps of the lift of `X`. -/
theorem pairWordLift_isWordLiftMap {P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P)
    (hQ : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) Q) :
    ∃ c c' : ℂ, c ≠ 0 ∧ c' ≠ 0 ∧ IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (pairWordLift M xfer roots conj keep positive d lxfer hpc R B U c c' P Q) := by
  obtain ⟨c, hc, hF⟩ := isWordLiftMap_juxt M xfer roots conj keep positive d lxfer hpc hper R B B hU
  obtain ⟨c', hc', hA⟩ := isWordLiftMap_juxtAdj M xfer roots conj keep positive d lxfer hpc hper R B B hU
  have hP' := chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R B B P hP
  have hQ' := chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R B B Q hQ
  have h1 := isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R (k := k) [B]
  have hL := isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R hP' h1
  have hR := isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R h1 hQ'
  have hMid := isWordLiftMap_mul M xfer roots conj keep positive d lxfer hpc hper R hR hL
  refine ⟨c, c', hc, hc', ?_⟩
  exact isWordLiftMap_mul M xfer roots conj keep positive d lxfer hpc hper R hF
    (isWordLiftMap_mul M xfer roots conj keep positive d lxfer hpc hper R hMid hA)

/-- **The middle of the map behind a product of two summands, flattened**: `(P ⊗ 1)(1 ⊗_𝒩 Q)` on `(𝒩 ⊗ X̲) ⊗ X̲`. -/
theorem pairWordMid_eq (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) :
    pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q =
      ((P ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        carriedPast M xfer roots conj keep positive d lxfer hpc R
          (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
        (chartPairLift M xfer roots conj keep positive d hpc k B B) (chartPairLift M xfer roots conj keep positive d hpc k B B) := by
  unfold pairWordMid
  rw [chartSingle_prod_right, chartSingle_prod_left, Matrix.submatrix_mul_equiv]

/-- **The map behind a product of two summands, flattened**: `c c' (1 ⊗ U)^* ((P ⊗ 1)(1 ⊗_𝒩 Q)) (1 ⊗ U)` on
`𝒩 ⊗ (X ⊗ X)̲`, the middle read on `𝒩 ⊗ X̲ ⊗ X̲`. -/
theorem pairWordLift_eq (c c' : ℂ) (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) :
    pairWordLift M xfer roots conj keep positive d lxfer hpc R B U c c' P Q =
      ((c' * c) • (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)ᴴ *
        ((P ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R
            (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U))).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B))
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B)) := by
  unfold pairWordLift
  rw [pairWordMid_eq, one_kron_juxtWordMap_reindex, one_kron_juxtWordMapAdj_reindex]
  have hPr : chartPairLift M xfer roots conj keep positive d hpc k B B =
      (pairLiftFlat M xfer roots conj keep positive d hpc k B B).trans (Equiv.prodAssoc _ _ _).symm := rfl
  rw [hPr, Equiv.coe_trans, ← Matrix.submatrix_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm c c']

end PairLiftLaws

section CutLaws

variable (B : LO) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)

/-- **The cut of the flattened product of two summands is the cut of the map of the lifts behind it**:
`(1 ⊗ U)^* (((L_e ⊗ 1) P ⊗ 1)(1 ⊗_𝒩 Q)) (1 ⊗ U)`, read on the one-letter word, is `(c' c)⁻¹ (L_e ⊗ 1) g`. -/
theorem cut_pairWordLift_eq (e : Fin k → ℂ) {c c' : ℂ} (hcc : c' * c ≠ 0) (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) :
    (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)ᴴ *
        ((((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R
            (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B))
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B)) =
      (c' * c)⁻¹ • (wordLeft M xfer roots conj keep positive d lxfer hpc R [B.juxt B] e *
        pairWordLift M xfer roots conj keep positive d lxfer hpc R B U c c' P Q) := by
  rw [pairWordLift_eq, chartSingle_left, Matrix.submatrix_mul_equiv, Matrix.mul_smul]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hcc, one_smul]
  rw [cut_conj_juxt]
  rfl

end CutLaws

/-! ### The projection onto the domain of the chart -/

section Domain

/-- **Lemma 15.72(ii), the projection onto the domain of the chart is a map of the calculus at the cut `e`**: read on
the one-letter word of the bundle of `𝖠₀ = 𝔄 ⊗ 𝔄`, it is `(L_e ⊗ 1) g` up to a nonzero factor, for the map of the lifts
`g = (1 ⊗ U^*) (𝔭_i ⊗_𝒩 1) (1 ⊗_𝒩 𝔭_j) (1 ⊗ U)`. -/
theorem chartDomainProj_mem_cutLiftCalc (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k (Z₀))
        (chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [Z₀] [Z₀] := by
  obtain ⟨c, c', hc, hc', hg⟩ := pairWordLift_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (BA)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc)
    (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R i)
    (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R j)
  have h1 : wordLeft M xfer roots conj keep positive d lxfer hpc R [(BA).juxt (BA)] e *
      pairWordLift M xfer roots conj keep positive d lxfer hpc R (BA) (zeroAlgU M xfer roots conj keep positive d hpc)
        c c' (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i)
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [(BA).juxt (BA)] [(BA).juxt (BA)] :=
    Submodule.subset_span ⟨_, hg, rfl⟩
  have hmem := Submodule.smul_mem _ (c' * c)⁻¹ h1
  rw [← cut_pairWordLift_eq M xfer roots conj keep positive d lxfer hpc R (BA)
    (zeroAlgU M xfer roots conj keep positive d hpc) e (mul_ne_zero hc' hc)] at hmem
  kernel_exact hmem

end Domain

end SymPlGH.Paper.Section15Steps
