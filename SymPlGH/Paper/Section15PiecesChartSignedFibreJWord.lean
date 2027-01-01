module

public import SymPlGH.Paper.Section15ChartDomainCalc
public import SymPlGH.Paper.Section15PiecesChartSignedSummand
public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalancePlace
public import SymPlGH.Paper.Section15PiecesCalcAdjoint
public import SymPlGH.Paper.Section15PiecesChartSignedFibreJ

/-!
# The signed image of the domain of the chart at the printed family (Lemma 15.72, Step 8)

At the family of Lemma 15.67(a), in the calculus of the lifts at a cut `e` (`e` a central self-adjoint projection of
`𝒩` whose two actions agree on the lift of every word):

* `summandCut e i = (L_e ⊗ 1) 𝔭_i`, on the one-letter word `[𝔄]`, and `pairIdent e = (L_e ⊗ 1)(1 ⊗ U)` from the word of
  the bundle of `𝖠₀ = 𝔄 ⊗ 𝔄` to `[𝔄, 𝔄]`, are maps of the calculus, and so are their adjoints and products;
* `summandCut_prod`: the product `(L_e 𝔭_i) ⊗_𝒩 (L_e 𝔭_j)` is the cut `(L_e ⊗ 1) ((𝔭_i ⊗_𝒩 1)(1 ⊗_𝒩 𝔭_j))` of the
  map of the lifts behind the domain of the chart;
* `pairIdent_balance`: **the identification fixes the product of the two summands**:
  `Û Û^* (P_i ⊗_𝒩 P_j) = P_i ⊗_𝒩 P_j`, when the two summands lie at one point of `𝒪` (the place lemma);
* `chartDomainProj_eq_pairIdent`: **the projection onto the domain of the chart is `Û^* (P_i ⊗_𝒩 P_j) Û`**, read on the
  word of `𝖠₀`.

Paper: Lemma 15.72 (Step 8, the product of the two actions: the domain `𝖠` is the product of the two summands, cut by
`e`, and lies in the balanced part); rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "JW" => juxtWordMap M xfer roots conj keep positive d hpc (BA) (BA) (zeroAlgU M xfer roots conj keep positive d hpc)

/-- **The cut of a numbered summand**, `(L_e ⊗ 1) 𝔭_i` on the word `[𝔄]`. -/
def summandCut (e : Fin k → ℂ) (i : Cs.X centreSortJ) : Matrix (LL k [BA]) (LL k [BA]) ℂ :=
  Lf [BA] e * zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i

theorem zeroAlgSummandWord_isWordLiftMap (i : Cs.X centreSortJ) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i) :=
  chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R (BA) (BA) _
    (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R i)

theorem summandCut_mem (e : Fin k → ℂ) (i : Cs.X centreSortJ) :
    summandCut M xfer roots conj keep positive d lxfer hpc R e i ∈ (CL e).maps [BA] [BA] :=
  Submodule.subset_span ⟨_, zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i, rfl⟩

section Generic

variable (B : LO) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}

variable (U) in
/-- **The cut identification** `Û = (L_e ⊗ 1)(1 ⊗ U)` from the word of the bundle of `X ⊗ X` to `[X, X]`. -/
def pairIdent (e : Fin k → ℂ) : Matrix (LL k [B, B]) (LL k [B.juxt B]) ℂ :=
  Lf [B, B] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMap M xfer roots conj keep positive d hpc B B U)

theorem pairIdent_mem (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    (e : Fin k → ℂ) :
    pairIdent M xfer roots conj keep positive d lxfer hpc R B U e ∈ (CL e).maps [B.juxt B] [B, B] := by
  obtain ⟨c, hc, h⟩ := isWordLiftMap_juxt M xfer roots conj keep positive d lxfer hpc hper R B B hU
  have hm : Lf [B, B] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (c • juxtWordMap M xfer roots conj keep positive d hpc B B U)) ∈
      (CL e).maps [B.juxt B] [B, B] :=
    Submodule.subset_span ⟨_, h, rfl⟩
  have hm' := Submodule.smul_mem _ c⁻¹ hm
  rw [Matrix.kronecker_smul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at hm'
  exact hm'

/-- The cut of a map of the lift of `X`, on the word `[X]`. -/
def cutWord (e : Fin k → ℂ) (P : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) : Matrix (LL k [B]) (LL k [B]) ℂ :=
  Lf [B] e * P.submatrix (chartSingleLift M xfer roots conj keep positive d hpc k B)
    (chartSingleLift M xfer roots conj keep positive d hpc k B)

theorem cutWord_mem (e : Fin k → ℂ) {P : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P) :
    cutWord M xfer roots conj keep positive d lxfer hpc R B e P ∈ (CL e).maps [B] [B] :=
  Submodule.subset_span ⟨_, chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R B B P hP, rfl⟩

/-- **The product over `𝒩` of two cut maps is the cut of the map behind them**:
`(L_e P) ⊗_𝒩 (L_e Q) = (L_e ⊗ 1)((P ⊗_𝒩 1)(1 ⊗_𝒩 Q))`. -/
theorem cutWord_prod {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List LO, Rt W e = Lf W e) {P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P) :
    LWP (cutWord M xfer roots conj keep positive d lxfer hpc R B e P) (cutWord M xfer roots conj keep positive d lxfer hpc R B e Q) =
      Lf [B, B] e * pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q := by
  have hP' := chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R B B P hP
  unfold cutWord
  rw [liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R he hc hC hP'.2.2.1]
  congr 1
  unfold pairWordMid
  have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    (P.submatrix (chartSingleLift M xfer roots conj keep positive d hpc k B) (chartSingleLift M xfer roots conj keep positive d hpc k B))
    (1 : Matrix (LL k [B]) (LL k [B]) ℂ) (1 : Matrix (LL k [B]) (LL k [B]) ℂ)
    (Q.submatrix (chartSingleLift M xfer roots conj keep positive d hpc k B) (chartSingleLift M xfer roots conj keep positive d hpc k B))
    (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one, Matrix.one_mul] at h
  exact h

/-- The map behind the product of two lift maps commutes with the cut. -/
theorem pairWordMid_comm_cut {e : Fin k → ℂ} {P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P)
    (hQ : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) Q) :
    pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q * Lf [B, B] e =
      Lf [B, B] e * pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q := by
  have hP' := chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R B B P hP
  have hQ' := chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R B B Q hQ
  have h1 := isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R (k := k) [B]
  have hL := isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R hP' h1
  have hR := isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R h1 hQ'
  have hMid := isWordLiftMap_mul M xfer roots conj keep positive d lxfer hpc hper R hR hL
  exact hMid.2.1 e

/-- The adjoint of the cut identification, for a self-adjoint `e`. -/
theorem pairIdent_conjTranspose {e : Fin k → ℂ} (hs : regAlgStar (frobRegAlg R) e = e) :
    (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMapAdj M xfer roots conj keep positive d hpc B B U) * Lf [B, B] e := by
  rw [pairIdent, Matrix.conjTranspose_mul, wordLeft_conjTranspose M xfer roots conj keep positive d lxfer hpc R, hs,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, juxtWordMap_conjTranspose]

/-- **The projection onto the domain, read through the identification**: `Û^* ((L_e ⊗ 1) g) Û = (L_e ⊗ 1)(1 ⊗ U^*) g
(1 ⊗ U)` for the map `g` behind the product of two lift maps. -/
theorem pairIdent_conj {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    {P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P)
    (hQ : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) Q) :
    (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ *
        (Lf [B, B] e * pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q) *
        pairIdent M xfer roots conj keep positive d lxfer hpc R B U e =
      Lf [B.juxt B] e * pairWordLift M xfer roots conj keep positive d lxfer hpc R B U 1 1 P Q := by
  have hI := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [B, B]
  have hcm := pairWordMid_comm_cut M xfer roots conj keep positive d lxfer hpc hper R B (e := e) hP hQ
  rw [pairIdent_conjTranspose M xfer roots conj keep positive d lxfer hpc R B hs, pairIdent, pairWordLift, one_smul,
    one_smul]
  have c1 : Lf [B.juxt B] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMapAdj M xfer roots conj keep positive d hpc B B U) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMapAdj M xfer roots conj keep positive d hpc B B U) * Lf [B, B] e := by
    unfold wordLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q) (Lf [B, B] e), hcm,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Lf [B, B] e) (Lf [B, B] e), hI,
    ← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMapAdj M xfer roots conj keep positive d hpc B B U)
      (Lf [B, B] e), ← c1, Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.mul_assoc (Lf [B.juxt B] e), c1, Matrix.mul_assoc, ← Matrix.mul_assoc (Lf [B, B] e)
    (Lf [B, B] e), hI, ← Matrix.mul_assoc _ (Lf [B, B] e), ← c1, Matrix.mul_assoc]

/-- The cut on the word `[X, X]`, read on `(𝒩 ⊗ X̲) ⊗ X̲`. -/
theorem wordLeft_pair_eq (e : Fin k → ℂ) :
    Lf [B, B] e = ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
      (chartPairLift M xfer roots conj keep positive d hpc k B B) (chartPairLift M xfer roots conj keep positive d hpc k B B) := by
  ext ⟨a, x, y, ⟨⟩⟩ ⟨a', x', y', ⟨⟩⟩
  show leftMulR (frobRegAlg R) e a a' * (1 : Matrix (WL [B, B]) (WL [B, B]) ℂ) (x, y, ()) (x', y', ()) =
    leftMulR (frobRegAlg R) e a a' * (1 : Matrix B.L B.L ℂ) x x' * (1 : Matrix B.L B.L ℂ) y y'
  by_cases hx : x = x'
  · by_cases hy : y = y'
    · subst hx hy; simp
    · have hne : ((x, y, ()) : WL [B, B]) ≠ (x', y', ()) := fun h => hy (congrArg (fun p => p.2.1) h)
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hy]; simp
  · have hne : ((x, y, ()) : WL [B, B]) ≠ (x', y', ()) := fun h => hx (congrArg Prod.fst h)
    rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hx]; simp

/-- **The cut of the map behind the product of two lift maps, flattened**:
`(L_e ⊗ 1) g = ((L_e P ⊗ 1)(1 ⊗_𝒩 Q))` on `𝒩 ⊗ X̲ ⊗ X̲`. -/
theorem cut_pairWordMid_eq (e : Fin k → ℂ) (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) :
    Lf [B, B] e * pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q =
      (((((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        carriedPast M xfer roots conj keep positive d lxfer hpc R
          (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (pairLiftFlat M xfer roots conj keep positive d hpc k B B) (pairLiftFlat M xfer roots conj keep positive d hpc k B B) := by
  rw [pairWordMid_eq, wordLeft_pair_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.submatrix_submatrix]
  rfl

/-- The identification followed by its adjoint, read on `𝒩 ⊗ X̲ ⊗ X̲`: `(1 ⊗ U)(1 ⊗ U)^*`. -/
theorem juxtWordMap_mul_adj :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMap M xfer roots conj keep positive d hpc B B U) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMapAdj M xfer roots conj keep positive d hpc B B U) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)ᴴ).submatrix
        (pairLiftFlat M xfer roots conj keep positive d hpc k B B) (pairLiftFlat M xfer roots conj keep positive d hpc k B B) := by
  have h1 := one_kron_juxtWordMap_reindex M xfer roots conj keep positive d hpc (k := k) B B U 1
  have h2 := one_kron_juxtWordMapAdj_reindex M xfer roots conj keep positive d hpc (k := k) B B U 1
  rw [one_smul, one_smul] at h1 h2
  rw [h1, h2, Matrix.submatrix_mul_equiv]

/-- **The identification fixes the product of two lift maps** when, flattened, `(1 ⊗ U)(1 ⊗ U)^*` fixes it:
`Û Û^* ((L_e ⊗ 1) g) = (L_e ⊗ 1) g`. -/
theorem pairIdent_balance {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    (hs : regAlgStar (frobRegAlg R) e = e) (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ)
    (hQ : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)ᴴ *
        ((((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R
            (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      ((((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R
            (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :
    pairIdent M xfer roots conj keep positive d lxfer hpc R B U e *
        (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ *
        (Lf [B, B] e * pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q) =
      Lf [B, B] e * pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q := by
  have hI := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [B, B]
  rw [pairIdent_conjTranspose M xfer roots conj keep positive d lxfer hpc R B hs, pairIdent]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Lf [B, B] e) (Lf [B, B] e) (pairWordMid M xfer roots conj keep positive d lxfer hpc R B P Q), hI,
    ← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMap M xfer roots conj keep positive d hpc B B U),
    juxtWordMap_mul_adj, cut_pairWordMid_eq, Matrix.submatrix_mul_equiv, hQ, ← cut_pairWordMid_eq,
    ← Matrix.mul_assoc, hI]

variable (U) in
/-- The balance of the identification, `Û Û^*`, on the word `[X, X]`. -/
def pairBal (e : Fin k → ℂ) : Matrix (LL k [B, B]) (LL k [B, B]) ℂ :=
  pairIdent M xfer roots conj keep positive d lxfer hpc R B U e * (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ

/-- The product over `𝒩` of two cut maps, on the word `[X, X]`. -/
abbrev cutPair (e : Fin k → ℂ) (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) : Matrix (LL k [B, B]) (LL k [B, B]) ℂ :=
  LWP (cutWord M xfer roots conj keep positive d lxfer hpc R B e P) (cutWord M xfer roots conj keep positive d lxfer hpc R B e Q)

/-- **The identification fixes the product of two cut lift maps** (`hbal` in the calculus) when, flattened,
`(1 ⊗ U)(1 ⊗ U)^*` fixes `(L_e P ⊗ 1)(1 ⊗_𝒩 Q)`. -/
theorem cutPair_balance {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hs : regAlgStar (frobRegAlg R) e = e) (hC : ∀ W : List LO, Rt W e = Lf W e)
    {P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P)
    (hQ : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)ᴴ *
        ((((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R
            (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      ((((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R
            (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :
    pairBal M xfer roots conj keep positive d lxfer hpc R B U e *
        cutPair M xfer roots conj keep positive d lxfer hpc R B e P Q =
      cutPair M xfer roots conj keep positive d lxfer hpc R B e P Q := by
  unfold cutPair pairBal
  rw [cutWord_prod M xfer roots conj keep positive d lxfer hpc hper R B he hc hC hP]
  exact pairIdent_balance M xfer roots conj keep positive d lxfer hpc R B he hs P Q hQ

/-- The product of two cut lift maps read through the identification, `Û^* (P ⊗_𝒩 Q) Û`. -/
def pairConj (e : Fin k → ℂ) (P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) :
    Matrix (LL k [B.juxt B]) (LL k [B.juxt B]) ℂ :=
  (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ * cutPair M xfer roots conj keep positive d lxfer hpc R B e P Q *
    pairIdent M xfer roots conj keep positive d lxfer hpc R B U e

/-- **`Û^* (L_e P ⊗_𝒩 L_e Q) Û` is the projection behind the domain, flattened**:
`(1 ⊗ U)^* ((L_e P ⊗ 1)(1 ⊗_𝒩 Q)) (1 ⊗ U)` on the word of the bundle of `X ⊗ X`. -/
theorem pairConj_eq {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hs : regAlgStar (frobRegAlg R) e = e) (hC : ∀ W : List LO, Rt W e = Lf W e)
    {P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P)
    (hQ : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) Q) :
    pairConj M xfer roots conj keep positive d lxfer hpc R B (U := U) e P Q =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)ᴴ *
        ((((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R
            (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Q).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B))
        (chartSingleLift M xfer roots conj keep positive d hpc k (B.juxt B)) := by
  unfold pairConj cutPair
  rw [cutWord_prod M xfer roots conj keep positive d lxfer hpc hper R B he hc hC hP,
    pairIdent_conj M xfer roots conj keep positive d lxfer hpc hper R B he hs hP hQ,
    cut_pairWordLift_eq M xfer roots conj keep positive d lxfer hpc R B U e (by norm_num : (1 : ℂ) * 1 ≠ 0) P Q]
  simp

/-- **The memberships that `signedImageJ_iso` and `omega_hbal` use**: `Û`, `Û^*`, the cut lift maps `P`, `Q`, their
product over `𝒩` and `Û^* (P ⊗_𝒩 Q)` are maps of the calculus at `e`. -/
theorem cutPair_mems (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hs : regAlgStar (frobRegAlg R) e = e) (hC : ∀ W : List LO, Rt W e = Lf W e)
    {P Q : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) P)
    (hQ : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B) Q) :
    pairIdent M xfer roots conj keep positive d lxfer hpc R B U e ∈ (CL e).maps [B.juxt B] [B, B] ∧
    (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ ∈ (CL e).maps [B, B] [B.juxt B] ∧
    cutWord M xfer roots conj keep positive d lxfer hpc R B e P ∈ (CL e).maps [B] [B] ∧
    cutWord M xfer roots conj keep positive d lxfer hpc R B e Q ∈ (CL e).maps [B] [B] ∧
    cutPair M xfer roots conj keep positive d lxfer hpc R B e P Q ∈ (CL e).maps [B, B] [B, B] ∧
    (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ * cutPair M xfer roots conj keep positive d lxfer hpc R B e P Q ∈
      (CL e).maps [B, B] [B.juxt B] := by
  have h1 := pairIdent_mem M xfer roots conj keep positive d lxfer hpc hper R B hU e
  have h2 := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs h1
  have h3 := cutWord_mem M xfer roots conj keep positive d lxfer hpc hper R B e hP
  have h4 := cutWord_mem M xfer roots conj keep positive d lxfer hpc hper R B e hQ
  have h5 := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC h3 h4
  exact ⟨h1, h2, h3, h4, h5, cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he h5 h2⟩

end Generic

/-! ### At the grade-zero algebra -/

section Printed

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

/-- **The balance fixes the product of the two summands, flattened** (from the place lemma): `(1 ⊗ U)(1 ⊗ U)^*` fixes the
two summands cut by `e`, `(L_e 𝔭_i ⊗ 1)(1 ⊗_𝒩 𝔭_j)`. -/
theorem zeroAlgPair_balance {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (BA)) (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e) (bundleObjectPass R (BA)))
    (i j : Cs.X centreSortJ) {g₀ : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g₀) :
    WU * (WU)ᴴ * (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) =
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
  have h := zeroAlgPairCut_contained_of_point M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj
  have hh := (zeroAlgPairCut_idem_herm M xfer roots conj keep positive d lxfer hpc R hc he i j).2
  have hQh : ((zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
      (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc))ᴴ =
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
    rw [Matrix.conjTranspose_submatrix, hh]
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQh] at h2
  simpa only [Matrix.mul_assoc] using h2

include hper in
set_option maxHeartbeats 1600000 in
/-- **The identification fixes the product of the two cut summands**, `Û Û^* (P_i ⊗_𝒩 P_j) = P_i ⊗_𝒩 P_j`, for two
summands at one point of `𝒪` (the hypothesis `hbal` of `signedImageJ_iso`, in the calculus). -/
theorem summandCut_pair_balance {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (BA)) (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e) (bundleObjectPass R (BA)))
    (hC : ∀ W : List LO, Rt W e = Lf W e)
    (i j : Cs.X centreSortJ) {g₀ : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g₀) :
    pairBal M xfer roots conj keep positive d lxfer hpc R (BA) (zeroAlgU M xfer roots conj keep positive d hpc) e *
        cutPair M xfer roots conj keep positive d lxfer hpc R (BA) e
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) =
      cutPair M xfer roots conj keep positive d lxfer hpc R (BA) e
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) :=
  cutPair_balance M xfer roots conj keep positive d lxfer hpc hper R (BA) hc.2.1 hc.1 hc.2.2 hC
    (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R i)
    (zeroAlgPair_balance M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj)

include hper in
set_option maxHeartbeats 1600000 in
/-- **The projection onto the domain of the chart is `Û^* (P_i ⊗_𝒩 P_j) Û`**, read on the word of the bundle of
`𝖠₀` (`J J^*` of `signedImageJ_range`). -/
theorem chartDomainProj_eq_pairConj {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : ∀ W : List LO, Rt W e = Lf W e) (i j : Cs.X centreSortJ) :
    pairConj M xfer roots conj keep positive d lxfer hpc R (BA) (U := zeroAlgU M xfer roots conj keep positive d hpc) e
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) =
      (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)) (chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)) := by
  rw [pairConj_eq M xfer roots conj keep positive d lxfer hpc hper R (BA) hc.2.1 hc.1 hc.2.2 hC
    (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R i)
    (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R j)]
  rfl

end Printed

end SymPlGH.Paper.Section15Steps
