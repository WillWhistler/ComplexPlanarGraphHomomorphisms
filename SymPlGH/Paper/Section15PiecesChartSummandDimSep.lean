module

public import SymPlGH.Paper.Section15PiecesChartSummandDimCalc

/-!
# The separability diagram in the calculus of the lifts at a cut (Lemma 15.72, Step 8)

At a cut `e`, for maps `μ = L_e (1 ⊗ μ̲)` and `η = L_e (1 ⊗ η̲)` of bundles of words beside the identity of `𝒩`, the
separability diagram `μ (1_e ⊗_𝒩 μ c) (μ^* η ⊗_𝒩 1_e)` of the calculus (with the associator and the left unitor the
identities of the words) is itself the cut of a map of bundles of words beside the identity of `𝒩`: the diagram of
`μ̲`, `η̲` and the passage of the bundles of words.

* `liftWordCross_eq_oneKron`, `cutLiftCalc_cross_eq`: the crossing of the calculus is `L_e (1 ⊗ c̲)`;
* `cutOneKron_mul`, `cutOneKron_conjTranspose_mul`: products of cut maps;
* `liftWordProd_cut_idm_right`: `L_e (1 ⊗ Y) ⊗_𝒩 1_e = L_e (1 ⊗ (Y ⊗ 1))`;
* `sepCupW`, `sepWord`: the cup strand and the separability diagram of bundles of words;
* `cutSepDiagram_eq`: **the separability diagram at the cut is `L_e (1 ⊗ D̲_W)`**, `D̲_W = sepWord μ̲ η̲`.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*); Lemma 15.63 (Step 3, *The centre*).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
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

/-! ### The crossing and the products of cut maps -/

/-- The passage of the bundles of two words, on the coordinates of the concatenations. -/
def pairCrossW (U V : List LO) : Matrix (WL (V ++ U)) (WL (U ++ V)) ℂ :=
  (wordCross M xfer roots conj keep positive d hpc U V).submatrix (wordAppend M xfer roots conj keep positive d hpc V U)
    (wordAppend M xfer roots conj keep positive d hpc U V)

/-- **The passage `c_{U,V}` of the lifts is the passage of the bundles beside the identity of `𝒩`.** -/
theorem liftWordCross_eq_oneKron (U V : List LO) :
    (liftWordCross M xfer roots conj keep positive d hpc U V : Matrix (LL k (V ++ U)) (LL k (U ++ V)) ℂ) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ pairCrossW M xfer roots conj keep positive d hpc U V := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [liftWordCross, pairCrossW, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]

section Cut

variable {e : Fin k → ℂ}

/-- **The crossing of the calculus at the cut** is `L_e (1 ⊗ c̲)`. -/
theorem cutLiftCalc_cross_eq (U V : List LO) :
    (CL e).cross U V = cutOneKron M xfer roots conj keep positive d lxfer hpc R e
      (pairCrossW M xfer roots conj keep positive d hpc U V) := by
  show wordLeft M xfer roots conj keep positive d lxfer hpc R (V ++ U) e *
      liftWordCross M xfer roots conj keep positive d hpc U V = _
  rw [liftWordCross_eq_oneKron]
  rfl

/-- The product of two cut maps of bundles is the cut of their product. -/
theorem cutOneKron_mul (he : regAlgProd (frobRegAlg R) e e = e) {U U' U'' : List LO} (X : Matrix (WL U') (WL U) ℂ)
    (Y : Matrix (WL U'') (WL U') ℂ) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e Y *
        cutOneKron M xfer roots conj keep positive d lxfer hpc R e X =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e (Y * X) := by
  unfold cutOneKron
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Y),
    ← wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e Y, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Lf U'' e), wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he,
    wordOneKron_mul_wordOneKron]

/-- The adjoint of a cut map of bundles times a cut map is the cut of the product. -/
theorem cutOneKron_conjTranspose_mul (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    {U U' U'' : List LO} (X : Matrix (WL U') (WL U'') ℂ) (Y : Matrix (WL U') (WL U) ℂ) :
    (cutOneKron M xfer roots conj keep positive d lxfer hpc R e X)ᴴ *
        cutOneKron M xfer roots conj keep positive d lxfer hpc R e Y =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e (Xᴴ * Y) := by
  rw [cutOneKron_conjTranspose M xfer roots conj keep positive d lxfer hpc R hs]
  unfold cutOneKron
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Lf U' e), wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he,
    ← Matrix.mul_assoc, ← wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e Xᴴ,
    Matrix.mul_assoc, wordOneKron_mul_wordOneKron]

/-- **A cut map of bundles over `𝒩` beside the identity at the cut**: `L_e (1 ⊗ Y) ⊗_𝒩 1_e = L_e (1 ⊗ (Y ⊗ 1))`. -/
theorem liftWordProd_cut_idm_right (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List LO, Rt W e = Lf W e) {U U' : List LO} (V : List LO) (Y : Matrix (WL U') (WL U) ℂ) :
    LWP (cutOneKron M xfer roots conj keep positive d lxfer hpc R e Y) (Lf V e) =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e
        ((Y ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix (wordAppend M xfer roots conj keep positive d hpc U' V)
          (wordAppend M xfer roots conj keep positive d hpc U V)) := by
  have e1 : cutOneKron M xfer roots conj keep positive d lxfer hpc R e Y =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Y) * Lf U e :=
    wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e Y
  have e2 : Lf V e = (1 : Matrix (LL k V) (LL k V) ℂ) * Lf V e := (Matrix.one_mul _).symm
  rw [e1, e2, liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _
    (fun w => wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U e w)
    (fun z => by rw [Matrix.one_mul, Matrix.mul_one]), liftWordProd_one_kron_one]
  have h := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R he hc hC
    (U := U) (U' := U) (V := V) (V' := V) (g := 1) (g' := 1) (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one, Matrix.mul_one, liftWordProd_one, Matrix.mul_one] at h
  rw [h]
  exact (wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e _).symm

end Cut

/-! ### The separability diagram -/

/-- The cup strand `μ̲^* η̲ ⊗ 1` of the separability diagram of bundles, on `[B] ++ ([B] ++ [B])`. -/
def sepCupW (B : LO) (μw : Matrix (WL [B]) (WL ([B] ++ [B])) ℂ) (ηw : Matrix (WL [B]) (WL []) ℂ) :
    Matrix (WL ([B] ++ ([B] ++ [B]))) (WL [B]) ℂ :=
  ((μwᴴ * ηw) ⊗ₖ (1 : Matrix (WL [B]) (WL [B]) ℂ)).submatrix
    (wordAppend M xfer roots conj keep positive d hpc ([B] ++ [B]) [B]) (wordAppend M xfer roots conj keep positive d hpc [] [B])

/-- **The separability diagram of bundles of words** `μ̲ (1 ⊗ μ̲ c̲) (μ̲^* η̲ ⊗ 1)`, `c̲` the passage of `[B]` through
itself. -/
def sepWord (B : LO) (μw : Matrix (WL [B]) (WL ([B] ++ [B])) ℂ) (ηw : Matrix (WL [B]) (WL []) ℂ) :
    Matrix (WL [B]) (WL [B]) ℂ :=
  μw * pairOneKron M xfer roots conj keep positive d hpc B (μw * pairCrossW M xfer roots conj keep positive d hpc [B] [B]) *
    sepCupW M xfer roots conj keep positive d hpc B μw ηw

section Cut

variable {e : Fin k → ℂ}

/-- The identity of `[B, B, B]` at the cut, from `(B ⊗ B) ⊗ B` to `B ⊗ (B ⊗ B)`: the associator of the calculus. -/
def cutAssocIdm (e : Fin k → ℂ) (B : LO) : Matrix (LL k ([B] ++ ([B] ++ [B]))) (LL k (([B] ++ [B]) ++ [B])) ℂ :=
  Lf [B, B, B] e

/-- The identity of `[B]` at the cut, from `B` to `[] ⊗ B`: the left unitor of the calculus. -/
def cutUnitorIdm (e : Fin k → ℂ) (B : LO) : Matrix (LL k ([] ++ [B])) (LL k [B]) ℂ :=
  Lf [B] e

/-- A cut map of bundles is unchanged by the cut on its input. -/
theorem cutOneKron_mul_wordLeft (he : regAlgProd (frobRegAlg R) e e = e) {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e X * Lf U e =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e X := by
  unfold cutOneKron
  rw [Matrix.mul_assoc, ← wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e X,
    ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]

/-- The associator of the calculus is absorbed by a cut map after it. -/
theorem cutAssocIdm_mul_cutOneKron (he : regAlgProd (frobRegAlg R) e e = e) (B : LO) {U : List LO}
    (X : Matrix (WL (([B] ++ [B]) ++ [B])) (WL U) ℂ) :
    cutAssocIdm M xfer roots conj keep positive d lxfer hpc R e B * cutOneKron M xfer roots conj keep positive d lxfer hpc R e X =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e
        (X : Matrix (WL ([B] ++ ([B] ++ [B]))) (WL U) ℂ) := by
  unfold cutAssocIdm cutOneKron
  rw [← Matrix.mul_assoc]
  exact congrArg (· * _) (wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [B, B, B])

/-- A cut map is unchanged by the left unitor of the calculus. -/
theorem cutOneKron_mul_cutUnitorIdm (he : regAlgProd (frobRegAlg R) e e = e) (B : LO) {U' : List LO}
    (X : Matrix (WL U') (WL ([] ++ [B])) ℂ) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e X * cutUnitorIdm M xfer roots conj keep positive d lxfer hpc R e B =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e (X : Matrix (WL U') (WL [B]) ℂ) := by
  unfold cutUnitorIdm
  exact cutOneKron_mul_wordLeft M xfer roots conj keep positive d lxfer hpc R he (U := [B]) X

/-- **The separability diagram at the cut** (Lemma 15.72, Step 8): for `μ = L_e (1 ⊗ μ̲)` and `η = L_e (1 ⊗ η̲)`, the
diagram `μ (1_e ⊗_𝒩 μ c) 1_e (μ^* η ⊗_𝒩 1_e) 1_e` of the calculus is `L_e (1 ⊗ sepWord μ̲ η̲)`. -/
theorem cutSepDiagram_eq (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e) (B : LO)
    (μw : Matrix (WL [B]) (WL ([B] ++ [B])) ℂ) (ηw : Matrix (WL [B]) (WL []) ℂ) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw *
        LWP (Lf [B] e) (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw * (CL e).cross [B] [B]) *
        cutAssocIdm M xfer roots conj keep positive d lxfer hpc R e B *
        LWP ((cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)ᴴ *
          cutOneKron M xfer roots conj keep positive d lxfer hpc R e (U := []) ηw) (Lf [B] e) *
        cutUnitorIdm M xfer roots conj keep positive d lxfer hpc R e B =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e (sepWord M xfer roots conj keep positive d hpc B μw ηw) := by
  rw [cutLiftCalc_cross_eq, cutOneKron_mul M xfer roots conj keep positive d lxfer hpc R he,
    liftWordProd_idm_cutOneKron M xfer roots conj keep positive d lxfer hpc R he hc hC,
    cutOneKron_conjTranspose_mul M xfer roots conj keep positive d lxfer hpc R he hs,
    liftWordProd_cut_idm_right M xfer roots conj keep positive d lxfer hpc R he hc hC]
  simp only [Matrix.mul_assoc]
  rw [cutOneKron_mul_cutUnitorIdm M xfer roots conj keep positive d lxfer hpc R he,
    cutAssocIdm_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he,
    cutOneKron_mul M xfer roots conj keep positive d lxfer hpc R he,
    cutOneKron_mul M xfer roots conj keep positive d lxfer hpc R he]
  unfold sepWord sepCupW
  rw [Matrix.mul_assoc]

end Cut

end SymPlGH.Paper.Section15Steps
