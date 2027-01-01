module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgGeneric
public import SymPlGH.Paper.Section15PiecesChartSummandDimCalc
public import SymPlGH.Paper.Section15PiecesCalcAdjoint
public import SymPlGH.Paper.Section15PiecesChartSignedUnit

/-!
# The fibre algebra at a cut from maps of bundles of words (Lemma 15.72, Step 8)

At the family of Lemma 15.67(a), let `μ̲ : [B, B] → [B]` and `η̲ : [] → [B]` be maps of the bundles of words with
`1_𝒩 ⊗ μ̲`, `1_𝒩 ⊗ η̲` commuting with the right action of `𝒩`, and cut by a central self-adjoint idempotent `e` whose
two actions agree on the lifts: `μ = L_e (1 ⊗ μ̲)`, `η = L_e (1 ⊗ η̲)`. The relations of a special dagger Frobenius
algebra among `μ̲`, `η̲` on the words, with `‖η̲‖² = |X̲|`, give those among `μ`, `η` in the calculus of the lifts at
`e`, with the identities of the words as associator and unitors (`cutFrobData`): signed coordinates `ω` at `e` with
coherent splittings then carry the fibre algebra of `B` at `e`, `m = ω(μ)`, `u = ω(η)`.

* `rightOneKron`: a map of bundles beside the identity of a word on the right;
* `cutOneKron_mul_cutOneKron`, `cutOneKron_mul_idm`, `cutOneKron_one`, `cutOneKron_adj`: the cut maps compose as the
  maps of the bundles;
* `liftWordProd_cutOneKron_idm`: `L_e (1 ⊗ X) ⊗_𝒩 1_e = L_e (1 ⊗ X ⊗ 1)`;
* `trace_cutOneKron`: `tr L_e (1 ⊗ X) = tr L_e · tr X`;
* `cutFrobData`: **the special dagger Frobenius algebra of the calculus at `e`**, with its readings.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: the relations of Step 3 hold for the bundled maps and are
read in the coordinates at `e`); Lemma 15.75; rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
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

/-- **A map of bundles beside the identity of a word on the right**: `X ⊗ 1_V` from `U ++ V` to `U′ ++ V`. -/
def rightOneKron {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) (V : List LO) :
    Matrix (WL (U' ++ V)) (WL (U ++ V)) ℂ :=
  (X ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix (wordAppend M xfer roots conj keep positive d hpc U' V)
    (wordAppend M xfer roots conj keep positive d hpc U V)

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
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

/-! ### The cut maps compose as the maps of the bundles -/

theorem cutOneKron_mul_cutOneKron (he : regAlgProd (frobRegAlg R) e e = e) {U U' U'' : List LO}
    (X : Matrix (WL U') (WL U) ℂ) (Y : Matrix (WL U'') (WL U') ℂ) :
    COK e Y * COK e X = COK e (Y * X) := by
  unfold cutOneKron
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Y),
    ← wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e Y, Matrix.mul_assoc,
    wordOneKron_mul_wordOneKron, ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]

theorem cutOneKron_mul_idm (he : regAlgProd (frobRegAlg R) e e = e) {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) :
    COK e X * Lf U e = COK e X := by
  unfold cutOneKron
  rw [Matrix.mul_assoc, ← wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e X,
    ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]

theorem cutOneKron_one (U : List LO) : COK e (1 : Matrix (WL U) (WL U) ℂ) = Lf U e := by
  unfold cutOneKron
  rw [Matrix.one_kronecker_one, Matrix.mul_one]

theorem cutOneKron_adj (hs : regAlgStar (frobRegAlg R) e = e) {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) :
    (COK e X)ᴴ = COK e Xᴴ := by
  rw [cutOneKron_conjTranspose M xfer roots conj keep positive d lxfer hpc R hs, cutOneKron,
    wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e Xᴴ]

theorem wordLeft_adj (hs : regAlgStar (frobRegAlg R) e = e) (U : List LO) : (Lf U e)ᴴ = Lf U e := by
  rw [wordLeft_conjTranspose' M xfer roots conj keep positive d lxfer hpc R, hs]

/-- `1 ⊗ X` beside the identity of a word on the right, over `𝒩`. -/
theorem liftWordProd_oneKron_one {U U' V : List LO} (X : Matrix (WL U') (WL U) ℂ) :
    LWP ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) (1 : Matrix (LL k V) (LL k V) ℂ) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rightOneKron M xfer roots conj keep positive d hpc X V := by
  ext ⟨a, w'⟩ ⟨b, w⟩
  rw [liftWordProd_one_right_apply]
  simp only [rightOneKron, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs <;> ring

/-- **The cut of a map of bundles beside the identity at the cut on the right**:
`L_e (1 ⊗ X) ⊗_𝒩 1_e = L_e (1 ⊗ X ⊗ 1)`. -/
theorem liftWordProd_cutOneKron_idm (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List LO, Rt W e = Lf W e) {U U' : List LO} (V : List LO) (X : Matrix (WL U') (WL U) ℂ)
    (hgr : ∀ w, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * Rt U w = Rt U' w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X)) :
    LWP (COK e X) (Lf V e) = COK e (rightOneKron M xfer roots conj keep positive d hpc X V) := by
  have h := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R he hc hC
    (V := V) (V' := V) (g := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) (g' := 1) hgr
  rw [Matrix.mul_one, liftWordProd_oneKron_one] at h
  exact h

/-- **The trace of a cut map of bundles**: `tr L_e (1 ⊗ X) = tr L_e · tr X`. -/
theorem trace_cutOneKron {U : List LO} (X : Matrix (WL U) (WL U) ℂ) :
    Matrix.trace (COK e X) = Matrix.trace (leftMulR (frobRegAlg R) e) * Matrix.trace X := by
  unfold cutOneKron wordLeft
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_kronecker]

/-! ### The maps of the words beside an identity, on the words of one bundle -/

section Words

variable (B : LO)

/-- The unit beside the identity on the right, `η̲ ⊗ 1 : [B] → [B, B]`. -/
abbrev unitLeftW (ηw : Matrix (WL [B]) (WL []) ℂ) : Matrix (WL [B, B]) (WL [B]) ℂ :=
  rightOneKron M xfer roots conj keep positive d hpc ηw [B]

/-- The unit beside the identity on the left, `1 ⊗ η̲ : [B] → [B, B]`. -/
abbrev unitRightW (ηw : Matrix (WL [B]) (WL []) ℂ) : Matrix (WL [B, B]) (WL [B]) ℂ :=
  pairOneKron M xfer roots conj keep positive d hpc B ηw

/-- The product beside the identity on the right, `μ̲ ⊗ 1 : [B, B, B] → [B, B]`. -/
abbrev mulLeftW (μw : Matrix (WL [B]) (WL [B, B]) ℂ) : Matrix (WL [B, B]) (WL [B, B, B]) ℂ :=
  rightOneKron M xfer roots conj keep positive d hpc μw [B]

/-- The product beside the identity on the left, `1 ⊗ μ̲ : [B, B, B] → [B, B]`. -/
abbrev mulRightW (μw : Matrix (WL [B]) (WL [B, B]) ℂ) : Matrix (WL [B, B]) (WL [B, B, B]) ℂ :=
  pairOneKron M xfer roots conj keep positive d hpc B μw

/-- The coproduct beside the identity on the left, `1 ⊗ μ̲^* : [B, B] → [B, B, B]`. -/
abbrev comulRightW (μw : Matrix (WL [B]) (WL [B, B]) ℂ) : Matrix (WL [B, B, B]) (WL [B, B]) ℂ :=
  pairOneKron M xfer roots conj keep positive d hpc B μwᴴ

end Words

variable {M xfer roots conj keep positive d lxfer hpc hper R} in
/-- **The splittings of signed coordinates at the cut are coherent** on a word of one letter, with the identities
as the identifications of the coordinates of equal words. -/
theorem CutSignedCoords.splitCoherent_refl (ω : CutSignedCoords (CL e)) (B : LO) :
    SplitCoherent ω [B] [] (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) :=
  ω.splitCoherent [B] [] rfl rfl rfl

/-! ### The special dagger Frobenius algebra of the calculus at the cut -/

section Data

variable (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
  (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e)
  (ω : CutSignedCoords (CL e)) (B : LO) (μw : Matrix (WL [B]) (WL [B, B]) ℂ) (ηw : Matrix (WL [B]) (WL []) ℂ)

/-- **The relations of a special dagger Frobenius algebra on the words**, with the right actions of `𝒩` and the
closure of the unit, and the membership of the cut product and unit in the calculus at `e`. -/
structure WordFrobLaws (e : Fin k → ℂ) : Prop where
  hμ : COK e μw ∈ (CL e).maps [B, B] [B]
  hη : COK e ηw ∈ (CL e).maps [] [B]
  hgrμ : ∀ w, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ μw) * Rt [B, B] w =
    Rt [B] w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ μw)
  hgrη : ∀ w, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ηw) * Rt [] w = Rt [B] w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ηw)
  hgrμH : ∀ w, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ μwᴴ) * Rt [B] w =
    Rt [B, B] w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ μwᴴ)
  unitL : μw * unitLeftW M xfer roots conj keep positive d hpc B ηw = 1
  unitR : μw * unitRightW M xfer roots conj keep positive d hpc B ηw = 1
  assoc : μw * mulLeftW M xfer roots conj keep positive d hpc B μw =
    μw * mulRightW M xfer roots conj keep positive d hpc B μw
  special : μw * μwᴴ = 1
  frob : μwᴴ * μw = mulLeftW M xfer roots conj keep positive d hpc B μw *
    comulRightW M xfer roots conj keep positive d hpc B μw
  norm : Matrix.trace (ηw * ηwᴴ) = Fintype.card (WL [B])

variable {ω B μw ηw}

/-- **The special dagger Frobenius algebra of the calculus at the cut, with its readings** (Lemma 15.72, Step 8):
`μ = L_e (1 ⊗ μ̲)`, `η = L_e (1 ⊗ η̲)`, the identities of the words as associator and unitors, `s = c = 1`, read in
signed coordinates with coherent splittings and one even coordinate of the empty word. -/
def cutFrobData (L : WordFrobLaws M xfer roots conj keep positive d lxfer hpc hper R B μw ηw e)
    (coh : SplitCoherent ω [B] [] (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)) (o : ω.S []) (ho : ∀ s, s = o)
    (hpar : ∀ i, ω.par [] i = 0) : SignedFrobData ω [B] [] where
  μ := COK e μw
  η := COK e ηw
  α := (CL e).idm [B, B, B]
  lu := (CL e).idm [B]
  ru := (CL e).idm [B]
  s := 1
  c := 1
  hc := by simp
  mμ := L.hμ
  mμH := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs L.hμ
  mη := L.hη
  mηH := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs L.hη
  mI := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]
  mα := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B, B, B]
  mαH := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs
    (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B, B, B])
  mlu := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]
  mru := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]
  mμI := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC L.hμ
    (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B])
  mIμ := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC
    (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]) L.hμ
  mIμH := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC
    (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B])
    (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs L.hμ)
  mηI := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC L.hη
    (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B])
  mIη := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC
    (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]) L.hη
  mμηI := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he
    (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC L.hη
      (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B])) L.hμ
  mμIη := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he
    (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC
      (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]) L.hη) L.hμ
  mμIμ := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he
    (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC
      (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]) L.hμ) L.hμ
  mμIαH := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he
    (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs
      (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B, B, B]))
    (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC L.hμ
      (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]))
  mηηH := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he
    (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs L.hη) L.hη
  unitL := by
    dsimp only [liftFrame, cutLiftCalc]
    erw [liftWordProd_cutOneKron_idm M xfer roots conj keep positive d lxfer hpc R he hc hC [B] ηw L.hgrη]
    erw [cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he
      (unitLeftW M xfer roots conj keep positive d hpc B ηw) μw, L.unitL]
    erw [cutOneKron_one M xfer roots conj keep positive d lxfer hpc R [B]]
    exact wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [B]
  unitR := by
    dsimp only [liftFrame, cutLiftCalc]
    erw [liftWordProd_idm_cutOneKron M xfer roots conj keep positive d lxfer hpc R he hc hC B ηw]
    erw [cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he
      (unitRightW M xfer roots conj keep positive d hpc B ηw) μw, L.unitR]
    erw [cutOneKron_one M xfer roots conj keep positive d lxfer hpc R [B]]
    exact wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [B]
  assoc := by
    dsimp only [liftFrame, cutLiftCalc]
    erw [liftWordProd_cutOneKron_idm M xfer roots conj keep positive d lxfer hpc R he hc hC [B] μw L.hgrμ,
      liftWordProd_idm_cutOneKron M xfer roots conj keep positive d lxfer hpc R he hc hC B μw]
    erw [cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he
      (mulLeftW M xfer roots conj keep positive d hpc B μw) μw,
      cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he
      (mulRightW M xfer roots conj keep positive d hpc B μw) μw]
    erw [cutOneKron_mul_idm M xfer roots conj keep positive d lxfer hpc R he, L.assoc]
  special := cutOneKron_special M xfer roots conj keep positive d lxfer hpc R he hs μw 1 (by rw [one_smul]; exact
      L.special)
  frob := by
    dsimp only [liftFrame, cutLiftCalc]
    erw [cutOneKron_adj M xfer roots conj keep positive d lxfer hpc R hs μw,
      wordLeft_adj M xfer roots conj keep positive d lxfer hpc R hs [B, B, B],
      liftWordProd_cutOneKron_idm M xfer roots conj keep positive d lxfer hpc R he hc hC [B] μw L.hgrμ,
      liftWordProd_idm_cutOneKron M xfer roots conj keep positive d lxfer hpc R he hc hC B μwᴴ]
    erw [cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he μw μwᴴ,
      cutOneKron_mul_idm M xfer roots conj keep positive d lxfer hpc R he
        (mulLeftW M xfer roots conj keep positive d hpc B μw),
      cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he
        (comulRightW M xfer roots conj keep positive d hpc B μw) (mulLeftW M xfer roots conj keep positive d hpc B μw),
      L.frob]
  norm := by
    show 1 * Matrix.trace (COK e ηw * (COK e ηw)ᴴ) = Matrix.trace (Lf [B] e)
    rw [one_mul, cutOneKron_adj M xfer roots conj keep positive d lxfer hpc R hs,
      cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he,
      trace_cutOneKron M xfer roots conj keep positive d lxfer hpc R, L.norm,
      ← cutOneKron_one M xfer roots conj keep positive d lxfer hpc R [B],
      trace_cutOneKron M xfer roots conj keep positive d lxfer hpc R, Matrix.trace_one]
  eT := Equiv.refl _
  eL := Equiv.refl _
  eR := Equiv.refl _
  coh := coh
  hα := (ω.id _).trans (Matrix.submatrix_id_id _).symm
  hlu := (ω.id _).trans (Matrix.submatrix_id_id _).symm
  hru := (ω.id _).trans (Matrix.submatrix_id_id _).symm
  i0 := o
  one_I := ho
  par_I := hpar

end Data

/-! ### The relations on the words from those of a code on the bundle -/

section CodeWords

variable (B : LO) (m : Matrix B.L (B.L × B.L) ℂ) (η : Matrix B.L Unit ℂ)

/-- The coordinates of the one-letter word `[B]`. -/
def wordEquiv1 : WL [B] ≃ B.L where
  toFun p := p.1
  invFun a := (a, PUnit.unit)
  left_inv p := rfl
  right_inv a := rfl

/-- The coordinates of the two-letter word `[B, B]`. -/
def wordEquiv2 : WL [B, B] ≃ B.L × B.L where
  toFun p := (p.1, p.2.1)
  invFun a := (a.1, a.2, PUnit.unit)
  left_inv p := rfl
  right_inv a := rfl

/-- The coordinates of the three-letter word `[B, B, B]`. -/
def wordEquiv3 : WL [B, B, B] ≃ B.L × (B.L × B.L) where
  toFun p := (p.1, p.2.1, p.2.2.1)
  invFun a := (a.1, a.2.1, a.2.2, PUnit.unit)
  left_inv p := rfl
  right_inv a := rfl

/-- **A product of a code on the words**, `m ⊗ 1_∅ : [B, B] → [B]`. -/
abbrev codeMulWord : Matrix (WL [B]) (WL [B, B]) ℂ :=
  (m ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix id (Equiv.prodAssoc B.L B.L (WL [])).symm

/-- **A unit of a code on the words**, `[] → [B]`. -/
abbrev codeUnitWord : Matrix (WL [B]) (WL []) ℂ :=
  singleCol M xfer roots conj keep positive d hpc B fun x => η x ()

theorem codeMulWord_eq : codeMulWord M xfer roots conj keep positive d hpc B m =
    m.submatrix (wordEquiv1 M xfer roots conj keep positive d hpc B) (wordEquiv2 M xfer roots conj keep positive d
        hpc B) := by
  ext ⟨a, u⟩ ⟨b, c, v⟩
  simp [wordEquiv1, wordEquiv2, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk,
    Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq, eq_iff_true_of_subsingleton, eq_comm]
  try rfl

theorem codeUnitWord_eq : codeUnitWord M xfer roots conj keep positive d hpc B η =
    η.submatrix (wordEquiv1 M xfer roots conj keep positive d hpc B) (fun _ => ()) := by
  ext ⟨a, u⟩ v
  simp [wordEquiv1, singleCol]
  try rfl

theorem unitLeftW_eq : unitLeftW M xfer roots conj keep positive d hpc B (codeUnitWord M xfer roots conj keep
    positive d hpc B η) =
    (insertLeftUnit η).submatrix (wordEquiv2 M xfer roots conj keep positive d hpc B)
      (wordEquiv1 M xfer roots conj keep positive d hpc B) := by
  ext ⟨a, b, u⟩ ⟨c, v⟩
  show η a () * (1 : Matrix (WL [B]) (WL [B]) ℂ) (b, u) (c, v) = η a () * (1 : Matrix B.L B.L ℂ) b c
  have : Subsingleton (WL []) := inferInstanceAs (Subsingleton Unit)
  simp [Matrix.one_apply, eq_iff_true_of_subsingleton]

theorem unitRightW_eq : unitRightW M xfer roots conj keep positive d hpc B (codeUnitWord M xfer roots conj keep
    positive d hpc B η) =
    (insertRightUnit η).submatrix (wordEquiv2 M xfer roots conj keep positive d hpc B)
      (wordEquiv1 M xfer roots conj keep positive d hpc B) := by
  ext ⟨a, b, u⟩ ⟨c, v⟩
  simp [unitRightW, pairOneKron, insertRightUnit, wordEquiv1, wordEquiv2, singleCol, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, eq_iff_true_of_subsingleton, eq_comm]
  try rfl

theorem mulLeftW_eq : mulLeftW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep positive d
    hpc B m) =
    (multiplyFirstPair m).submatrix (wordEquiv2 M xfer roots conj keep positive d hpc B)
      (wordEquiv3 M xfer roots conj keep positive d hpc B) := by
  ext ⟨a, b, u⟩ ⟨c, f, g, v⟩
  show m a (c, f) * (1 : Matrix (WL []) (WL []) ℂ) _ _ * (1 : Matrix (WL [B]) (WL [B]) ℂ) (b, u) (g, v) =
    m a (c, f) * (1 : Matrix B.L B.L ℂ) b g
  have : Subsingleton (WL []) := inferInstanceAs (Subsingleton Unit)
  simp [Matrix.one_apply, eq_iff_true_of_subsingleton]

theorem mulRightW_eq : mulRightW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep positive
    d hpc B m) =
    ((1 : Matrix B.L B.L ℂ) ⊗ₖ m).submatrix (wordEquiv2 M xfer roots conj keep positive d hpc B)
      (wordEquiv3 M xfer roots conj keep positive d hpc B) := by
  ext ⟨a, b, u⟩ ⟨c, f, g, v⟩
  simp [mulRightW, pairOneKron, wordEquiv2, wordEquiv3, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk,
    Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq, eq_iff_true_of_subsingleton, eq_comm]
  try rfl

theorem comulRightW_eq : comulRightW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep
    positive d hpc B m) =
    ((1 : Matrix B.L B.L ℂ) ⊗ₖ m)ᴴ.submatrix (wordEquiv3 M xfer roots conj keep positive d hpc B)
      (wordEquiv2 M xfer roots conj keep positive d hpc B) := by
  ext ⟨a, b, f, u⟩ ⟨c, g, v⟩
  simp [comulRightW, pairOneKron, wordEquiv2, wordEquiv3, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply,
        Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, eq_iff_true_of_subsingleton, eq_comm]
  try rfl

variable {m η}

theorem codeWord_unitL (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    codeMulWord M xfer roots conj keep positive d hpc B m *
      unitLeftW M xfer roots conj keep positive d hpc B (codeUnitWord M xfer roots conj keep positive d hpc B η) = 1
          := by
  rw [codeMulWord_eq, unitLeftW_eq, Matrix.submatrix_mul_equiv, laws.leftUnit, Matrix.submatrix_one_equiv]

theorem codeWord_unitR (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    codeMulWord M xfer roots conj keep positive d hpc B m *
      unitRightW M xfer roots conj keep positive d hpc B (codeUnitWord M xfer roots conj keep positive d hpc B η) = 1
          := by
  rw [codeMulWord_eq, unitRightW_eq, Matrix.submatrix_mul_equiv, laws.rightUnit, Matrix.submatrix_one_equiv]

theorem codeWord_assoc (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    codeMulWord M xfer roots conj keep positive d hpc B m *
        mulLeftW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep positive d hpc B m) =
      codeMulWord M xfer roots conj keep positive d hpc B m *
        mulRightW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep positive d hpc B m) := by
  rw [mulLeftW_eq, mulRightW_eq, codeMulWord_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, laws.assoc]

theorem codeWord_special (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    codeMulWord M xfer roots conj keep positive d hpc B m * (codeMulWord M xfer roots conj keep positive d hpc B m)ᴴ
        = 1 := by
  rw [codeMulWord_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, laws.special,
    Matrix.submatrix_one_equiv]

theorem codeWord_frob (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    (codeMulWord M xfer roots conj keep positive d hpc B m)ᴴ * codeMulWord M xfer roots conj keep positive d hpc B m =
      mulLeftW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep positive d hpc B m) *
        comulRightW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep positive d hpc B m)
            := by
  rw [mulLeftW_eq, comulRightW_eq, codeMulWord_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, laws.frobenius]

theorem codeWord_norm (hn : (ηᴴ * η) () () = Fintype.card B.L) :
    Matrix.trace (codeUnitWord M xfer roots conj keep positive d hpc B η *
      (codeUnitWord M xfer roots conj keep positive d hpc B η)ᴴ) = Fintype.card (WL [B]) := by
  rw [Matrix.trace_mul_comm, codeUnitWord_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Fintype.card_congr (wordEquiv1 M xfer roots conj keep positive d hpc B), ← hn]
  simp [Matrix.trace]

end CodeWords

end SymPlGH.Paper.Section15Steps
