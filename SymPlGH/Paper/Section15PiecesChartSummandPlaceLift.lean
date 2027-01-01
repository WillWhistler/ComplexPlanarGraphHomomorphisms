module

public import SymPlGH.Paper.Section15PiecesChartSummandPlaceIdeal
public import SymPlGH.Paper.Section15ZeroAlgSummandLift
public import SymPlGH.Evaluation.Odd.Codes.FrameChainPinImages
public import SymPlGH.Evaluation.Odd.Fine.FrameCentralUnits
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard

/-!
# The part of the bundle at a place is a map of the lifts: the coarse labels acting on `𝔄̲` (Lemma 15.72, Step 8)

The part `Θ′_c` of `𝒩 ⊗ 𝔄̲` at the place `c = (l, r)` is the left action of `𝒪` on the bundle with the numbers of
`c` at its label legs ((11d), Lemma 13.numbered-identities): the opened projection, at the frame point of `r`, of the
action of the coarse code of the columns on `𝔄̲`, times that, at the frame point of `l`, of the coarse code of the
rows. The coarse label `e_a` of the rows acts on `𝔄̲` by `l(Σ_b e_(a,b))`, the label `e_b` of the columns by
`l(Σ_a e_(a,b))`.

* `coarseLabelFun`, `coarseLabelAct`: the action of the coarse code of the sort `b` on `𝔄̲`;
* `CoarseLabelActLaws`: it is a natural dagger action, natural for the passage of every code of the family through
  `𝔄̲`, and for the passage of every lift through `𝔄̲` with the passage of the coarse code through that lift;
* `CoarseLabelActRealisable`: it is realisable from the coarse code beside `𝔄̲`, up to a nonzero scalar;
* `slotFrameNumber`: the frame point of a slot of the opening;
* `ZeroAlgThetaOpened`, `zeroAlgThetaOpened_holds`: `Θ′_c` is the product of the two opened projections
  (`chain_compSlotImage`, `placeRight_eq_z`: the realised place projection is the product of the slot readers at the
  frame points);
* `openedProj_bundle_isLiftMap`: the opened projection of a natural, realisable dagger action on `𝔄̲` is a map of the
  lifts; `isLiftMap_bundle_mul`: products of maps of the lifts are maps of the lifts;
* `zeroAlgTheta_isLiftMap`: **the parts `Θ′_c` are maps of the lifts**.

Paper: Lemma 15.72 (Step 8); Lemma 15.59 (11d); Lemma 15.58 (11c); Lemma 15.67; Lemma 13.19.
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
open SymPlGH.Even.Record (PassReaderNatural)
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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-- **The coarse label `e_h` of the sort `b`, as a function on the pairs of coarse classes**: `Σ_b' e_(h,b')` for the
rows, `Σ_a e_(a,h)` for the columns. -/
def coarseLabelFun : (b : Bool) → ((Fp).code (Sum.inl b)).H → ((shoreFamily M).Tup bundleSort → ℂ)
  | false, a => ∑ b', bundlePoint (F := shoreFamily M) a b'
  | true, b' => ∑ a, bundlePoint (F := shoreFamily M) a b'

/-- **The action of the coarse code of the sort `b` on `𝔄̲`**: the label `e_h` acts by the left action of
`coarseLabelFun b h`. -/
def coarseLabelAct (b : Bool) : Matrix (BA).L (((Fp).code (Sum.inl b)).H × (BA).L) ℂ :=
  Matrix.of fun y p => (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b p.1) y p.2

/-- **The coarse labels act naturally on `𝔄̲`** ((11a), (11c), Lemma 15.57): the action of the coarse code of the
sort `b` is a dagger action of the code, natural for the passage of every code of the family through `𝔄̲` (with line
the passage of that code through the coarse code), and natural for the passage `R̲_{Z,𝔄}` of every lift `Z` through
`𝔄̲` (with line the inverse passage of the coarse code through `Z̲`). -/
def CoarseLabelActLaws (b : Bool) : Prop :=
  ((Fp).code (Sum.inl b)).PlaceAction (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b) ∧
    (∀ t, PassReaderNatural
      ((bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA)).pass t)
      ((Fp).T t (Sum.inl b)) (placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b))) ∧
    ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
      PassReaderNatural (bundleCross M xfer roots conj keep positive d Z (BA))
        ((bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z).pass (Sum.inl b))ᴴ
        (placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b))

/-- **The coarse labels act realisably on `𝔄̲`** (Lemma 15.58 (11c), Lemma 15.46): up to a nonzero scalar, the
action of the coarse code of the sort `b` is realisable from the code beside the normalized chart of `𝔄̲`. -/
def CoarseLabelActRealisable (b : Bool) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ((codeWC M xfer roots conj keep positive d lxfer hpc hper (Sum.inl b)).tensor
    (bundleWC M (BA))).Realisable (bundleWC M (BA)) (c • coarseLabelAct M xfer roots conj keep positive d lxfer hpc b)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The frame point of a slot of the opening of the sort `b`**: the point of the coarse code placed there by the
chain of the coarse numbering into `𝒩`. -/
def slotFrameNumber (O : OuterOpening (shoreFamily M)) (j : Fin (O.n + 2)) {b : Bool} (hb : O.sort j = b) :
    Cs.X (Sum.inl b) :=
  hb ▸ Codes.FrameChain.slotFramePoint (shoreFamily M) (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
    (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O j

/-- **The part at a place is the product of two opened projections of the coarse labels** ((11d)): `Θ′_c` is the
opened projection of the action of the columns at the frame point of `r` times that of the rows at the frame point of
`l`. -/
def ZeroAlgThetaOpened (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) (hl : O.sort l = false)
    (hr : O.sort r = true) : Prop :=
  zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r =
    R.openedProj (Sum.inl true) (coarseLabelAct M xfer roots conj keep positive d lxfer hpc true)
        (slotFrameNumber M xfer roots conj keep positive d lxfer hpc O r hr) *
      R.openedProj (Sum.inl false) (coarseLabelAct M xfer roots conj keep positive d lxfer hpc false)
        (slotFrameNumber M xfer roots conj keep positive d lxfer hpc O l hl)

/-! ### The opened projection of a natural realisable action on `𝔄̲` is a map of the lifts -/

set_option maxHeartbeats 1600000 in
/-- **The opened projection of a natural, realisable dagger action of a code of the family on `𝔄̲` is a map of the
lifts** (Lemma 15.72(ii), Lemma 13.restriction): realisable, commuting with the two actions of `𝒩`, and passed by the
lift of every object of grade zero. -/
theorem openedProj_bundle_isLiftMap (s : Bool ⊕ PartCIndex) {act : Matrix (BA).L (((Fp).code s).H × (BA).L) ℂ}
    (hρP : ((Fp).code s).PlaceAction act)
    (nat : ∀ t, PassReaderNatural
      ((bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA)).pass t)
      ((Fp).T t s) (placeSlice act))
    (hcross : ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
      PassReaderNatural (bundleCross M xfer roots conj keep positive d Z (BA))
        ((bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z).pass s)ᴴ (placeSlice act))
    (hρ : ∃ c : ℂ, c ≠ 0 ∧ ((codeWC M xfer roots conj keep positive d lxfer hpc hper s).tensor
      (bundleWC M (BA))).Realisable (bundleWC M (BA)) (c • act))
    (x : Cs.X s) :
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (R.openedProj s act x) := by
  set V := bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA) with hV
  refine ⟨Or.inr (openedProj_liftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA)) (bundleWC_wire M (BA))
      (framePass_bundle_realisable M xfer roots conj keep positive d lxfer hpc hper (BA) Cs) s hρP nat hρ x),
    fun z => ((SymPlGH.Paper.Section15.labelProjections_of R hρP V nat).2.2.2.1 x z).symm, fun z => ?_, fun Z => ?_⟩
  · have hT := R.openedProj_natural hρP V nat x
    have hA : ∀ a, R.openedProj s act x * basisRightAct (frobRegAlg R).mul (R.carrierPass V) a =
        basisRightAct (frobRegAlg R).mul (R.carrierPass V) a * R.openedProj s act x := by
      intro a
      rw [← rightActM_single (frobRegAlg R).mul (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
        (fun y' v x y'' y => R.carrierPass_mul V y' v x y y'') a]
      exact comm_rightActM_single _ _ _ hT a
    have e : liftRight M xfer roots conj keep positive d lxfer hpc R (BA) z =
        ∑ a, z a • basisRightAct (frobRegAlg R).mul (R.carrierPass V) a := by
      unfold liftRight
      rw [numberedRightAct_eq_carrierConj R V z]
      rw [rightMulR_eq_sum_basis]
      have hk : ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ ∑ a, z a • basisRightMul (frobRegAlg R).mul a) =
          ∑ a, z a • ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ basisRightMul (frobRegAlg R).mul a) := by
        ext p q
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hk]
      simp only [basisRightAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hA]
  · set ρ := bundleCross M xfer roots conj keep positive d Z (BA) with hρdef
    set Uc := bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z with hUc
    have hk := liftStrandPass_mul_afterCarrier_openedProj R Uc s _ ρ (hcross Z) x
    have hu := liftStrandPass_unitary (k := k) ρ (Corner.bundleCross_unitary M xfer roots conj keep positive d Z (BA) lxfer).1
      (Corner.bundleCross_unitary M xfer roots conj keep positive d Z (BA) lxfer).2
    have hLP : liftPass M xfer roots conj keep positive d hpc (k := k) (BA) Z = (liftStrandPass (k := k) ρ)ᴴ := by
      have hρ' : ρ = (bundleCross M xfer roots conj keep positive d (BA) Z)ᴴ :=
        Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z (BA) lxfer
      unfold liftPass liftStrandPass
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hρ',
        Matrix.conjTranspose_conjTranspose]
    have hA : carriedPast M xfer roots conj keep positive d lxfer hpc R Uc (R.openedProj s act x) =
        afterCarrier (R.carrierPass Uc) (R.openedProj s act x) := rfl
    rw [hLP, hA]
    set L := liftStrandPass (k := k) ρ
    set A := afterCarrier (R.carrierPass Uc) (R.openedProj s act x)
    set G := R.openedProj s act x ⊗ₖ (1 : Matrix Z.L Z.L ℂ)
    have k' : L * A = G * L := hk
    calc Lᴴ * G = Lᴴ * G * (L * Lᴴ) := by rw [hu.2, Matrix.mul_one]
      _ = Lᴴ * (L * A) * Lᴴ := by rw [k']; simp only [Matrix.mul_assoc]
      _ = A * Lᴴ := by rw [← Matrix.mul_assoc, hu.1, Matrix.one_mul]

set_option maxHeartbeats 1600000 in
/-- **The product of two maps of the lift of `𝔄̲` is a map of the lifts.** -/
theorem isLiftMap_bundle_mul {P Q : Matrix (Fin k × (BA).L) (Fin k × (BA).L) ℂ}
    (hP : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) P)
    (hQ : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) Q) :
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (P * Q) := by
  obtain ⟨hPr, hPl, hPR, hPp⟩ := hP
  obtain ⟨hQr, hQl, hQR, hQp⟩ := hQ
  refine ⟨?_, fun z => ?_, fun z => ?_, fun Z => ?_⟩
  · rcases hPr with h0 | hPr
    · exact Or.inl (by rw [h0, Matrix.zero_mul])
    rcases hQr with h0 | hQr
    · exact Or.inl (by rw [h0, Matrix.mul_zero])
    exact Or.inr (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hPr hQr)
  · rw [Matrix.mul_assoc, hQl, ← Matrix.mul_assoc, hPl, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hQR, ← Matrix.mul_assoc, hPR, Matrix.mul_assoc]
  · have e : (P * Q) ⊗ₖ (1 : Matrix Z.L Z.L ℂ) = (P ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * (Q ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [e, ← Matrix.mul_assoc, hPp, Matrix.mul_assoc, hQp, ← Matrix.mul_assoc, carriedPast_mul]

set_option maxHeartbeats 1600000 in
/-- **`hΘ`: the parts `Θ′_c` of `𝒩 ⊗ 𝔄̲` are maps of the lifts** (Lemma 15.72, Step 8; (11d)), from the natural,
realisable actions of the two coarse codes on `𝔄̲` and the reading of `Θ′_c` as the product of their opened
projections at the frame points of `l` and `r`. -/
theorem zeroAlgTheta_isLiftMap_of (hAf : CoarseLabelActLaws M xfer roots conj keep positive d lxfer hpc false)
    (hAt : CoarseLabelActLaws M xfer roots conj keep positive d lxfer hpc true)
    (hBf : CoarseLabelActRealisable M xfer roots conj keep positive d lxfer hpc hper false)
    (hBt : CoarseLabelActRealisable M xfer roots conj keep positive d lxfer hpc hper true)
    (O : OuterOpening (shoreFamily M))
    (hC : ∀ l r (hl : O.sort l = false) (hr : O.sort r = true),
      ZeroAlgThetaOpened M xfer roots conj keep positive d lxfer hpc R O l r hl hr) :
    ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA)
        (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r) := by
  intro l r hl hr
  rw [hC l r hl hr]
  exact isLiftMap_bundle_mul M xfer roots conj keep positive d lxfer hpc hper R
    (openedProj_bundle_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R (Sum.inl true) hAt.1 hAt.2.1
      hAt.2.2 hBt _)
    (openedProj_bundle_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R (Sum.inl false) hAf.1 hAf.2.1
      hAf.2.2 hBf _)

/-! ### The part at a place read as the product of two opened projections -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dc" => Codes.FrameChain.frameChainOf (shoreFamily M)
  (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
  (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O R

set_option maxHeartbeats 1600000 in
/-- **The chain of the coarse numbering carries the slot image of a label at a slot to the image of the label at the
frame point of the slot** (Lemmas 15.17, 13.19). -/
theorem chain_compSlotImage (O : OuterOpening (shoreFamily M)) (j : Fin (O.n + 2)) {s : Bool} (hs : O.sort j = s)
    (x : (shoreFamily M).X s) :
    (Dc).K * (shoreFamily M).compSlotImage O.sort O.res ⟨s, x⟩ j =
      Matrix.of fun i (_ : Unit) =>
        R.placeImage (Sum.inl s) (slotFrameNumber M xfer roots conj keep positive d lxfer hpc O j hs) x i := by
  subst hs
  rw [SymPlGH.Evaluation.Odd.Fine.compSlotImage_literal]
  have hcol : ((shoreFamily M).slotColumn O.sort j (O.sort j)).submatrix id (fun _ : Unit => x) =
      Codes.FrameChain.pinCol (shoreFamily M) O j x := by
    ext t u
    simp only [Matrix.submatrix_apply, id, slotColumn, Codes.FrameChain.pinCol, slotPoint, Matrix.of_apply,
      Sigma.mk.inj_iff, heq_eq_eq, true_and]
  rw [hcol, Codes.FrameChain.frameChainOf_pinCol (shoreFamily M)
    (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
    (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O []
    (fun _ h => absurd h (List.not_mem_nil)) R j x,
    Codes.FrameChain.jw_gmat_eq_copyImage]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The realised place projection is the product of the slot readers at the frame points** (Lemma 13.19):
`R′_(a,b) = z_(b, r) z_(a, l)`. -/
theorem placeRight_eq_z (O : OuterOpening (shoreFamily M)) {l r : Fin (O.n + 2)} (hl : O.sort l = false)
    (hr : O.sort r = true) (a : (shoreFamily M).X false) (b : (shoreFamily M).X true) :
    placeRight M xfer roots conj keep positive d lxfer hpc R O l r a b =
      R.z (Sum.inl true) b (slotFrameNumber M xfer roots conj keep positive d lxfer hpc O r hr) *
        R.z (Sum.inl false) a (slotFrameNumber M xfer roots conj keep positive d lxfer hpc O l hl) := by
  have laws := O.res.specialDaggerFrobenius
  have hS : ∀ (c : (shoreFamily M).Pt) (i : Fin (O.n + 2)), O.res.slotRight c i =
      frobRight ((shoreFamily M).compMulOf O.sort O.res.ι) ((shoreFamily M).compSlotImage O.sort O.res c i) :=
    fun c i => (frobRight_eq_mul_insertRightUnit _ _).symm
  have hη : frobRight ((shoreFamily M).compMulOf O.sort O.res.ι)
      ((shoreFamily M).compSlotImage O.sort O.res ⟨false, a⟩ l) * O.res.unitCol =
        (shoreFamily M).compSlotImage O.sort O.res ⟨false, a⟩ l := by
    rw [← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction ((shoreFamily M).compMulOf O.sort O.res.ι)
      O.res.unitCol = 1 from laws.leftUnit, Matrix.one_mul]
  unfold placeRight
  rw [Matrix.mul_assoc, hS, hS, hη, ← leftAction_mul_eq_frobRight_mul]
  have hK := Codes.FrameChain.chainK_mul (shoreFamily M)
    (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
    (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O
    (Codes.FrameChain.newWord _ _ _ Cs) (Codes.FrameChain.places _ _ _ Cs O) (Codes.FrameChain.places_get _ _ _ Cs O)
    (Codes.FrameChain.newWord_disjoint _ _ _ Cs O) R
    ((shoreFamily M).compSlotImage O.sort O.res ⟨false, a⟩ l) ((shoreFamily M).compSlotImage O.sort O.res ⟨true, b⟩ r)
  have hK' : (Dc).K * (frobeniusLeftAction ((shoreFamily M).compMulOf O.sort O.res.ι)
      ((shoreFamily M).compSlotImage O.sort O.res ⟨false, a⟩ l) *
        (shoreFamily M).compSlotImage O.sort O.res ⟨true, b⟩ r) =
      frobeniusLeftAction (Cs.compMul R.ι) ((Dc).K * (shoreFamily M).compSlotImage O.sort O.res ⟨false, a⟩ l) *
        ((Dc).K * (shoreFamily M).compSlotImage O.sort O.res ⟨true, b⟩ r) := hK
  rw [hK', frobRight_mul R.frobenius, chain_compSlotImage M xfer roots conj keep positive d lxfer hpc R O l hl,
    chain_compSlotImage M xfer roots conj keep positive d lxfer hpc R O r hr, ← R.rightMulM_placeImage,
    ← R.rightMulM_placeImage]
  rfl

theorem placeSlice_coarseLabelAct (b : Bool) (h : ((Fp).code (Sum.inl b)).H) :
    placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b) h =
      (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h) := by
  ext y y'
  simp only [placeSlice, coarseLabelAct, Matrix.submatrix_apply, Matrix.of_apply, id]

set_option maxHeartbeats 1600000 in
/-- The left actions of a coarse label of the columns and of the rows multiply to that of the pair. -/
theorem coarseLabel_mul (a : (shoreFamily M).X false) (b : (shoreFamily M).X true) :
    (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc true b) *
        (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc false a) =
      (BA).base.Λ.bim.l (bundlePoint (F := shoreFamily M) a b) := by
  have hM := shoreFamily_mixedLiteral M
  simp only [coarseLabelFun, coarse_bim_l_sum, Finset.sum_mul, Finset.mul_sum, bundleAct_mul _ hM, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 3200000 in
/-- **(C): the part at a place is the product of the two opened projections of the coarse labels** ((11d)). -/
theorem zeroAlgThetaOpened_holds (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) (hl : O.sort l = false)
    (hr : O.sort r = true) : ZeroAlgThetaOpened M xfer roots conj keep positive d lxfer hpc R O l r hl hr := by
  unfold ZeroAlgThetaOpened FrobCodeFamily.Coords.FrameResolution.openedProj
  rw [zeroAlgTheta_eq_sum, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_kronecker_mul, placeSlice_coarseLabelAct, placeSlice_coarseLabelAct, coarseLabel_mul,
    R.z_conjTranspose_copy (s := Sum.inl true) (FrobCode.copy_isCopy _),
    R.z_conjTranspose_copy (s := Sum.inl false) (FrobCode.copy_isCopy _),
    placeRight_eq_z M xfer roots conj keep positive d lxfer hpc R O hl hr]
  rfl

set_option maxHeartbeats 1600000 in
/-- **`hΘ`: the parts `Θ′_c` of `𝒩 ⊗ 𝔄̲` are maps of the lifts** (Lemma 15.72, Step 8; (11d)), from the natural,
realisable actions of the two coarse codes on `𝔄̲`. -/
theorem zeroAlgTheta_isLiftMap (hAf : CoarseLabelActLaws M xfer roots conj keep positive d lxfer hpc false)
    (hAt : CoarseLabelActLaws M xfer roots conj keep positive d lxfer hpc true)
    (hBf : CoarseLabelActRealisable M xfer roots conj keep positive d lxfer hpc hper false)
    (hBt : CoarseLabelActRealisable M xfer roots conj keep positive d lxfer hpc hper true)
    (O : OuterOpening (shoreFamily M)) :
    ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA)
        (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r) :=
  zeroAlgTheta_isLiftMap_of M xfer roots conj keep positive d lxfer hpc hper R hAf hAt hBf hBt O
    (zeroAlgThetaOpened_holds M xfer roots conj keep positive d lxfer hpc R O)

end SymPlGH.Paper.Section15Steps
