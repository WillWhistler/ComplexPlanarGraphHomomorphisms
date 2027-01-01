module

public import SymPlGH.Paper.Section15PiecesLiftCross

/-!
# Maps of the bundles out of the empty word

A map from the empty word to a word of bundles is a column `T` of the coordinates of the word.

* `carrierHom_nil_of_blocks`: **`T` is a map of the carriers of the joint family from the empty word** when every
  block of every code passage of the target carries `T` to `δ_{a b} T` (the passage of the empty word is the
  coordinate exchange).
* `passageBlock_mulVec_of_passes`: a vector `v` with `P (y ⊗ v) = v ⊗ y` for every `y` is carried by every block
  `P_{a b}` to `δ_{a b} v`.
* `singleCol v`: a vector of a bundle `B` as a column from the empty word to the one-letter word `[B]`;
  `carrierHom_nil_singleCol`: it is a map of the carriers when the blocks of `B̲` carry `v` to `δ_{a b} v`.
* `bundleUnitVecL B fl = f̲ u_∅(𝟙)`: the unit of a bundle, for the lift `f̲` of a map of `𝔉₀` from the unit object;
  `bundleUnitVecL_blocks`: **every code passes it** (Lemmas 15.57, 15.58);
  `carrierHom_nil_bundleUnitVecL`: its column is a map of the carriers from the empty word.
* `emptyWord_realisable_bundleUnitVecL`, `wordWC_nil_realisable_bundleUnitVecL`: **it is realisable from the empty word**
  up to a nonzero factor, at the normalized chart of the bundle and at the one-letter word as a wire.

Paper: Lemmas 15.57, 15.58 and 15.67.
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
  SymPlGH.Evaluation.Odd.Codes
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
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

section EmptyWord

/-- **A column out of the empty word is a map of the carriers** when every block of every code passage of the target
carries it to `δ_{a b}` times itself. -/
theorem carrierHom_nil_of_blocks {Y : Type} [Fintype Y] [DecidableEq Y]
    {V : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Carrier Y} {T : Matrix Y (WL []) ℂ}
    (h : ∀ s a b, passageBlock (V.pass s) a b * T = if a = b then T else 0) :
    FrobCodeFamily.Carrier.Hom (WC []) V T := by
  intro s a b
  rw [h s a b, liftWordCarrier_nil_block]
  split_ifs <;> simp

/-- **A vector passed by a passage is carried by its blocks to `δ_{a b}` times itself.** -/
theorem passageBlock_mulVec_of_passes {Y L : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L]
    (P : Matrix (Y × L) (L × Y) ℂ) (v : Y → ℂ) (hP : ∀ y : L → ℂ, P *ᵥ (fun q => y q.1 * v q.2) = fun q => v q.1 * y q.2)
    (a b : L) : passageBlock P a b *ᵥ v = if a = b then v else 0 := by
  funext i
  have e := congrFun (hP (Pi.single b 1)) (i, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Matrix.mulVec, dotProduct, passageBlock]
  rw [e]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- **A vector of a bundle as a column** from the empty word to the one-letter word. -/
def singleCol (B : LO) (v : B.L → ℂ) : Matrix (WL [B]) (WL []) ℂ := Matrix.of fun p _ => v p.1

/-- **The column of a vector passed by every code is a map of the carriers from the empty word.** -/
theorem carrierHom_nil_singleCol (B : LO) (v : B.L → ℂ)
    (hv : ∀ s a b, passageBlock ((BC B).pass s) a b *ᵥ v = if a = b then v else 0) :
    FrobCodeFamily.Carrier.Hom (WC []) (WC [B]) (singleCol M xfer roots conj keep positive d hpc B v) := by
  refine carrierHom_nil_of_blocks M xfer roots conj keep positive d lxfer hpc fun s a b => ?_
  have e := hv s a b
  rw [show WC [B] = (BC B).tensor (WC []) from rfl, FrobCodeFamily.Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage]
  ext ⟨x, u⟩ w
  have ex := congrFun e x
  simp only [Matrix.mulVec, dotProduct] at ex
  simp only [Matrix.mul_apply, singleCol, Matrix.of_apply, sum_wordL_cons, sum_wordL_nil, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, liftWordCarrier_nil_block]
  generalize passageBlock ((BC B).pass s) = Pb at ex ⊢
  have hin : ∀ x1 : B.L × WL [], (∑ x_2, Pb x_2 b x x1.1 *
      (if a = x_2 then (1 : Matrix (WL []) (WL []) ℂ) else 0) u x1.2) * v x1.1 = Pb a b x x1.1 * v x1.1 := by
    intro x1
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp), ite_eq_left_iff.mpr (fun h => absurd rfl h),
      show x1.2 = u from rfl, Matrix.one_apply_eq, mul_one]
  refine (Finset.sum_congr rfl fun x1 _ => hin x1).trans ?_
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun x1 _ => sum_wordL_nil M xfer roots conj keep positive d hpc
    (fun y : WL [] => Pb a b x (x1, y).1 * v (x1, y).1)).trans (ex.trans ?_)
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- **The unit of a bundle** `f̲ u_∅(𝟙)`, for the lift `f̲` of a map of `𝔉₀` from the unit object. -/
def bundleUnitVecL (B : LO) (fl : Matrix B.L (U0).L ℂ) : B.L → ℂ :=
  (fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1

/-- **Every code passes the unit of the unit object** `e = u_∅(𝟙)`: the coarse codes, since `u_∅` is a map of
carriers from `𝒪` and the codes pass the unit of the tuples; the bundles, since `e` passes every bundle and the
passages are inverse to one another (Lemmas 15.57, 15.58). -/
theorem unitVec_blocks (s : Bool ⊕ PartCIndex) (a b : ((jointFamily lxfer (partCFamily M xfer roots conj keep
    positive d hpc)).code s).H) :
    passageBlock ((BC U0).pass s) a b *ᵥ ((unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) =
      if a = b then (unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ (fun _ => 1) else 0 := by
  rcases s with r | t
  · have h := unitLift_hom M xfer roots conj keep positive d hpc lxfer r a b
    have h1 := tupCarrier_block_ones (shoreFamily M) bundleSort r a b
    change passageBlock (((bundleCodeCarrier M xfer roots conj keep positive d U0)).pass r) a b *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
    erw [h1]
    split_ifs <;> simp
  · refine passageBlock_mulVec_of_passes _ _ (fun y => ?_) a b
    have hu := unitBundle_cross_unit M xfer roots conj keep positive d hpc lxfer
      (partCFamily M xfer roots conj keep positive d hpc t).B y
    have hinv := Corner.bundleCross_inverse M xfer roots conj keep positive d U0
      (partCFamily M xfer roots conj keep positive d hpc t).B lxfer
    change bundleCross M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc t).B U0 *ᵥ _ = _
    have h2 := congrArg (fun w => bundleCross M xfer roots conj keep positive d
      (partCFamily M xfer roots conj keep positive d hpc t).B U0 *ᵥ w) hu
    simp only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h2
    exact h2.symm

/-- **Every code passes the unit of a bundle.** -/
theorem bundleUnitVecL_blocks (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u)
    (fl : Matrix B.L (U0).L ℂ) (hfl : IsLiftOf (U0).base B.base u fl) (s : Bool ⊕ PartCIndex)
    (a b : ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code s).H) :
    passageBlock ((BC B).pass s) a b *ᵥ bundleUnitVecL M xfer roots conj keep positive d hpc B fl =
      if a = b then bundleUnitVecL M xfer roots conj keep positive d hpc B fl else 0 := by
  have hom := bundleJointCarrier_hom lxfer (partCFamily M xfer roots conj keep positive d hpc) hu fl hfl s a b
  unfold bundleUnitVecL
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hom, ← Matrix.mulVec_mulVec,
    unitVec_blocks M xfer roots conj keep positive d lxfer hpc s a b]
  split_ifs <;> simp

/-- **The column of the unit of a bundle is a map of the carriers from the empty word.** -/
theorem carrierHom_nil_bundleUnitVecL (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u)
    (fl : Matrix B.L (U0).L ℂ) (hfl : IsLiftOf (U0).base B.base u fl) :
    FrobCodeFamily.Carrier.Hom (WC []) (WC [B])
      (singleCol M xfer roots conj keep positive d hpc B (bundleUnitVecL M xfer roots conj keep positive d hpc B fl)) :=
  carrierHom_nil_singleCol M xfer roots conj keep positive d lxfer hpc B _
    (bundleUnitVecL_blocks M xfer roots conj keep positive d lxfer hpc B hu fl hfl)

include lxfer in
/-- **The unit of a bundle is realisable from the empty word**, at the normalized chart, up to a nonzero factor
(Lemmas 15.58 and 15.67): the unit of `𝒪` read through the realisation of `f̲ u_∅`. -/
theorem bundleUnit_mem_emptyChart (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u)
    (fl : Matrix B.L (U0).L ℂ) (hfl : IsLiftOf (U0).base B.base u fl) :
    ∃ a : ℂ, a ≠ 0 ∧ a • ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *
        Matrix.of fun _ (_ : Unit) => (1 : ℂ)) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (bundleAmb M (wordLen B.X.word)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (bundleAmb M (wordLen B.X.word)))
      (SymPlGH.Record.Direct.emptyChart q) (bundleChartA M B) := by
  have hs := sqrtNu_ne M B
  set s : ℂ := ((Real.sqrt (bundleNu M B) : ℝ) : ℂ) with hsdef
  refine ⟨s, hs, ?_⟩
  have hU := bundleUnit_realisable M xfer roots conj keep positive d hpc lxfer B hu fl hfl
  have hO := unitRealisable_kinds M xfer roots bundleSort
  have hL := legString_wire (M := M) C positive []
  have hc2 := (hO.tensor hL).comp hU
  have hb := hc2.bank (emptyPair_fits M) (bundleAmb_fits M (wordLen B.X.word))
  have hrc := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts hb rfl rfl
    (u' := shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (v' := shores (bundleAmb M (wordLen B.X.word)))
    (p' := currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (q' := currents (bundleAmb M (wordLen B.X.word)))
    rfl rfl rfl rfl (Equiv.prodPUnit Unit).symm (Equiv.refl _)
    (A' := SymPlGH.Record.Direct.emptyChart q) (B' := bundleAmbChart M (wordLen B.X.word))
    (by
      ext z u
      simp [WordChart.chartOn, WordChart.tensor, emptyWord, KindCharts.legString, SymPlGH.Record.Direct.emptyChart])
    rfl
  have hE : SymPlGH.Record.Direct.emptyChart q = SymPlGH.Record.Direct.emptyChart q * (1 : Matrix Unit Unit ℂ) :=
    (Matrix.mul_one _).symm
  rw [hE]
  apply bank_of_sandwich
  convert hrc using 1
  rw [Matrix.conjTranspose_one, Matrix.mul_one]
  have key : (((realUnitPow M bundleSort pc 0)ᴴ : Matrix ((shoreFamily M).Tup bundleSort)
      ((shoreFamily M).Tup bundleSort × strType q []) ℂ) * (Matrix.of (fun z (_ : Unit) => (shoreFamily M).frameUnit bundleSort z) ⊗ₖ
      (1 : Matrix (strType q []) (strType q []) ℂ))).submatrix id (Equiv.prodPUnit Unit).symm =
      Matrix.of fun _ _ => (1 : ℂ) := by
    ext g u
    simp [realUnitPow, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      CodeFamily.frameUnit]
    rfl
  have e1 : (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
      (fl * unitBundleLift M xfer roots conj keep positive d hpc) * ((realUnitPow M bundleSort pc 0)ᴴ :
        Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort × strType q []) ℂ) *
      (Matrix.of (fun z (_ : Unit) => (shoreFamily M).frameUnit bundleSort z) ⊗ₖ
        (1 : Matrix (strType q []) (strType q []) ℂ))).submatrix (Equiv.refl _) (Equiv.prodPUnit Unit).symm =
      bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
        ((fl * unitBundleLift M xfer roots conj keep positive d hpc) * Matrix.of fun _ _ => (1 : ℂ)) := by
    rw [← key]
    simp only [Equiv.coe_refl, Matrix.mul_assoc]
    rfl
  refine Eq.trans ?_ e1.symm
  unfold bundleNormReal
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← hsdef]
  field_simp
  exact one_smul _ _

include lxfer in
/-- **The column of the unit of a bundle is realisable from the empty word**, up to a nonzero factor, at the
one-letter word as a wire. -/
theorem wordWC_nil_realisable_bundleUnitVecL (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u)
    (fl : Matrix B.L (U0).L ℂ) (hfl : IsLiftOf (U0).base B.base u fl) :
    ∃ a : ℂ, a ≠ 0 ∧ (wordWC M xfer roots conj keep positive d hpc []).Realisable
      (wordWC M xfer roots conj keep positive d hpc [B])
      (a • singleCol M xfer roots conj keep positive d hpc B (bundleUnitVecL M xfer roots conj keep positive d hpc B fl)) := by
  obtain ⟨a, ha, h⟩ := bundleUnit_mem_emptyChart M xfer roots conj keep positive d lxfer hpc B hu fl hfl
  have h' : (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable (bundleWC M B)
      (a • ((fl * unitBundleLift M xfer roots conj keep positive d hpc) * Matrix.of fun _ (_ : Unit) => (1 : ℂ))) := by
    unfold WordChart.Realisable
    convert h using 3 <;> first | (funext i; exact i.elim0) |
      (ext; simp [emptyWord, SymPlGH.Record.Direct.emptyChart]) | rfl
  have hR := WordChart.Realisable.unitRight C conj keep (bundleWC_wire M B)
  refine ⟨a, ha, (h'.comp hR).of_eq ?_⟩
  ext ⟨x, u⟩ w
  simp [coordRelabel_apply, singleCol, bundleUnitVecL, Matrix.mul_apply, Matrix.mulVec, dotProduct]

end EmptyWord

end SymPlGH.Paper.Section15Steps
