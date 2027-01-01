module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLoops
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightLaws
public import SymPlGH.Evaluation.Odd.Detectors.LiftSelfMate
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection rule, the anchor laws and the self-mates of the total-zero lifts of all the shores (Lemma 15.16)

Lemma 15.16 (the projection and the anchor rules of the word passages of a lift),
Lemma 15.17 (for every lift `X` and every actual `R`-bimodule projection `J` on `F_R(T)`, the
passage of `X` satisfies `r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T` on the uncut supported ranges) and Section 44
(the self-mate lifts: the total-zero projection is closed under the reversal of grades, Lemma 15.16), at the total-zero
lifts of all the shores of the family, indexed by the shores in the lexicographic order (`famLift … (ofLex x)`).

* `PaddingData.projectionRule_smul_of_density`: **(Lemma 15.16) at the idempotent multiples of a map, from the padded
  densities**: the relation of the padded readings is linear in the map with the same unitary;
* `famLift_projRule_inl`, `famLift_projRule_inr`, `famLift_projRule`, `famLifts_projRule`: **(Lemma 15.16) for the
  total-zero lifts at the idempotent nonzero multiples `c⁻¹ A` of actual maps of words** (the column projections of
  Lemma 15.17, `c` a Gram scalar), from the padded densities of the lifts (`famLift_densityPasses_inl`,
  `famLift_densityPasses_inr`);
* `famLifts_anchorLaw`: **the anchor laws of the word passages of the total-zero lifts** (`famLift_anchorLaw`);
* `famLift_chainSelfMate`, `famLifts_selfMate`: **the projection of every total-zero lift is its own mate under the
  Frobenius cup of the square of its probe** (`ProbeCoordinates.lift_chainSelfMate` at the coordinates of the
  square of the probe, whose cup is the Frobenius cup `chainCup 2` and whose reversal exchanges the two letters, with
  the reversed transpose of the total-zero pair of each shore), in the detector form (`selfMate_of_chainCup`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **(Lemma 15.16) at the idempotent multiples of a map, from the padded densities**: if the padded
densities of `A` pass
the padded passages literally, every multiple `t A` that is idempotent satisfies the projection rule. The relation
of the padded readings is linear in the map with the same unitary, and the padded route cancels the nonzero padded
projection in coordinates (`PaddedReading.projectionRule`). -/
theorem projectionRule_smul_of_density {X : C} (Pd : PaddingData d X) {ι : Type} (obj : ι → C)
    (r : ∀ i, Passage d X (obj i)) (E : (Pd.toPaddedReading obj r).PaddedDuality)
    {S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop} (h : (Pd.toPaddedReading obj r).DensityPasses E S) {i : ι}
    {A : obj i ⟶ obj i} (hA : S A) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    (X ◁ (t • A)) ≫ (r i).map = (r i).map ≫ ((t • A) ▷ X) := by
  by_cases h0 : t • A = 0
  · simp only [h0, MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero]
  obtain ⟨U, hUU, e⟩ := (Pd.toPaddedReading obj r).relation_of_densityPasses E h A hA
  refine (Pd.toPaddedReading obj r).projectionRule idem h0 ⟨U, hUU, ?_⟩
  change (Pd.Xo ◁ Pd.padMap (t • A)) ≫ (Pd.ordinaryPassage (r i)).map =
    (Pd.ordinaryPassage (r i)).map ≫ (Pd.padMap (t • A) ▷ Pd.Xo) ≫ (Pd.padObj (obj i) ◁ U)
  change (Pd.Xo ◁ Pd.padMap A) ≫ (Pd.ordinaryPassage (r i)).map =
    (Pd.ordinaryPassage (r i)).map ≫ (Pd.padMap A ▷ Pd.Xo) ≫ (Pd.padObj (obj i) ◁ U) at e
  rw [map_smul, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul]
  exact congrArg (fun z => t • z) e

end SymPlGH.Evaluation.Odd.Detectors.PaddingData

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Sides

set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

open scoped Notation.Ext

set_option hygiene false in
local notation "ExtAct" => ReadWords.extAct (Fm).toShores.read
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).base)
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).j)
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).iso)
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).proj)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **(Lemma 15.16) for the total-zero lift at a left shore, at the idempotent nonzero multiples of actual maps of
words** (the column projections `c⁻¹ A` of Lemma 15.17, with `c` a Gram scalar): from the padded densities of the lift
(`famLift_densityPasses_inl`, `PaddingData.projectionRule_smul_of_density`). -/
theorem famLift_projRule_inl (lxfer : LocalToFine D period M.X hl hr)
    (j : Fin (M.outerFamily.slotCount O.sort true)) :
    ∀ (T : List Bool) (A : (Ext).wordObj T ⟶ (Ext).wordObj T) (c : ℂ), A ∈ (ExtAct).actual → c ≠ 0 →
      (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A → WordNatural ((Lift) (.inl j)).wordPassage (c⁻¹ • A) :=
  fun _ _ c hA _ idem => (famLift_densityPasses_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j lxfer).elim
      fun E h => PaddingData.projectionRule_smul_of_density _ _ _ E h hA c⁻¹ idem

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **(Lemma 15.16) for the total-zero lift at a mirror shore, at the idempotent nonzero multiples of actual maps of
words**, from the padded densities of the lift (`famLift_densityPasses_inr`). -/
theorem famLift_projRule_inr (lxfer : LocalToFine D period M.X hl hr)
    (l : Fin (M.outerFamily.slotCount O.sort false)) :
    ∀ (T : List Bool) (A : (Ext).wordObj T ⟶ (Ext).wordObj T) (c : ℂ), A ∈ (ExtAct).actual → c ≠ 0 →
      (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A → WordNatural ((Lift) (.inr l)).wordPassage (c⁻¹ • A) :=
  fun _ _ c hA _ idem => (famLift_densityPasses_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l lxfer).elim
      fun E h => PaddingData.projectionRule_smul_of_density _ _ _ E h hA c⁻¹ idem

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **(Lemma 15.16) for the total-zero lift at every shore, at the idempotent nonzero multiples of actual maps of
words.** -/
theorem famLift_projRule (lxfer : LocalToFine D period M.X hl hr) :
    ∀ (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (T : List Bool) (A : (Ext).wordObj T ⟶ (Ext).wordObj T) (c : ℂ),
      A ∈ (ExtAct).actual → c ≠ 0 → (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A →
        WordNatural ((Lift) k).wordPassage (c⁻¹ • A)
  | .inl j => famLift_projRule_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ lxfer j
  | .inr l => famLift_projRule_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ lxfer l

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **(Lemma 15.16) for the total-zero lifts of all the shores, at the idempotent nonzero multiples of actual maps of
words** (Lemma 15.17: the column projections `c⁻¹ A`, `c` a Gram scalar), the lifts indexed by the shores in the
lexicographic order. -/
theorem famLifts_projRule (lxfer : LocalToFine D period M.X hl hr) :
    ∀ (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (T : List Bool) (A : (Ext).wordObj T ⟶ (Ext).wordObj T) (c : ℂ),
      A ∈ (ExtAct).actual → c ≠ 0 → (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A →
        WordNatural ((Lifts) y).wordPassage (c⁻¹ • A) :=
  fun y => famLift_projRule M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv c₀ lxfer (ofLex y)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor laws of the word passages of the total-zero lifts of all the shores** (Lemma 15.16), the lifts
indexed by the shores in the lexicographic order (`famLift_anchorLaw`). -/
theorem famLifts_anchorLaw (lxfer : LocalToFine D period M.X hl hr) :
    ∀ x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL), AnchorLaw ((Lifts) x).wordPassage :=
  fun x => famLift_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv c₀ lxfer (ofLex x)

/-- **The projection of the total-zero lift at every shore is its own mate under the Frobenius cup of the square of the
probe** (Lemma 15.16 and Section 44): the coordinates of the square have the Frobenius cup `chainCup 2` and exchange the
two letters under reversal, and the total-zero pair is its own reversed transpose. -/
theorem famLift_chainSelfMate (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ((Sides) k).chainCup ((Lift) k).n ≫ (((Lift) k).proj ▷ _) =
      ((Sides) k).chainCup ((Lift) k).n ≫ (_ ◁ ((Lift) k).proj) := by
  cases k with
  | inl j => exact ProbeCoordinates.lift_chainSelfMate _ rfl _ _ _ _ _ (M.leftPDD d).reversedTranspose
  | inr l => exact ProbeCoordinates.lift_chainSelfMate _ rfl _ _ _ _ _ (M.rightPDD d).reversedTranspose

/-- **The total-zero lifts of all the shores are self-mates** (Section 44), in the detector form (`SelfMate`). -/
theorem famLifts_selfMate : SelfMate (S := Sides) (side := ofLex) (Lifts) :=
  selfMate_of_chainCup (Lifts) fun x =>
    famLift_chainSelfMate M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ (ofLex x)

end SymPlGH.Evaluation.Odd.Record
