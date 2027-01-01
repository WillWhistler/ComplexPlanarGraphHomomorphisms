module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Structure.ShoreCutUnit
public import SymPlGH.Evaluation.Odd.Structure.ShorePairFamLifts
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamRule
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The realized probes of all the shores of a support pair and their projection rule (Section 44)

Lemma 15.16 (for the full `P`, the projection rule holds for every actual projection `J` that fixes a nonzero
transparent state whose padding is nonzero; the free presentations of the cut probe) and
Lemma 15.16 (the realized probes of a family, with the projection rule for the range of each realization at the word
passages of all probes).

At the matrices `M : ShoreMatrices`, on a joint old opening, over the actual class `pairAct` of the joint opening of the
two shores, at every shore `k` of the family of the inputs of Lemma 15.16 at every cell (`ShoreMatrices.pairFam`):

* `famCut`, `famCutι`: the opened fine carrier of the cut (`D_L` at the left shores, `D_R` at the mirror shores) and
  the corner isometry of the S-host of the cut into it, with its range the left action of the position of the shore
  (`famCutι_iso`, `famCutι_range`, `famCut_commutes`); the end algebra of the shore has its dual snake
  (`fam_snake_dual`); the unit of the cut is the cut of the opened seed of the column of ones (`fam_cut_unit`,
  `Side.cut_unit_seed`) and its cup is read by the two-fold right presentation as the identity of the fine support
  (`fam_cut_cup`, `Side.cut_cup_reads`);
* `famRule`, `famBridge`: **the realized probes of all the shores with their projection rule** on the chain datum of a
  cell `c₀` with the projection letters: the realizations of the probes in `Wᵛ W Wᵛ W` (`famUnitReal`), whose range
  projections pass the word passages of all the probes (`Shores.famBridge_rule`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

/-! ### The cuts of the shores in the opened fine carriers -/

/-- The opened fine carrier of the cut at a shore of the family: `D_L` at the left shores, `D_R` at the mirror
shores. -/
abbrev famCut : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL,
    (outerCodeFamily _ _ M.hL M.hR).Carrier (OddSupportPair.ShoreMatrices.famLetter pair k.isLeft)
  | .inl _ => M.DL
  | .inr _ => M.DR

/-- The passing of the opened fine carrier of the cut at a shore of the family. -/
abbrev famCutPass : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, CPass O.res V (famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k)
  | .inl _ => pDL
  | .inr _ => pDR

/-- **The corner isometry of the cut at a shore of the family** into the opened fine carrier: that of the S-host of the
shore at its slot. -/
abbrev famCutι : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, ((Fm).toShores.sh k).S.X.DF.obj ⟶
    FO O.res hV hp (famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k)
      (famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k)
  | .inl j => (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j)).k
  | .inr l => (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l)).k

local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

/-- Every cut inclusion of the family is an isometry. -/
theorem famCutι_iso : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, (Cutι) k ≫ BimCat.adj ((Cutι) k) = 𝟙 _
  | .inl j => (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j)).kiso
  | .inr l => (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l)).kiso

/-- The range of the corner isometry of the cut is the left action of the position of the shore. -/
theorem famCutι_range : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, BimCat.adj ((Cutι) k) ≫ (Cutι) k =
    unitLeft ((Fm).toShores.sh k).S.G.p (FO O.res hV hp ((Cut) k) ((CutPass) k))
  | .inl j => (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j)).krange
  | .inr l => (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l)).krange

/-- The position of the shore passes the opened fine carrier of the cut. -/
theorem famCut_commutes : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL,
    UnitCommutes ((Fm).toShores.sh k).S.G.p (FO O.res hV hp ((Cut) k) ((CutPass) k))
  | .inl j => (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j)).hpA
  | .inr l => (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l)).hpA

/-- The end algebra `E = M Mᵛ` of every shore has its dual snake. -/
theorem fam_snake_dual : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, ((Fm).toShores.sh k).S.A.SnakeDual
  | .inl j => M.leftSide.shoreEnd_snakeDual O hV hp (M.outerFamily.slotAt O.sort true j) pL1
  | .inr l => M.rightSide.shoreEnd_snakeDual O hV hp (M.outerFamily.slotAt O.sort false l) pR1

/-- **The unit of the cut at every shore is the cut of the opened seed of the column of ones**
(`Side.cut_unit_seed`). -/
theorem fam_cut_unit : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL,
    ∃ (w : Matrix (OddSupportPair.ShoreMatrices.famLetter pair k.isLeft) Unit ℂ)
      (hw : (carrierData O.res ((Cut) k) hV hp ((CutPass) k)).PassesLiterally w), w ≠ 0 ∧
      ((Fm).toShores.sh k).S.X.DF.unit ≫ (Cutι) k =
        (carrierData O.res ((Cut) k) hV hp ((CutPass) k)).seed hw ≫
          unitLeft ((Fm).toShores.sh k).S.G.p (FO O.res hV hp ((Cut) k) ((CutPass) k))
  | .inl j => ⟨_, M.leftSide.ones_passesLiterally O hV hp pDL, M.leftSide.onesCol_S_ne_zero,
      M.leftSide.cut_unit_seed O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true j)⟩
  | .inr l => ⟨_, M.rightSide.ones_passesLiterally O hV hp pDR, M.rightSide.onesCol_S_ne_zero,
      M.rightSide.cut_unit_seed O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt false l)⟩

set_option maxHeartbeats 1170000 in
/-- **The cup of the cut at every shore is read by the two-fold right presentation as the identity of the fine
support** (`Side.cut_cup_reads`). -/
theorem fam_cut_cup : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL,
    ∃ (W : Matrix (OddSupportPair.ShoreMatrices.famLetter pair k.isLeft)
      (OddSupportPair.ShoreMatrices.famLetter pair k.isLeft) ℂ) (c : ℂ), W * Wᴴ = c • 1 ∧ c ≠ 0 ∧
      ∀ Z : BimCat (cornerRefFrobenius hV), unitRight ((Fm).toShores.sh k).S.G.p Z = 𝟙 Z →
        presentCutRight₂ O.res hV hp ((Cut) k) Z ((CutPass) k) ((Cutι) k) *
          matBalR ((ρ_ Z).inv ≫ (Z ◁ (((Fm).toShores.sh k).S.X.DF.unit ≫
            BimCat.adj ((Fm).toShores.sh k).S.X.DF.mul)) ≫
            (α_ Z ((Fm).toShores.sh k).S.X.DF.obj ((Fm).toShores.sh k).S.X.DF.obj).inv) =
        Matrix.of fun (q : Z.bim.ι × (OddSupportPair.ShoreMatrices.famLetter pair k.isLeft ×
          OddSupportPair.ShoreMatrices.famLetter pair k.isLeft)) (z : Z.bim.ι) =>
            if q.1 = z then W q.2.1 q.2.2 else 0
  | .inl j => ⟨1, 1, by rw [Matrix.conjTranspose_one, Matrix.mul_one, one_smul], one_ne_zero,
      fun Z hZ => M.leftSide.cut_cup_reads O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true j) Z hZ⟩
  | .inr l => ⟨1, 1, by rw [Matrix.conjTranspose_one, Matrix.mul_one, one_smul], one_ne_zero,
      fun Z hZ => M.rightSide.cut_cup_reads O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt false l) Z hZ⟩

/-! ### The realized probes -/

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Ext Notation.Sides Notation.Real

include c₀ in
/-- **The projection rule of the realized probes** (Lemma 15.16 at the shore of each probe): the range
projection of the realization of every probe passes the word passage of every probe. -/
theorem famRule (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (((Sides) a).probe.obj ◁ ((ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint ((Real) b).toReal.incl ≫
          ((Real) b).toReal.incl)) ≫ ((Ext).probeWordPassage ((Sides) a) ((Real) b).toReal.word).map =
      ((Ext).probeWordPassage ((Sides) a) ((Real) b).toReal.word).map ≫
        (((ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
          (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint ((Real) b).toReal.incl ≫
            ((Real) b).toReal.incl) ▷ ((Sides) a).probe.obj) :=
  (Fm).toShores.famBridge_rule O.res hV hp (Act) (Ext) (Sides) (fun k => ((Real) k).toReal) id
    (fun k => by cases k <;> rfl)
    (fun k => OddSupportPair.ShoreMatrices.famLetter pair k.isLeft) (Cut) (CutPass) (Cutι)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
    (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) a b

/-- **The realized probes of all the shores with their projection rule** (Section 15), on the chain datum
of the cell `c₀` with the projection letters. -/
def famBridge : FamBridge (Ext) (Sides) :=
  ⟨fun k => ((Real) k).toReal, famRule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀⟩

end SymPlGH.Evaluation.Odd.Record
