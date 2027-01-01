module

public import SymPlGH.Paper.Section15BundlesLabelsActPlace
public import SymPlGH.Paper.Section15BundlesLabelsActActual
public import SymPlGH.Paper.Section15BundlesLabelsActNatural
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse
public import SymPlGH.Paper.Section15PiecesJointLabels
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PiecesProjRealisable
public import SymPlGH.Paper.Section15SecondWireDualLeg

/-!
# Lemma 15.68 as printed: the labels act on the doubled wire

At the family of Lemma 15.67(a) (`partCFamily`, with the coarse label wires):

* the action `υ_J` of the bundle of `J` on the doubled wire `Vᵛ V` is a decomposition of the doubled wire by the bundle:
  a dagger action of its code (multiplicative for the product of the bundle, the unit acting as the identity, the
  adjoint the action after the cup), whose slices are realisable, and which commutes with the passages of the coarse
  classes and of every bundle;
* with one numbering `𝒩` of the family adjoined, its labels act on `𝒩 ⊗ Vᵛ V` by the opened projections `Θ_x`
  (`labelProj`): orthogonal projections that add up to the identity, commute with the left and the right action of
  `𝒩`, and are realisable; for `J` they are the projections of the pieces (`labelProj_true`), their ranges the pieces;
* the bundle of `J′ = J̄` decomposes `V Vᵛ` in the same way (`clause1517aDualLeg`): its action
  `secondWireActionConj` through the conjugate hats is a dagger action of its code, whose slices are realisable,
  commuting with the passages of the coarse classes and of every bundle, and with `𝒩` adjoined its labels act on
  `𝒩 ⊗ V Vᵛ` by orthogonal realisable projections that add up to the identity and commute with the two actions;
* at the two wires of the pair the actions `bundlePairActAt` are dagger actions natural for the coarse classes.

* `lemma_15_68_printed`: **Lemma 15.68**.

Paper: Lemma 15.68; Lemma 15.67; Lemma 15.17(a); Section 15.4 (pieces).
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
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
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

/-! ### The action of a label bundle on the string of legs `Vᵛ V` -/

/-! ### The projections of the labels with the numbering adjoined -/

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **For `J` the projections of the labels are the projections of the pieces.** -/
theorem labelProj_true (x : Cs.X (labelSort true)) :
    labelProj M xfer roots conj keep positive d lxfer hpc R x =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x := rfl

/-- **The labels act by orthogonal projections commuting with the two actions of `𝒩`**, in the form of the opened
projections: self-adjoint, orthogonal idempotents adding up to the identity, commuting with `L_v ⊗ 1` and with the
right action through the passage of `𝒩`. -/
theorem labelProj_labelProjections :
    SymPlGH.Paper.Section15.LabelProjections R (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc) :=
  partC_labelProjections M xfer roots conj keep positive d hpc lxfer Cs R (Sum.inr (Sum.inr true))
    (labelAction_placeAction M xfer roots conj keep positive d lxfer hpc)
    (labelAction_natural_all M xfer roots conj keep positive d lxfer hpc)

/-- **`Θ_x` commutes with the left action of `𝒩`.** -/
theorem labelProj_numLeft_comm (x : Cs.X (labelSort true)) (z : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z * labelProj M xfer roots conj keep positive d lxfer hpc R x =
      labelProj M xfer roots conj keep positive d lxfer hpc R x * numLeft M xfer roots conj keep positive d lxfer hpc R z := by
  unfold numLeft labelProj
  rw [R.openedProj_eq_placeReader (labelAction_placeAction M xfer roots conj keep positive d lxfer hpc) x]
  exact SymPlGH.Evaluation.Odd.Record.leftComm_of_left _ _
    (fun p a b y => SymPlGH.Even.Record.actionReader_left _ R.toSlotFrame.mul_assoc _ _ p a b y) z

/-- **`Θ_x` commutes with the right action of `𝒩`.** -/
theorem labelProj_numRight_comm (x : Cs.X (labelSort true)) (v : Fin k → ℂ) :
    labelProj M xfer roots conj keep positive d lxfer hpc R x * numRight M xfer roots conj keep positive d lxfer hpc R v =
      numRight M xfer roots conj keep positive d lxfer hpc R v * labelProj M xfer roots conj keep positive d lxfer hpc R x := by
  have hLP := labelProj_labelProjections M xfer roots conj keep positive d lxfer hpc R
  set Θ := labelProj M xfer roots conj keep positive d lxfer hpc R x
  set c := R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have h5 : Θ * SymPlGH.Even.Record.rightActThrough R.toSlotFrame.mul cᴴ =
      SymPlGH.Even.Record.rightActThrough R.toSlotFrame.mul cᴴ * (Θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := hLP.2.2.2.2 x
  let J : Matrix ((Fin k × strType q [false, true]) × Fin k) (Fin k × strType q [false, true]) ℂ :=
    Matrix.of fun p r => if p.1 = r then v p.2 else 0
  have hJ' : (Θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J = J * Θ := by
    ext ⟨p, w⟩ r
    simp [J, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
  have hN : numRight M xfer roots conj keep positive d lxfer hpc R v = SymPlGH.Even.Record.rightActThrough R.toSlotFrame.mul cᴴ * J := by
    ext ⟨b', y'⟩ ⟨b, y⟩
    simp only [numRight, SymPlGH.Paper.numberedRightAct, SymPlGH.Even.Record.rightActThrough, J, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
      Prod.mk.injEq]
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; rfl
  rw [hN, ← Matrix.mul_assoc, h5, Matrix.mul_assoc, hJ', ← Matrix.mul_assoc]

/-! ### Lemma 15.68 -/

/-- **Lemma 15.68 (the labels act on the doubled wire)**, at the family of Lemma 15.67(a).

For the bundle of `J`, on the doubled wire `Vᵛ V`:
1. the action `υ_J` decomposes the doubled wire: it is a dagger action of the code of the bundle;
2. its slices are realisable: a nonzero multiple of its adjoint coaction is a member, from the doubled wire to the
   bundle beside it;
3. it commutes with the passages of the coarse classes and of every bundle through the doubled wire;
4. with any numbering `𝒩` of the family adjoined, the labels act by the projections `Θ_x` on `𝒩 ⊗ Vᵛ V`: orthogonal
   projections (self-adjoint, `Θ_x Θ_x' = δ_(x,x') Θ_x`) adding up to the identity, commuting with the left and the
   right action of `𝒩`, and realisable. Their ranges are the pieces (`labelProj_true`).

The bundle of `J′ = J̄` decomposes `V Vᵛ` in the same way: its action `secondWireActionConj` is a dagger action of its
code, natural for the passages of every code of the family, with its labels acting on `𝒩 ⊗ V Vᵛ` by orthogonal
realisable projections that add up to the identity and commute with the two actions (`Clause1517aDualLeg`); its slices
are realisable; and it commutes with the passage of every bundle through `V Vᵛ`. -/
theorem lemma_15_68_printed :
    ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction
          (bundlePairAct M xfer roots conj keep positive d hpc true) ∧
      (∃ c : ℂ, c ≠ 0 ∧ c • (fun (cy : (pairLoopsBundle M xfer roots conj keep positive d hpc true).L × (Fin q × Fin q))
            y => (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) cy.1)ᴴ cy.2 y :
              Matrix _ (Fin q × Fin q) ℂ) ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (doubledAmb M))
          (Fin.append (shores (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.word)))
            (shores (doubledAmb M))) (currents (doubledAmb M))
          (Fin.append
            (currents (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.word)))
            (currents (doubledAmb M))) (doubledAmbChart M)
          (orderedProductChart (bundleChartA M (pairLoopsBundle M xfer roots conj keep positive d hpc true))
            (doubledAmbChart M))) ∧
      (∀ t : Bool ⊕ PartCIndex,
        SymPlGH.Even.Record.PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
          ((Fp).T t (labelSort true)) (placeSlice (labelAction M xfer roots conj keep positive d lxfer hpc))) ∧
      (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc,
        SymPlGH.Even.Record.PassReaderNatural
          (reindexCarrierPassage (doubledLegEquiv q) (bundlePassB M xfer roots conj keep positive d B [false, true]))
          (bundleCross M xfer roots conj keep positive d B (pairLoopsBundle M xfer roots conj keep positive d hpc true))
          (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true))) ∧
      ∀ (Cs : (Fp).Coords) (k : ℕ) (R : Cs.FrameResolution k),
        (∀ x, (labelProj M xfer roots conj keep positive d lxfer hpc R x)ᴴ =
          labelProj M xfer roots conj keep positive d lxfer hpc R x) ∧
        (∀ x x', labelProj M xfer roots conj keep positive d lxfer hpc R x *
            labelProj M xfer roots conj keep positive d lxfer hpc R x' =
          if x = x' then labelProj M xfer roots conj keep positive d lxfer hpc R x else 0) ∧
        ∑ x, labelProj M xfer roots conj keep positive d lxfer hpc R x = 1 ∧
        (∀ x z, numLeft M xfer roots conj keep positive d lxfer hpc R z *
            labelProj M xfer roots conj keep positive d lxfer hpc R x =
          labelProj M xfer roots conj keep positive d lxfer hpc R x *
            numLeft M xfer roots conj keep positive d lxfer hpc R z) ∧
        (∀ x z, labelProj M xfer roots conj keep positive d lxfer hpc R x *
            numRight M xfer roots conj keep positive d lxfer hpc R z =
          numRight M xfer roots conj keep positive d lxfer hpc R z *
            labelProj M xfer roots conj keep positive d lxfer hpc R x) ∧
        ∀ x, DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
          (labelProj M xfer roots conj keep positive d lxfer hpc R x)) ∧
    (Clause1517aDualLeg M xfer roots conj keep positive d lxfer hpc hper ∧
      (∃ c : ℂ, c ≠ 0 ∧
        c • (fun (cy : (conjPairsBundle M xfer roots conj keep positive d hpc).L × strType q [true, false]) y =>
            (placeSlice (secondWireActionConj M xfer roots conj keep positive d lxfer hpc) cy.1)ᴴ cy.2 y :
          Matrix _ (strType q [true, false]) ℂ) ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (dualDoubledAmb M))
          (Fin.append (shores (bundleAmb M (wordLen (conjPairsBundle M xfer roots conj keep positive d hpc).X.word)))
            (shores (dualDoubledAmb M))) (currents (dualDoubledAmb M))
          (Fin.append
            (currents (bundleAmb M (wordLen (conjPairsBundle M xfer roots conj keep positive d hpc).X.word)))
            (currents (dualDoubledAmb M))) (dualDoubledAmbChart M)
          (orderedProductChart (bundleChartA M (conjPairsBundle M xfer roots conj keep positive d hpc))
            (dualDoubledAmbChart M))) ∧
      ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc,
        SymPlGH.Even.Record.PassReaderNatural (bundlePassB M xfer roots conj keep positive d B [true, false])
          (bundleCross M xfer roots conj keep positive d B (conjPairsBundle M xfer roots conj keep positive d hpc))
          (placeSlice (secondWireActionConj M xfer roots conj keep positive d lxfer hpc))) := by
  have hs := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  refine ⟨⟨bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true,
    bundlePairAct_slices_actual M xfer roots conj keep positive d hpc true,
    labelAction_natural_all M xfer roots conj keep positive d lxfer hpc,
    fun B => bundlePairAct_natural M xfer roots conj keep positive d hpc lxfer B true,
    fun Cs k R => ?_⟩, clause1517aDualLeg hper,
    conjPairsActConj_adj_mem M xfer roots conj keep positive d lxfer hpc _ (inv_ne_zero hs),
    fun B => conjPairsActConj_natural_bundle M xfer roots conj keep positive d lxfer hpc B _⟩
  have hLP := labelProj_labelProjections M xfer roots conj keep positive d lxfer hpc R
  exact ⟨hLP.1, hLP.2.1, hLP.2.2.1,
    fun x z => labelProj_numLeft_comm M xfer roots conj keep positive d lxfer hpc R x z,
    fun x z => labelProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z,
    fun x => labelProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x⟩

/-- **Lemma 15.68 ((5d) The labels act on the doubled wire).** The printed statement: `lemma_15_68_printed`. -/
alias labels_act_doubledWire := lemma_15_68_printed

end SymPlGH.Paper.Section15Steps
