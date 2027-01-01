module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeMirrorTwisted
public import SymPlGH.Evaluation.Odd.Record.TwistPairingMirror
public import SymPlGH.Evaluation.Odd.Record.MatesCommMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole reader laws of the genuine dual pieces from those of the slot pieces by the mirror up to the twist
(Lemmas 15.16, 15.17 and 15.18)

Lemma 15.16 (the twisted vacuum), Lemmas 15.17 and 15.18.

For the nested pairing of the host the adjoint of the mate carries the whole turned right action to the whole turned
left action after the realized twist `θ` of the two blocks (`RecordVacua.WholeLetterMirrorT`):

* `wholeReaderRight_of_twistedMirror`: the right reader law from the left one when the right action is the adjoint of
  the mate of the left one after the mirror of the twist;
* `RecordVacua.turnedSide_mirrorT`: the turned side actions are mirrors up to `θ` when each turned block action is its
  own mirror and `θ` carries the turned left action with the blocks exchanged to the turned left action;
  `RecordVacua.wholeLetterMirrorT_of_cellParts`: the twisted mirror on the letters from it and the twisted mirror of the
  projection;
* `RecordVacua.wholeLetterMirrorT_converse`, `RecordVacua.wholeFusedRact_true_of_twisted`: the converse, by the
  involution of the adjoint of the mate;
* `RNatCell.BentCellPremises.matesCommLeft_of_twistedMirrors`,
  `RNatCell.BentCellPremises.matesCommRight_of_twistedMirrors`: the commutation of the live genuine dual pieces
  with the whole turned actions (`MatesCommLeft`, `MatesCommRight`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

section Generic

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
variable {P H : C} (pP : ExactPairing P P) (pH : ExactPairing H H)

/-- **The right reader law from the left one by the adjoint of the mate, up to a twist of the host**: if the adjoint
of the mate takes `Pc` to `Pc'` and the left action `ML` to `MR'`, and the right action is `MR'` after a map `θ̃` of
the host, then `(H ◁ Pc) ≫ ML = ML ≫ Pc` gives `(Pc' ▷ H) ≫ MR = MR ≫ Pc'`. -/
theorem wholeReaderRight_of_twistedMirror (Pc Pc' : P ⟶ P) (MR MR' : P ⊗ H ⟶ P) (ML : H ⊗ P ⟶ P) (θ : H ⟶ H)
    (hPc : mateAdjoint d pP pP Pc = Pc')
    (hM : mateAdjoint d (@ExactPairing.tensor C _ _ H P H P pH pP) pP ML = MR') (hMR : MR = P ◁ θ ≫ MR')
    (h : (H ◁ Pc) ≫ ML = ML ≫ Pc) : (Pc' ▷ H) ≫ MR = MR ≫ Pc' := by
  have e := wholeReaderRight_of_mirror d pP pH Pc Pc' MR' ML hPc hM h
  rw [hMR, ← whisker_exchange_assoc, e, Category.assoc]

end Generic

namespace RecordDatum

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_comp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

/-- **The turned side actions are mirrors of each other up to the twist** (Lemmas 15.16 and 15.17): each turned block
action is its own mirror, and the twist `θ` carries the turned left action of the host with the blocks exchanged to the
turned left action of the host. -/
theorem turnedSide_mirrorT (hB : B.Obimod) (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (θ : X.rH v ⟶ X.rH v)
    (hT : X.TurnBlockMirrorSame B P₁ P₂ v)
    (hθ : (wordRd laws (X.turnedSideRUSwap B v hH) : X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩) =
      θ ▷ (⟨[d]⟩ : WordCat laws) ≫ (wordRd laws (X.turnedSideRU B v hH) : X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩)) :
    mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) P₂ (X.hostSelfPairing d P₁ P₂ v hH)) P₂
      (wordRd laws (X.turnedSideLU B v hH) : (⟨[R.dual d]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[R.dual d]⟩) =
      θ ▷ (⟨[d]⟩ : WordCat laws) ≫ (wordRd laws (X.turnedSideRU B v hH) : X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩) :=
  (turnedSide_mirror_aux _ _ (turnedSide_mirror_concrete (obimod_turnDv hB v true) (obimod_turnDv hB v false)
    (obimod_turnD hB v false) (obimod_turnD hB v true) (hT true) (hT false)) (X.host v) hH).trans hθ

/-- **The twisted mirror of the whole turned actions on the letters from the cell parts** (Lemmas 15.16 and 15.17). -/
theorem wholeLetterMirrorT_of_cellParts (hB : B.Obimod) (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (θ : X.rH v ⟶ X.rH v)
    (hξ : Star.star (L.complexEmbedding ξ) = L.complexEmbedding ξ)
    (hE : mateAdjoint (wordDagger laws) (X.hostSelfPairing d P₁ P₂ v hH) (X.hostSelfPairing d P₁ P₂ v hH) (X.rE v) ≫ θ =
      θ ≫ X.rE v)
    (hT : X.TurnBlockMirrorSame B P₁ P₂ v)
    (hθ : (wordRd laws (X.turnedSideRUSwap B v hH) : X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩) =
      θ ▷ (⟨[d]⟩ : WordCat laws) ≫ (wordRd laws (X.turnedSideRU B v hH) : X.rH v ⊗ (⟨[d]⟩ : WordCat laws) ⟶ ⟨[d]⟩)) :
    X.WholeLetterMirrorT B ξ P₂ v (X.hostSelfPairing d P₁ P₂ v hH) θ hH :=
  wholeLetterMirrorT_of_side P₂ v _ θ hH hξ hE (turnedSide_mirrorT hB P₁ P₂ v hH θ hT hθ)

/-- **The converse of the twisted mirror on the letters**: the whole turned right action on `dᵛ` is the mirror of the
twist beside the adjoint of the mate of the whole turned left action on `d`, by the involution of the adjoint of the
mate. -/
theorem wholeLetterMirrorT_converse (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hη₁ : (wordDagger laws).adjoint P₁.coevaluation' = P₂.evaluation')
    (hη₂ : (wordDagger laws).adjoint P₂.coevaluation' = P₁.evaluation') (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (θ : X.rH v ⟶ X.rH v)
    (hL : X.WholeLetterMirrorT B ξ P₂ v (X.hostSelfPairing d P₁ P₂ v hH) θ hH) :
    X.wholeTurnedL B ξ v hH = (⟨[R.dual d]⟩ : WordCat laws) ◁
        mateAdjoint (wordDagger laws) (X.hostSelfPairing d P₁ P₂ v hH) (X.hostSelfPairing d P₁ P₂ v hH) θ ≫
      mateAdjoint (wordDagger laws)
        (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) _ (X.rH v) _ (X.hostSelfPairing d P₁ P₂ v hH) P₁) P₁
        (X.wholeTurnedR B ξ v hH) := by
  have hPH : (X.hostSelfPairing d P₁ P₂ v hH).evaluation' =
      (wordDagger laws).adjoint (X.hostSelfPairing d P₁ P₂ v hH).coevaluation' :=
    hostPairing_evaluation_aux hη₁ hη₂ (X.host v) hH
  have hX := tensor_evaluation_eq_adjoint (wordDagger laws) (X.hostSelfPairing d P₁ P₂ v hH) P₁
    (X.hostSelfPairing d P₁ P₂ v hH) P₂ hPH hη₂.symm
  have inv := mateAdjoint_mateAdjoint (wordDagger laws)
    (@ExactPairing.tensor (WordCat laws) _ _ _ (X.rH v) _ (X.rH v) P₂ (X.hostSelfPairing d P₁ P₂ v hH)) P₂
    (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) _ (X.rH v) _ (X.hostSelfPairing d P₁ P₂ v hH) P₁) P₁ hX
    hη₂.symm (X.wholeTurnedL B ξ v hH)
  unfold WholeLetterMirrorT at hL
  rw [hL, mateAdjoint_comp (wordDagger laws) _
      (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) _ (X.rH v) _ (X.hostSelfPairing d P₁ P₂ v hH) P₁) P₁,
    mateAdjoint_whiskerRight'] at inv
  exact inv.symm

/-- **The whole turned right action on the fused pair word of the side `true` from the twisted mirror**: the mirror of
the twist beside the adjoint of the mate of the whole turned left action. -/
theorem wholeFusedRact_true_of_twisted (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hη₁ : (wordDagger laws).adjoint P₁.coevaluation' = P₂.evaluation')
    (hη₂ : (wordDagger laws).adjoint P₂.coevaluation' = P₁.evaluation') (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (θ : X.rH v ⟶ X.rH v)
    (hL : X.WholeLetterMirrorT B ξ P₂ v (X.hostSelfPairing d P₁ P₂ v hH) θ hH) :
    wholeFusedRact B ξ v hH true = ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ◁
        mateAdjoint (wordDagger laws) (X.hostSelfPairing d P₁ P₂ v hH) (X.hostSelfPairing d P₁ P₂ v hH) θ ≫
      mateAdjoint (wordDagger laws)
        (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) _ (X.rH v) _ (X.hostSelfPairing d P₁ P₂ v hH)
          (fusedSelfPairing d P₁ P₂ true)) (fusedSelfPairing d P₁ P₂ true) (wholeFusedLact B ξ v hH true) := by
  have eR : (wholeFusedRact B ξ v hH true :
      ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ⊗ X.rH v ⟶ (⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) =
      (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom ≫
        (⟨[d]⟩ : WordCat laws) ◁ X.wholeTurnedL B ξ v hH := rfl
  have eL : (wholeFusedLact B ξ v hH true :
      X.rH v ⊗ ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) ⟶ (⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩) =
      (α_ (X.rH v) (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩).inv ≫
        X.wholeTurnedR B ξ v hH ▷ (⟨[R.dual d]⟩ : WordCat laws) := rfl
  have hM : mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) _ (X.rH v) _ (X.hostSelfPairing d P₁ P₂ v hH)
        (fusedSelfPairing d P₁ P₂ true)) (fusedSelfPairing d P₁ P₂ true) (wholeFusedLact B ξ v hH true) =
      (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom ≫ (⟨[d]⟩ : WordCat laws) ◁
        mateAdjoint (wordDagger laws)
          (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) _ (X.rH v) _ (X.hostSelfPairing d P₁ P₂ v hH) P₁) P₁
          (X.wholeTurnedR B ξ v hH) := by
    refine (congrArg (mateAdjoint _ _ _) eL).trans ?_
    have h := @rightAdjointMate_assoc_whiskerRight (WordCat laws) _ _ ⟨[d]⟩ ⟨[R.dual d]⟩ ⟨[R.dual d]⟩ ⟨[d]⟩
      (X.rH v) (X.rH v) P₁ P₂ (X.hostSelfPairing d P₁ P₂ v hH) (X.wholeTurnedR B ξ v hH)
    unfold mateAdjoint
    refine (congrArg (wordDagger laws).adjoint h).trans ?_
    rw [(wordDagger laws).adjoint_comp, ← (wordDagger laws).adjoint_associator, (wordDagger laws).adjoint_adjoint,
      (wordDagger laws).adjoint_whiskerLeft]
  rw [eR, wholeLetterMirrorT_converse P₁ P₂ hη₁ hη₂ v hH θ hL, MonoidalCategory.whiskerLeft_comp,
    ← associator_naturality_right_assoc]
  exact congrArg (_ ≫ ·) hM.symm

end RecordVacua

end RecordDatum

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_WFPB_etc Notation.Rb Notation.lawsb
  Notation.wW Notation.dW Notation.HW Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}

open scoped Notation.tyK

open scoped Notation.Pck Notation.Zb_sd Notation.PHv Notation.mv Notation.sm

set_option maxHeartbeats 800000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
