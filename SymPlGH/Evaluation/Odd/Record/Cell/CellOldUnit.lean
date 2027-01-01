module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.OuterCopyHom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit and the product of a code of the cell at its opened word are natural for the outer codes (Lemma 15.17)

Lemma 15.17, Lemma 13.19 (maps of carriers natural for the codes).

* `lineCarrier_ones_hom`: the constant column of the line of a code is passed literally (the unit flip of the
  family);
* `pinCarrier_ones_hom`: so is the constant column of the pins, the tensor of the lines of the two outer codes;
* `unitA_hom`: the unit of the one-slot algebra at the opened word of the empty word is natural for the outer codes;
* `CellWordCode.oldUnit`: **the unit of a code of the cell at its opened word is natural for the outer codes**: the
  reading of the actual unit (`rhat_oldNatural`) after the unit of the one-slot algebra, scaled;
* `CellWordCode.rhatMul_oldNatural`: the reading of the product on the pins and the pairs of coordinates of the two
  factors is natural for the outer codes;
* `CellWordCode.oldMul`: **the product of a code of the cell at its opened word is natural for the outer codes**: the
  reading of the product after the COPY product of the pins and the base change of the two opened words, scaled.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Lines

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The constant column of the line of a code is passed literally** by every code (the unit flip). -/
theorem lineCarrier_ones_hom (s : σ) :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (F.lineCarrier s)
      (Matrix.of fun (_ : F.X s) (_ : Unit) => (1 : ℂ)) := by
  intro t a b
  rw [CodeFamily.Carrier.unitC_block, CodeFamily.lineCarrier_pass]
  ext y u
  have h := congrFun (F.unitFlip t s a b) y
  simp only [Matrix.mulVec, dotProduct] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one]
  split_ifs with hab <;> simpa [hab] using h

/-- **The constant column of the tensor of two lines is passed literally.** -/
theorem lineCarrier_tensor_ones_hom (s₁ s₂ : σ) :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) ((F.lineCarrier s₁).tensor (F.lineCarrier s₂))
      (Matrix.of fun (_ : F.X s₁ × F.X s₂) (_ : Unit) => (1 : ℂ)) := by
  have h := ((CodeFamily.Carrier.hom_unitor (CodeFamily.Carrier.unitC F)).adjoint).comp
    ((lineCarrier_ones_hom F s₁).kron (lineCarrier_ones_hom F s₂))
  convert h using 1
  ext p u
  simp [Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, Matrix.kroneckerMap_apply]

end Lines

/-- **The unit of the one-slot algebra at the opened word of the empty word is natural for the outer codes.** -/
theorem openedNil_ones_hom {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (S : ChargedSupportInputs D period pair) :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) (oldCarrier S [])
      (Matrix.of fun (_ : openedIdx S []) (_ : Unit) => (1 : ℂ)) := by
  have h := (lineCarrier_tensor_ones_hom S.outer false true).comp
    (CodeFamily.Carrier.hom_rightUnitor (pinCarrier S)).adjoint
  have e : (CodeFamily.Carrier.rightUnitorMat (oneSlotPt S))ᴴ *
      (Matrix.of fun (_ : oneSlotPt S) (_ : Unit) => (1 : ℂ)) =
      Matrix.of fun (_ : openedIdx S []) (_ : Unit) => (1 : ℂ) := by
    ext p u
    simp [Matrix.mul_apply, CodeFamily.Carrier.rightUnitorMat]
  rw [e] at h
  exact h

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.YB Notation.CBaseY Notation.PBY Notation.ExtCY_2
  Notation.RngY

/-- **The unit of the one-slot algebra at the opened word of the empty word is natural for the outer codes.** -/
theorem unitA_hom :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer)
      (oldCarrier S (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))) (CellWordCode.unitA Y) :=
  openedNil_ones_hom S

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The unit of a code of the cell at its opened word is natural for the outer codes** (Lemma 15.17, old naturality):
the reading of the actual unit after the unit of the one-slot algebra, scaled. -/
theorem oldUnit :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) (oldCarrier S (keptWord Y U)) K.unitW := by
  unfold unitW
  exact CodeFamily.Carrier.Hom.smul K.b ((unitA_hom Y).comp (rhat_oldNatural Y K.hu))

set_option maxHeartbeats 1200000 in
/-- **The reading of the product on the pins and the pairs of coordinates of the two factors is natural for the outer
codes** (Lemma 15.17, old naturality): the coordinates of the base word of the tensor of the two words are the pairs of
the coordinates of their base words, naturally (`wordCar_wireAppend_hom`), and the reading of the actual product is
natural (`pairReadAll_oldNatural`). -/
theorem rhatMul_oldNatural :
    CodeFamily.Carrier.Hom
      ((pinCarrier S).tensor ((oldWordCarrier S (keptWord Y U)).tensor (oldWordCarrier S (keptWord Y U))))
      (oldCarrier S (keptWord Y U)) K.rhatMul := by
  have hid : CodeFamily.Carrier.Hom (pinCarrier S) (pinCarrier S)
      (SymPlGH.OrderedCoordinateMatrix.ofEquiv (Equiv.refl (oneSlotPt S))) := by
    rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl]
    exact CodeFamily.Carrier.Hom.id (pinCarrier S)
  have hw : CodeFamily.Carrier.Hom ((wordCar (PBY) ((CBaseY) U)).tensor (wordCar (PBY) ((CBaseY) U)))
      (wordCar (PBY) ((CBaseY) (U ⊗ U)))
      (SymPlGH.OrderedCoordinateMatrix.ofEquiv (cellAppendEquiv Y U U).symm) :=
    wordCar_wireAppend_hom (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) (PBY)
      ((AlphY).rword U) ((AlphY).rword U)
  have h := (hid.kron hw).comp (pairReadAll_oldNatural Y K.hmu)
  rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_prod, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv] at h
  have h' := h.ofEquiv ((Equiv.refl (oneSlotPt S)).prodCongr ((cellKeptEquiv Y U).prodCongr (cellKeptEquiv Y U)))
    ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U))
  rw [show oldCarrier S (keptWord Y U) = _ from oldCarrier_kept Y U,
    show oldWordCarrier S (keptWord Y U) = _ from oldWordCarrier_wireKept Y ((AlphY).rword U),
    Fine.Carrier.ofEquiv_tensor, Carrier.tensor_ofEquiv_right]
  refine (fun {M} (e : M = K.rhatMul) (hM : CodeFamily.Carrier.Hom _ _ M) => e ▸ hM) ?_ h'
  ext ⟨a, i⟩ ⟨b, j, k⟩
  rfl

/-- **The product of a code of the cell at its opened word is natural for the outer codes** (Lemma 15.17, old
naturality): the base change of the two opened words (`baseChange_hom`), the COPY product of the pins
(`pinCarrier_copy_hom`) and the reading of the product (`rhatMul_oldNatural`), scaled. -/
theorem oldMul :
    CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (oldCarrier S (keptWord Y U)))
      (oldCarrier S (keptWord Y U)) K.mulW := by
  have h := ((baseChange_hom S (keptWord Y U) (keptWord Y U)).comp ((pinCarrier_copy_hom S).kron
    (CodeFamily.Carrier.Hom.id ((oldWordCarrier S (keptWord Y U)).tensor (oldWordCarrier S (keptWord Y U)))))).comp
    K.rhatMul_oldNatural
  rw [← Matrix.mul_assoc] at h
  exact CodeFamily.Carrier.Hom.smul K.a h

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
