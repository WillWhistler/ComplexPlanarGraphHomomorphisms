module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddle
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinCuts
public import SymPlGH.Evaluation.Odd.Codes.PinCutsProduct
public import SymPlGH.Evaluation.Odd.Fine.TensorPinCuts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin blocks of the identity of the host letters are orthogonal (Section 15)

Section 15 (each probe is realized through the wire cut by the position of the slot of its
own code), Lemma 15.17 (the tensor rule of the reading), Lemma 15.17 (the pins are pairs of points of
`O_L` and `O_R`, passed by commuting blocks).

At the cell of a support pair (`RNatCell`):

* `pairPassage_block_term`: for a carrier of the outer codes the product `u_(x τ)ᴴ u_(y τ')` of two blocks of its
  pair passage vanishes when `x`, `y` have the same right point and `τ`, `τ'` different right points;
* `cellIdBlock_tensor`: **the block of the identity of `U ⊗ U'`** is `(Σ_x u_(x τ) ⊗ K'_x)(K_τ ⊗ 1)` in the pairs of
  coordinates, `K`, `K'` the blocks of the identities of `U`, `U'` and `u` the blocks of the passage past `U`;
* `cellIdBlock_tensor_orth_left`, `cellIdBlock_tensor_orth_right`: two blocks of the identity of `U ⊗ U'` are
  orthogonal when the blocks of `U` are, or when the blocks of `U'` at pins with different right points are;
* `cell_host_pin_cuts`: **the blocks of the identity of the host letters `P_t P_f` are pin cuts**, given that the mirror
  probe separates the left points (`MirrorCutL`) and the left probe the right points (`LeftCutR`);
* `cellPairPinCuts`: the same for the word of two host letters.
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Carrier

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The products of the blocks of a pair passage across different right points vanish**: `u_(x τ)ᴴ u_(y τ') = 0`
for `x₂ = y₂` and `τ₂ ≠ τ'₂`. -/
theorem pairPassage_block_term (Pc : S.outer.Carrier Z) {x y τ τ' : oneSlotPt S} (hx : x.2 = y.2)
    (hτ : τ.2 ≠ τ'.2) : (passageBlock (pairPassage Pc) x τ)ᴴ * passageBlock (pairPassage Pc) y τ' = 0 := by
  have hL := Pc.magic false
  have hR := Pc.magic true
  have hc := outer_blocks_commute Pc
  show (passageBlock (Pc.pass false) x.1 τ.1 * passageBlock (Pc.pass true) x.2 τ.2)ᴴ *
      (passageBlock (Pc.pass false) y.1 τ'.1 * passageBlock (Pc.pass true) y.2 τ'.2) = 0
  rw [Matrix.conjTranspose_mul, (hL.hermitian x.1 τ.1).eq, (hR.hermitian x.2 τ.2).eq,
    ← hc x.1 τ.1 x.2 τ.2, Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock (Pc.pass true) x.2 τ.2),
    ← hc y.1 τ'.1 x.2 τ.2, Matrix.mul_assoc (passageBlock (Pc.pass false) y.1 τ'.1), ← hx,
    hR.rowProduct x.2 τ.2 τ'.2, ite_eq_right hτ]
  simp only [Matrix.mul_zero]

end Carrier

namespace RNatCell

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.CBaseY Notation.EActY

/-- **The passage of the one-slot algebra past a word of the cell is magic.** -/
theorem cellPairPassMat_checkerboard (U : Detectors.Alpha.AWords (LObjY)) :
    CheckerboardBlockProjections (cellPairPassMat Y U) := by
  rw [cellPairPassMat_eq_pairPassage]
  exact pairPassage_magic _

/-- The products of the blocks of the passage past a word of the cell across different right points vanish. -/
theorem cellPairPassMat_term (U : Detectors.Alpha.AWords (LObjY)) {x y τ τ' : oneSlotPt S} (hx : x.2 = y.2)
    (hτ : τ.2 ≠ τ'.2) :
    (passageBlock (cellPairPassMat Y U) x τ)ᴴ * passageBlock (cellPairPassMat Y U) y τ' = 0 := by
  rw [cellPairPassMat_eq_pairPassage]
  exact pairPassage_block_term _ hx hτ

/-- **The block of the identity of a juxtaposition** in the pairs of coordinates. -/
theorem cellIdBlock_tensor (U U' : Detectors.Alpha.AWords (LObjY)) (τ : oneSlotPt S) :
    (Y.cellIdBlock (U ⊗ U') τ).submatrix (cellAppendEquiv Y U U').symm (cellAppendEquiv Y U U').symm =
      tensorRuleLeft (cellPairPassMat Y U) (pairReadAll Y (𝟙 U')) τ *
        (Y.cellIdBlock U τ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U')) (Fine.wordTy (YB) ((CBaseY) U')) ℂ)) := by
  have ht := pairReadAll_tensorHom Y (g := 𝟙 U) (h := 𝟙 U') ((EActY).id_mem _) ((EActY).id_mem _)
  have hb := pointBlock_tensorRule (cellPairPassMat_checkerboard Y U) (h := pairReadAll Y (𝟙 U'))
    (fun x x' u w h => pairReadAll_pinDiag Y (g := 𝟙 U') ((EActY).id_mem _) h u w) (pairReadAll Y (𝟙 U)) τ
  rw [← ht] at hb
  have e1 : (𝟙 U ⊗ₘ 𝟙 U' : U ⊗ U' ⟶ U ⊗ U') = 𝟙 (U ⊗ U') := MonoidalCategory.id_tensorHom_id U U'
  rw [e1] at hb
  exact hb

/-- The reindexed block of the identity of a juxtaposition is self-adjoint. -/
theorem cellIdBlock_tensor_herm (U U' : Detectors.Alpha.AWords (LObjY)) (τ : oneSlotPt S) :
    ((Y.cellIdBlock (U ⊗ U') τ).submatrix (cellAppendEquiv Y U U').symm (cellAppendEquiv Y U U').symm)ᴴ =
      (Y.cellIdBlock (U ⊗ U') τ).submatrix (cellAppendEquiv Y U U').symm (cellAppendEquiv Y U U').symm := by
  rw [Matrix.conjTranspose_submatrix, Y.cellIdBlock_herm]

/-- Products of the pin blocks of the identity, from their submatrix form. -/
theorem cellIdBlock_mul_of_submatrix (U U' : Detectors.Alpha.AWords (LObjY)) (τ τ' : oneSlotPt S)
    (h : (Y.cellIdBlock (U ⊗ U') τ).submatrix (cellAppendEquiv Y U U').symm (cellAppendEquiv Y U U').symm *
      (Y.cellIdBlock (U ⊗ U') τ').submatrix (cellAppendEquiv Y U U').symm (cellAppendEquiv Y U U').symm = 0) :
    Y.cellIdBlock (U ⊗ U') τ * Y.cellIdBlock (U ⊗ U') τ' = 0 := by
  rw [Matrix.submatrix_mul_equiv] at h
  ext a b
  have h2 := congrFun (congrFun h (cellAppendEquiv Y U U' a)) (cellAppendEquiv Y U U' b)
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.zero_apply] using h2

/-- **Orthogonality of the blocks of a juxtaposition from its first word.** -/
theorem cellIdBlock_tensor_orth_left (U U' : Detectors.Alpha.AWords (LObjY)) {τ τ' : oneSlotPt S}
    (h : Y.cellIdBlock U τ * Y.cellIdBlock U τ' = 0) :
    Y.cellIdBlock (U ⊗ U') τ * Y.cellIdBlock (U ⊗ U') τ' = 0 := by
  refine Y.cellIdBlock_mul_of_submatrix U U' τ τ' ?_
  refine tensorRule_block_mul_eq_zero_left (Y.cellIdBlock_tensor U U' τ) (Y.cellIdBlock_tensor U U' τ')
    (Y.cellIdBlock_tensor_herm U U' τ') ?_
  rw [Y.cellIdBlock_herm]
  exact h

/-- **Orthogonality of the blocks of a juxtaposition from its second word**, at pins with different right points,
when the blocks of the second word at pins with different right points are orthogonal. -/
theorem cellIdBlock_tensor_orth_right (U U' : Detectors.Alpha.AWords (LObjY)) {τ τ' : oneSlotPt S}
    (hτ : τ.2 ≠ τ'.2) (h : ∀ x y : oneSlotPt S, x.2 ≠ y.2 → Y.cellIdBlock U' x * Y.cellIdBlock U' y = 0) :
    Y.cellIdBlock (U ⊗ U') τ * Y.cellIdBlock (U ⊗ U') τ' = 0 := by
  refine Y.cellIdBlock_mul_of_submatrix U U' τ τ' ?_
  refine tensorRule_block_mul_eq_zero_right (Y.cellIdBlock_tensor U U' τ) (Y.cellIdBlock_tensor U U' τ')
    (Y.cellIdBlock_tensor_herm U U' τ) fun x y => ?_
  by_cases hxy : x.2 = y.2
  · exact Or.inl (Y.cellPairPassMat_term U hxy hτ)
  · refine Or.inr ?_
    have e := Y.cellIdBlock_herm U' x
    unfold cellIdBlock cellReadBlock at e h
    rw [e]
    exact h x y hxy

/-- **The mirror probe separates the left points**: the blocks of its identity at pins with different left points
are orthogonal (Section 15: it is realized through the wire cut by the left position of the cell). -/
def MirrorCutL : Prop :=
  ∀ x y : oneSlotPt S, x.1 ≠ y.1 →
    Y.cellIdBlock (FreeMonoidalCategory.of (Sum.inr (Sum.inl true))) x *
      Y.cellIdBlock (FreeMonoidalCategory.of (Sum.inr (Sum.inl true))) y = 0

/-- **The left probe separates the right points**: the blocks of its identity at pins with different right points
are orthogonal (Section 15: it is realized through the wire cut by the right position of the cell). -/
def LeftCutR : Prop :=
  ∀ x y : oneSlotPt S, x.2 ≠ y.2 →
    Y.cellIdBlock (FreeMonoidalCategory.of (Sum.inr (Sum.inl false))) x *
      Y.cellIdBlock (FreeMonoidalCategory.of (Sum.inr (Sum.inl false))) y = 0

/-- **The blocks of the identity of the host letters `P_t P_f` are pin cuts.** -/
theorem cell_host_pin_cuts (hL : Y.MirrorCutL) (hR : Y.LeftCutR) : PinCuts (Y.cellIdBlock Y.jHostLetters) := by
  refine Y.cellPinCuts_of_orth _ fun τ τ' hne => ?_
  by_cases h1 : τ.1 = τ'.1
  · have h2 : τ.2 ≠ τ'.2 := fun h2 => hne (Prod.ext h1 h2)
    exact Y.cellIdBlock_tensor_orth_right _ _ h2 hR
  · exact Y.cellIdBlock_tensor_orth_left _ _ (hL τ τ' h1)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
