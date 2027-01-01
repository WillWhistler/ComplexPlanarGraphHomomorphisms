module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreJLegQZ
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBundles
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActPinSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin block of the copied pair collapses the action in the middle to its pin (Lemma 15.17)

Lemma 15.17.

The right leg cut to the copied pin pair at a pin `s` is the block `B_(t₀ s)` of the passage of the pins through `Wᵛ`
times the reading of the leg (`cellMidR_eq_block_mul`), and the blocks of a row of that passage are orthogonal
projections. So the block `B_(t₀ t)` beside the identity collapses the action in the middle at the pin `s` to the pin
`t` (`RNatCell.pinBlock_mul_cellMidAct`): identification (b) of the slice identity of Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped Kronecker in
/-- Under orthogonal row projections, `(B_t ⊗ 1) ((B_s M) ⊗ u) = [s = t] (B_s M) ⊗ u`. -/
theorem rowBlock_kron_collapse {C Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    [DecidableEq C] (B : C → Matrix Y₁ Y₁ ℂ) (hrow : ∀ b c, B b * B c = if b = c then B b else 0) (t s : C)
    (M : Matrix Y₁ Y₁ ℂ) (u : Matrix Y₂ Y₂ ℂ) :
    (B t ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * ((B s * M) ⊗ₖ u) = if s = t then (B s * M) ⊗ₖ u else 0 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hrow]
  by_cases h : t = s
  · subst h
    simp
  · have h' : ¬ s = t := fun e => h e.symm
    simp only [h, h', ite_false, Matrix.zero_mul, Matrix.zero_kronecker]

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.YB Notation.CBaseY Notation.AlphY Notation.PosEY

/-- **The pin block of the copied pair collapses the action in the middle to its pin** (Lemma 15.17):
`(B_(t₀ t) ⊗ 1) Act_(s, w) = [s = t] Act_(t, w)`. -/
theorem pinBlock_mul_cellMidAct {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom) (t s : oneSlotPt S)
    (w : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (X₁ ⊗ X₂))) :
    (cellWvPinBlock Y (cellPairPt S) t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        cellMidAct Y r l (s, w) = if s = t then cellMidAct Y r l (t, w) else 0 := by
  have hrow : ∀ a b c, cellWvPinBlock Y a b * cellWvPinBlock Y a c =
      if b = c then cellWvPinBlock Y a b else 0 := by
    intro a b c
    rw [Matrix.submatrix_mul_equiv, (cellPairPassMat_magic Y (cellWv Y)).rowProduct a b c]
    split_ifs <;> simp
  have e1 := cellMidAct_eq Y h₁ h₂ hr hl hz (s, w)
  have e2 := cellMidAct_eq Y h₁ h₂ hr hl hz (t, w)
  have m1 := cellMidR_eq_block_mul Y r s (cellMidE Y X₁ X₂ (s, w)).1.2
  have k := rowBlock_kron_collapse (cellWvPinBlock Y (cellPairPt S)) (hrow (cellPairPt S)) t s
    (Matrix.of fun y' y => pairReadAll Y r (s, (cellWireLetterEquiv Y true).symm y')
      (s, (cellAppendEquiv Y (cellWv Y) X₁).symm ((cellWireLetterEquiv Y true).symm y,
        (cellMidE Y X₁ X₂ (s, w)).1.2)))
    (cellMidL Y l (cellMidE Y X₁ X₂ (s, w)).2)
  rw [← m1] at k
  by_cases h : s = t
  · subst h
    simp only [ite_true] at k ⊢
    kernel_exact (congrArg (fun M => (cellWvPinBlock Y (cellPairPt S) s ⊗ₖ
      (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * M) e1).trans (k.trans e1.symm)
  · simp only [h, ite_false] at k ⊢
    kernel_exact (congrArg (fun M => (cellWvPinBlock Y (cellPairPt S) t ⊗ₖ
      (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * M) e1).trans k

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- An old code passes the first letter of the pair `0` as it passes the dual wire letter `l(L, −1)`. -/
alias pairFirst_zero_pass_inl := SymPlGH.Evaluation.Odd.Record.RNatCell.jPairFirst_pass_inl

/-- **The head slices of the two old codes at their copied points on the first fused letter are the adjoint pin block
of the copied pair through `Wᵛ`** (Lemma 15.17; identification (b) of Lemma 15.17):
`α_(t₁)† β_(t₂)† = B_(t₀ t)† ⊗ 1`. -/
theorem headSlices_zero_eq_pinBlock (t : oneSlotPt S) :
    (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ =
      (cellWvPinBlock Y (cellPairPt S) t)ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  rw [ResolvedChargedData.headAction, ResolvedChargedData.headAction]
  erw [placeSlice_copyRowAction, placeSlice_copyRowAction]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, pairFirst_zero_pass_inl,
    pairFirst_zero_pass_inl]
  congr 1
  rw [← Matrix.conjTranspose_mul]
  congr 1
  have hc := outer_blocks_commute (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))
    (copiedPt S false) t.1 (copiedPt S true) t.2
  erw [← hc]
  ext i j
  simp only [cellWvPinBlock, Matrix.submatrix_apply]
  rw [show cellPairPassMat Y (cellWv Y) = _ from cellPairPassMat_letter Y true]
  simp only [passageBlock, Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply, ite_true]
  rfl

/-- **The head slices of the old codes at the pin `t` collapse the action in the middle to `t`** (Lemma 15.17;
identification (b)): `α_(t₁)† β_(t₂)† Act_(s, w) = [s = t] Act_(t, w)` on the first fused letter. -/
theorem headSlices_mul_cellMidAct {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom) (t s : oneSlotPt S)
    (w : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (X₁ ⊗ X₂))) :
    (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ *
        cellMidAct Y r l (s, w) = if s = t then cellMidAct Y r l (t, w) else 0 := by
  rw [headSlices_zero_eq_pinBlock Y L t, cellWvPinBlock_conjTranspose]
  exact pinBlock_mul_cellMidAct Y h₁ h₂ hr hl hz t s w

end RNatCell

end SymPlGH.Evaluation.Odd.Record
