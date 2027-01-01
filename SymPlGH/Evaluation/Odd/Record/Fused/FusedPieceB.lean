module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairPiece
public import SymPlGH.Evaluation.Odd.Record.ActualOverField
public import SymPlGH.Evaluation.Odd.Record.RealizedOrbitSum
public import SymPlGH.Evaluation.Odd.Record.ChainRealizationWords
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassTie
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Odd.Structure.CornerIdentityWire
public import SymPlGH.Evaluation.Odd.Fine.OldOpeningReindex
public import SymPlGH.Evaluation.Odd.Record.ExtendedCodes
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreStrandPassages
public import SymPlGH.Evaluation.Odd.Fine.JunctionCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pieces over the fused letters at the fused datum (Lemmas 15.17 and 15.23)

Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`) and Lemma 15.23.

At the whole old reference (the corner `1` of the joint old opening `O`), the piece over the fused letter of each shore
at the cell (`leftPiece`, `rightPiece`) is read on the opening of the carrier of the pair word of the fused letter of the
fused datum over the extended family (`pieceMap`): the word `[b, b̄]` of the fused letter is the word
`[Vᵛ, V, Vᵛ, V]` of the left shore, `[V_(R,1), V_(R,-1), V_(R,1), V_(R,-1)]` of the mirror shore, and the old codes pass
its carrier as the base letters (`restrictSorts_pairWordCarrier_left`, `_right`). The map is idempotent, self-adjoint,
fixed by the slot twists of the permutations fixing the cell, its twists for permutations moving the cell differently
are orthogonal (the position of the cell cuts it after its first letter, `cellPos_eq_centralUnit`), and it is defined over
the field of the record: the inputs of the orbit sum `fusedCellOrbitSum` (Lemma 15.17).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Whole

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- **The whole reference passes every carrier.** -/
theorem cpass_whole {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    CPass R (1 : Matrix (Fin k) (Fin k) ℂ) P := by
  unfold CPass PassesCarrier
  rw [conjTranspose_one, Matrix.mul_one, openedRight_one R.specialDaggerFrobenius (R.compPass_unitary' _).1,
    one_kronecker_one]

end Whole

section Carriers

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} (N : NewCodes S)

variable {N} {k' : ℕ} {n : ℕ} {sort : Fin (n + 2) → Bool} {M' : ℕ} {new : Fin M' → Bool ⊕ N.τ}
  {R' : N.family.SlotResolution (extSort (Sum.inl ∘ sort) M' new) k'}
  (X : ChargedInputData D period R' N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd')
  (E : X.ExtendedReaders)

end Carriers

section Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  {N : NewCodes S} {k' : ℕ} {n : ℕ} {sort : Fin (n + 2) → Bool} {M' : ℕ} {new : Fin M' → Bool ⊕ N.τ}
  {R' : N.family.SlotResolution (extSort (Sum.inl ∘ sort) M' new) k'}
  (X : ChargedInputData D period R' N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd')
  (E : X.ExtendedReaders)

end Record

section Positions

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (O : OuterOpening S.outer) (N : NewCodes S)

end Positions

section Maps

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (O : OuterOpening S.outer) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
    (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)))
  {N : NewCodes S} {k' : ℕ} {M' : ℕ} {new : Fin M' → Bool ⊕ N.τ}
  {R' : N.family.SlotResolution (extSort (Sum.inl ∘ O.sort) M' new) k'}
  (X : ChargedInputData D period R' N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd')
  (E : X.ExtendedReaders) (hper : 1 < period)

include roots in
/-- The incidences of the fine base letters are over the field of the presentation. -/
theorem matOverL_shoreFine_J :
    ∀ b, MatOverL D.presentation.field (shoreFine M xfer (rightFine M xfer) b).J
  | false => matOverL_fineIncidence_of_roots S.charts.right roots
  | true => matOverL_fineIncidence_of_roots S.charts.left roots

section Pieces

end Pieces

end Maps

end SymPlGH.Evaluation.Odd.Record
