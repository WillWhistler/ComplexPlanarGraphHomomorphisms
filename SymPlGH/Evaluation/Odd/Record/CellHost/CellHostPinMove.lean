module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadPinPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadHostAssoc
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPinnedSquareLift
public import SymPlGH.Evaluation.Odd.Fine.AssocWhiskerBlock
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Chains.MidActRightComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block of an action out of a tensor word carries the passage of the pins (Lemmas 15.17 and 13.19)

Lemma 15.17 (old naturality), Lemma 13.19.

For an actual `g : Z ⊗ M ⟶ W` the block of its reading at a pin `r` commutes with the blocks of the passage of the
pins: `Bᵂ_(x r) g_r = g_r (∑_m B^Z_(m r) ⊗ B^M_(x m))`, the pins passing `Z` and then `M`
(`pairReadAll_samePin_tensor`). For a left action `A : Z ⊗ M ⟶ M` of any word `Z`, with `M`, `N` in the wire, the block
of `α⁻¹ ≫ (A ▷ N)` at a pin is the block of `A` beside the identity of `N` (`pairReadAll_assocWhisker_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY

/-- **The block of a left action on `M ⊗ N` through its first factor** (Lemmas 15.17 and 13.19): for actual
`A : Z ⊗ M ⟶ M`, any word `Z`, `M` and `N` in the wire, the entry of the reading of `α⁻¹ ≫ (A ▷ N)` at a pin is the
entry of the reading of `A` times the identity of the coordinates of `N`. -/
theorem pairReadAll_assocWhisker_entry {Z M N : Detectors.Alpha.AWords (LObjY)} (hM : cellWireWords Y M)
    (hN : cellWireWords Y N) {A : Z ⊗ M ⟶ M} (hA : A.hom ∈ (EActY).actual) (r : oneSlotPt S)
    (w : Fine.wordTy (YB) ((CBaseY) (M ⊗ N))) (k : Fine.wordTy (YB) ((CBaseY) Z))
    (v : Fine.wordTy (YB) ((CBaseY) (M ⊗ N))) :
    pairReadAll Y ((α_ Z M N).inv ≫ (A ▷ N)) (r, w) (r, (cellAppendEquiv Y Z (M ⊗ N)).symm (k, v)) =
      pairReadAll Y A (r, (cellAppendEquiv Y M N w).1)
          (r, (cellAppendEquiv Y Z M).symm (k, (cellAppendEquiv Y M N v).1)) *
        (if (cellAppendEquiv Y M N w).2 = (cellAppendEquiv Y M N v).2 then 1 else 0) := by
  have hα : ((α_ Z M N).inv).hom ∈ (EActY).actual := ChainData.associator_inv_actual (act := EActY) _ _ _
  have h1 := pairReadAll_comp Y (f := (α_ Z M N).inv) (g := A ▷ N) hα ((EActY).whiskerRight_mem _ hA)
  have h2 := pairReadAll_whiskerRight Y hA hN
  have h3 := pairReadAll_comp_associator_inv Y (g := 𝟙 (Z ⊗ (M ⊗ N)))
    ((EActY).id_mem (Detectors.Alpha.aread (LObjY) (Z ⊗ (M ⊗ N))))
  have h3' := (congrArg (pairReadAll Y) (Category.id_comp (α_ Z M N).inv)).symm.trans h3
  have h4 := pairReadAll_tensorHom Y (g := 𝟙 Z) (h := 𝟙 (M ⊗ N))
    ((EActY).id_mem (Detectors.Alpha.aread (LObjY) Z)) ((EActY).id_mem (Detectors.Alpha.aread (LObjY) (M ⊗ N)))
  simp only [pairReadAll_id_wire Y (show cellWireWords Y (M ⊗ N) from ⟨hM, hN⟩),
    Fine.ltensorMat_one _ (cellPairPassMat_unitary' Y Z), Matrix.one_mul, id_tensorHom_id] at h4
  have h5 := pairReadAll_mul_rtensor_id_lift Y (Wm := A) hM hA
  have e := Fine.assocWhisker_entry (cellAppendEquiv Y M N) (cellAppendEquiv Y Z M) (cellAppendEquiv Y (Z ⊗ M) N)
    (cellAppendEquiv Y Z (M ⊗ N)) _ _ _ _ _ _ h1 h2 h3' h4 h5 (pairReadAll_pinDiag' Y hA) r w k v
  exact e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
