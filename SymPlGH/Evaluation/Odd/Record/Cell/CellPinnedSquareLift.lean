module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCrossedRead
public import SymPlGH.Evaluation.Odd.Record.PinnedSquareRead
public import SymPlGH.Evaluation.Odd.Chains.MidActLeftComm
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRangePinNatural
public import SymPlGH.Evaluation.Odd.Fine.PinKernelTensorComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A square of the cell whiskered by a lift word, read at the pins (Lemmas 15.17 and 13.19)

Lemma 15.17 (the reading at the pairs of outer points; old naturality), Lemma 15.17 (an old passage
can move the points), Lemma 13.19.

For a word `Z` that is not a word in the wire (a lift word such as the host word of the vacua), the identity of `Z`
reads as the range projection `E = pairReadAll (𝟙 Z)`, not as `1`, and the reading of `Z ◁ θ` is
`ltensorMat c Θ · rtensorMat E` (`pairReadAll_whiskerLeft_lift`). The projection is natural for the passage of the
pins through `Z` (its blocks commute with the pin kernels, `pairReadAll_pinKernel_comm`), so `rtensorMat E` commutes
with `ltensorMat c Θ`; and a map out of `Z ⊗ V` with `V` in the wire absorbs `rtensorMat E`. Hence a square
`(Z ◁ θ) ≫ W = φ ≫ θ'` satisfies the same pinned law as for a word in the wire (`pairReadAll_square_pins_lift`):

  `∑ k, c̄((z, t), (s, k)) • (W_(s, k) θ_t) = ∑ k, c̄((z, t), (s, k)) • (φ ≫ θ')_(s, k)`,

and so does the left action of `Z` on `M ⊗ N` against the action in the middle (`pairReadAll_midTensor_pins_lift`).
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

/-- **A map whiskered on the left by any word reads by the left tensor rule after the reading of the identity of the
word** (Lemma 13.25): `pairReadAll (Z ◁ f) = ltensorMat c (pairReadAll f) · rtensorMat (pairReadAll (𝟙 Z))`, on the
pairs of coordinates of the two base words. -/
theorem pairReadAll_whiskerLeft_lift (Z : Detectors.Alpha.AWords (LObjY))
    {U V : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} (hf : f.hom ∈ (EActY).actual) :
    pairReadAll Y (Z ◁ f) =
      (Fine.ltensorMat (cellPairPassMat Y Z) (pairReadAll Y f) *
        Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) U))).submatrix
        (Prod.map id (cellAppendEquiv Y Z V)) (Prod.map id (cellAppendEquiv Y Z U)) := by
  have h := pairReadAll_tensorHom Y (g := 𝟙 Z) ((EActY).id_mem (Detectors.Alpha.aread (LObjY) Z)) hf
  simp only [id_tensorHom] at h
  rw [← h, Matrix.submatrix_submatrix]
  ext ⟨a, x⟩ ⟨a', y⟩
  simp

/-- **The reading of `Z ◁ θ` after `W`, for any word `Z`** (Lemmas 15.17 and 13.25): the reading of
`θ` carried past `Z`,
followed by the reading of the identity of `Z`, on the coordinates of `Z` split off. -/
theorem pairReadAll_whiskerLeft_comp_lift {Z U V V' : Detectors.Alpha.AWords (LObjY)}
    {θ : U ⟶ V} (hθ : θ.hom ∈ (EActY).actual) {Wm : Z ⊗ V ⟶ V'} (hW : Wm.hom ∈ (EActY).actual) :
    (pairReadAll Y Wm).submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm) *
        (Fine.ltensorMat (cellPairPassMat Y Z) (pairReadAll Y θ) *
          Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) U))) =
      (pairReadAll Y ((Z ◁ θ) ≫ Wm)).submatrix id (Prod.map id (cellAppendEquiv Y Z U).symm) := by
  have hL := pairReadAll_whiskerLeft_lift Y Z hθ
  have hm : (Z ◁ θ).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hθ
  have hC := pairReadAll_comp Y hm hW
  have g := Fine.submatrix_prodMap_mul (pairReadAll Y Wm)
    (Fine.ltensorMat (cellPairPassMat Y Z) (pairReadAll Y θ) *
      Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) U)))
    (cellAppendEquiv Y Z V) (cellAppendEquiv Y Z U)
  exact g.trans (congrArg (fun M => M.submatrix id (Prod.map id (cellAppendEquiv Y Z U).symm))
    (hC.trans (congrArg (pairReadAll Y Wm * ·) hL)).symm)

/-- **A map out of `Z ⊗ V`, `V` in the wire, absorbs the reading of the identity of `Z`** (Lemma 15.17): its reading
times `rtensorMat (pairReadAll (𝟙 Z))` is its reading. -/
theorem pairReadAll_mul_rtensor_id_lift {Z V V' : Detectors.Alpha.AWords (LObjY)} (hV : cellWireWords Y V)
    {Wm : Z ⊗ V ⟶ V'} (hW : Wm.hom ∈ (EActY).actual) :
    (pairReadAll Y Wm).submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm) *
        Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) V)) =
      (pairReadAll Y Wm).submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm) := by
  have h := pairReadAll_tensorHom Y (g := 𝟙 Z) (h := 𝟙 V) ((EActY).id_mem (Detectors.Alpha.aread (LObjY) Z))
    ((EActY).id_mem (Detectors.Alpha.aread (LObjY) V))
  simp only [pairReadAll_id_wire Y hV, Fine.ltensorMat_one _ (cellPairPassMat_unitary' Y Z), Matrix.one_mul,
    id_tensorHom_id] at h
  have hc := pairReadAll_comp Y (f := 𝟙 (Z ⊗ V)) (g := Wm)
    ((EActY).id_mem (Detectors.Alpha.aread (LObjY) (Z ⊗ V))) hW
  have hc' : pairReadAll Y Wm = pairReadAll Y Wm * pairReadAll Y (𝟙 (Z ⊗ V)) :=
    (congrArg (pairReadAll Y) (Category.id_comp Wm)).symm.trans hc
  have hm := Matrix.submatrix_mul_equiv (pairReadAll Y Wm) (pairReadAll Y (𝟙 (Z ⊗ V))) id
    ((Equiv.refl _).prodCongr (cellAppendEquiv Y Z V).symm) (Prod.map id (cellAppendEquiv Y Z V).symm)
  exact (congrArg ((pairReadAll Y Wm).submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm) * ·) h.symm).trans
    (hm.trans (congrArg (fun M => M.submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm)) hc'.symm))

/-- **A square of the cell whiskered by any word, read at the pins** (Lemmas 15.17 and 13.19): for actual
maps with `(Z ◁ θ) ≫ W = φ ≫ θ'` and `V` (the target of `θ`) a word in the wire, at the pin `s`, the coordinate `z`
of `Z` and the pin `t`, `∑ k, c̄((z, t), (s, k)) • (W_(s, k) θ_t) = ∑ k, c̄((z, t), (s, k)) • (φ ≫ θ')_(s, k)`.
The word `Z` need not be in the wire: the reading of its identity is natural for the passage of the pins and is
absorbed by `W`. -/
theorem pairReadAll_square_pins_lift {Z U V U' V' : Detectors.Alpha.AWords (LObjY)} (hV : cellWireWords Y V)
    {θ : U ⟶ V} (hθ : θ.hom ∈ (EActY).actual) {Wm : Z ⊗ V ⟶ V'} (hW : Wm.hom ∈ (EActY).actual)
    {φ : Z ⊗ U ⟶ U'} (hφ : φ.hom ∈ (EActY).actual) {θ' : U' ⟶ V'} (hθ' : θ'.hom ∈ (EActY).actual)
    (hsq : (Z ◁ θ) ≫ Wm = φ ≫ θ') (s : oneSlotPt S) (z : Fine.wordTy (YB) ((CBaseY) Z)) (t : oneSlotPt S) :
    ∑ k, star (cellPairPassMat Y Z (z, t) (s, k)) •
        ((Matrix.of fun w y' => pairReadAll Y Wm (s, w) (s, (cellAppendEquiv Y Z V).symm (k, y'))) *
          Matrix.of fun y' y => pairReadAll Y θ (t, y') (t, y) :
            Matrix (Fine.wordTy (YB) ((CBaseY) V')) (Fine.wordTy (YB) ((CBaseY) U)) ℂ) =
      ∑ k, star (cellPairPassMat Y Z (z, t) (s, k)) •
        Matrix.of fun w y => pairReadAll Y (φ ≫ θ') (s, w) (s, (cellAppendEquiv Y Z U).symm (k, y)) := by
  have hA := pairReadAll_whiskerLeft_comp_lift Y hθ hW
  rw [hsq] at hA
  have hB := pairReadAll_mul_rtensor_id_lift Y hV hW
  have hId : (𝟙 Z : Z ⟶ Z).hom ∈ (EActY).actual := (EActY).id_mem (Detectors.Alpha.aread (LObjY) Z)
  have hcomm := Fine.rtensorMat_mul_ltensorMat_comm (cellPairPassMat Y Z) (pairReadAll Y θ)
    (pairReadAll Y (𝟙 Z)) (pairReadAll_pinDiag' Y hθ) (pairReadAll_pinDiag' Y hId)
    (pairReadAll_pinKernel_comm Y hId)
  have h := Fine.mul_eq_of_absorb _ _ _ _ _ hB hcomm hA
  have hc := (EActY).comp_mem hφ hθ'
  exact Fine.pinned_square_blocks (cellPairPassMat Y Z) (cellPairPassMat_unitary Y Z) _ _ _
    (fun a a' w u ha => pairReadAll_pinDiag' Y hW a a' w _ ha) (pairReadAll_pinDiag' Y hθ)
    (fun a a' w u ha => pairReadAll_pinDiag' Y hc a a' w _ ha) h s z t

end RNatCell

end SymPlGH.Evaluation.Odd.Record
