module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCarriedTensor
public import SymPlGH.Evaluation.Odd.Fine.SlotConjTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# Tensor products of maps carried to one position pair (Lemmas 15.17 and 13.25)

Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`),
Lemma 13.25 (the tensor rule), Lemma 13.27 (`α_g` moving factor `i` to `g_s(i)` is a unitary algebra automorphism,
and the passages of the frame intertwine it).

At a position pair `c` the slot exchange `α_c` moves through the compressed passage of every carrier, so the
conjugation by `α_c` commutes with both tensor rules; with the tensor rule at two position pairs
(`carriedAt_tensor_pairs`) the tensor product of maps carried to `c` is carried to `c`:

* `kronConj_rtensor_ltensor`: **the conjugation commutes with a right tensor rule after a left tensor rule**;
* `carriedAt_tensor`: **tensor products of maps carried to a position pair are carried to it**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Conj

variable {X Y₁ Y₁' Y₂ Y₂' : Type} [Fintype X] [DecidableEq X] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₁']
  [DecidableEq Y₁'] [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₂'] [DecidableEq Y₂']

/-- **The conjugation commutes with a right tensor rule after a left tensor rule**, through a passage that the
adjoint of the unitary moves through. -/
theorem kronConj_rtensor_ltensor {α : Matrix X X ℂ} (hu : αᴴ * α = 1) {c : Matrix (Y₁ × X) (X × Y₁) ℂ}
    (hc' : c * (αᴴ ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)) = ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ αᴴ) * c)
    (A : Matrix (X × Y₁') (X × Y₁) ℂ) (B : Matrix (X × Y₂') (X × Y₂) ℂ) :
    rtensorMat (kronConj α A) Y₂' * ltensorMat c (kronConj α B) =
      kronConj α (rtensorMat A Y₂' * ltensorMat c B) := by
  rw [kronConj_rtensor, kronConj_ltensor hc', ← kronConj_mul hu]

end Conj


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY


/-- **Tensor products of maps carried to a position pair are carried to it** (Lemmas 15.17 and 13.25). -/
theorem carriedAt_tensor {c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)} {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {g' : U' ⟶ W'} {h : UcY[c, U] ⟶ UcY[c, W]} {h' : UcY[c, U'] ⟶ UcY[c, W']}
    (hg : CarriedAt Y c g h) (hg' : CarriedAt Y c g' h') :
    CarriedAt Y c (g ⊗ₘ g') (h ⊗ₘ h') := by
  unfold CarriedAt
  refine eq_of_submatrix_equiv ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y W W').symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y U U').symm) ?_
  have hW := copyBaseEquiv_append_coords Y c W W'
  have hU := copyBaseEquiv_append_coords Y c U U'
  have b₁ : copyTransport Y (U := UcY[c, U ⊗ U']) (W := UcY[c, W ⊗ W']) (h ⊗ₘ h') =
      copyTransportE Y ((FAlphY).realize (h ⊗ₘ h').hom) := rfl
  have b₂ : copyTransport Y (h ⊗ₘ h') = copyTransportE Y ((FAlphY).realize (h ⊗ₘ h').hom) := rfl
  have L₁ := congrArg₂ (fun r s => (copyTransport Y (U := UcY[c, U ⊗ U']) (W := UcY[c, W ⊗ W'])
    (h ⊗ₘ h')).submatrix r s) hW hU
  have L₂ := congrArg (fun M => M.submatrix
      (Prod.map id (copyAppendEquiv Y UcY[c, W] UcY[c, W']).symm ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr
          (copyBaseEquiv Y c W').symm)))
      (Prod.map id (copyAppendEquiv Y UcY[c, U] UcY[c, U']).symm ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr
          (copyBaseEquiv Y c U').symm)))) (b₁.trans b₂.symm)
  have P := carriedAt_tensor_pairs Y hg hg'
  have R := kronConj_rtensor_ltensor (alpha_cellExch_adj_mul Y c)
    (Fine.slotAct_adj_pass (R := Y.O.res) (Fine.wordCar (PcY) ((CBaseY) U)) (cellExch Y c)) ((CTY) g) ((CTY) g')
  have cT := (congrArg (fun φ => (cellTransportE Y φ).submatrix
      (Prod.map id ((WAY) ((AlphY).rword W) ((AlphY).rword W')).symm)
      (Prod.map id ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm))
    (Detectors.Alpha.Realized.realize_tensor (AlphY) g.hom g'.hom)).trans (cellTransportE_appendIso_tensorHom' Y _ _)
  have cL := ltensor_eq_ltensorMat Y ((BWY) ((ExtCY).wordObj ((AlphY).rword U)))
    (cellTransportE Y ((AlphY).realize g'.hom))
  have cT' := cT.trans (congrArg (fun M => Fine.rtensor ((BWY) ((ExtCY).wordObj ((AlphY).rword W')))
    (cellTransportE Y ((AlphY).realize g.hom)) * M) cL)
  have K := kronConj_submatrix_words (Y.O.res.α (cellExch Y c)) (cellAppendEquiv Y W W').symm
    (cellAppendEquiv Y U U').symm ((CTY) (g ⊗ₘ g'))
  exact L₁.trans (L₂.trans (P.trans (R.trans ((congrArg (kronConj (Y.O.res.α (cellExch Y c))) cT'.symm).trans
    K.symm))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
