module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMaps
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyAssoc
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# Tensor products, whiskerings and associators of maps carried to the pair of the cell (Lemmas 15.17 and 13.19)

Lemma 15.17 (F_R(X_) is the direct sum over the position pairs c of the transported X^c),
Lemma 13.19 (successive tensorators agree by associativity), Lemma 13.25 (the tensor rule).

At the pair of the cell `c₀` the carried relation `CarriedAt c₀ g h` is the equality of the transports of `h` and `g`
on the identified coordinates (`carriedAt_pair₀_iff`). It is closed under the structural operations:

* `carriedAt_pair₀_tensor`: **tensor products of carried maps are carried** (the tensor rule on both sides, with the
  coordinates of a carried tensor product the pairs of the coordinates of the factors);
* `carriedAt_pair₀_whiskerLeft`, `carriedAt_pair₀_whiskerRight`: whiskerings, given the carried identity of the
  whiskering word;
* `carriedAt_pair₀_associator_inv_comp`, `carriedAt_pair₀_associator_hom_comp`: **a carried map after an associator
  of the carried words is carried by the map after the associator of the words of the cell**; the reassociation of
  the coordinates commutes with the identification of the coordinates (`copyBaseEquiv_assoc_symm_apply`,
  `copyBaseEquiv_assoc_inv_apply`, from the generic `assoc_chain_compat`).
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

section Generic

/-- The conjugation by a matrix equal to the identity on the reference is the identity. -/
theorem kronConj_of_eq_one {X W V : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] {α : Matrix X X ℂ} (h : α = 1) (M : Matrix (X × W) (X × V) ℂ) : kronConj α M = M := by
  subst h
  unfold kronConj
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Reassociations of coordinates through comparisons of pairs commute with bijections commuting with the
comparisons.** -/
theorem assoc_chain_compat {X₁ X₂₃ X₁₂ X A B Cc Y₁ Y₂₃ Y₁₂ Y' A' B' C' : Type} (a₁ : X₁ ≃ A × X₂₃)
    (a₂₃ : X₂₃ ≃ B × Cc) (a₁₂ : X₁₂ ≃ A × B) (a : X ≃ X₁₂ × Cc) (b₁ : Y₁ ≃ A' × Y₂₃) (b₂₃ : Y₂₃ ≃ B' × C')
    (b₁₂ : Y₁₂ ≃ A' × B') (b : Y' ≃ Y₁₂ × C') (φ₁ : Y₁ ≃ X₁) (φ₂₃ : Y₂₃ ≃ X₂₃) (φ₁₂ : Y₁₂ ≃ X₁₂) (φ : Y' ≃ X)
    (φA : A' ≃ A) (φB : B' ≃ B) (φC : C' ≃ Cc) (h₁ : ∀ x, a₁ (φ₁ x) = Prod.map φA φ₂₃ (b₁ x))
    (h₂₃ : ∀ x, a₂₃ (φ₂₃ x) = Prod.map φB φC (b₂₃ x)) (h₁₂ : ∀ x, a₁₂.symm (φA x.1, φB x.2) = φ₁₂ (b₁₂.symm x))
    (h : ∀ x, a.symm (φ₁₂ x.1, φC x.2) = φ (b.symm x)) (x : Y₁) :
    a.symm ((a₁₂.symm.prodCongr (Equiv.refl Cc)) ((Equiv.prodAssoc A B Cc).symm
        (((Equiv.refl A).prodCongr a₂₃) (a₁ (φ₁ x))))) =
      φ (b.symm ((b₁₂.symm.prodCongr (Equiv.refl C')) ((Equiv.prodAssoc A' B' C').symm
        (((Equiv.refl A').prodCongr b₂₃) (b₁ x))))) := by
  rw [h₁]
  rcases b₁ x with ⟨p, y⟩
  simp only [Prod.map, Equiv.prodCongr_apply, Equiv.coe_refl, id, Equiv.prodAssoc_symm_apply]
  rw [h₂₃]
  rcases b₂₃ y with ⟨q, z⟩
  simp only [Prod.map]
  rw [h₁₂ (p, q), h ((b₁₂.symm (p, q)), z)]

/-- The reassociation of the coordinates through comparisons of pairs, read through the inverse bijections. -/
theorem assoc_chain_compat_symm {X₁ X₂₃ X₁₂ X A B Cc Y₁ Y₂₃ Y₁₂ Y' A' B' C' : Type} (a₁ : X₁ ≃ A × X₂₃)
    (a₂₃ : X₂₃ ≃ B × Cc) (a₁₂ : X₁₂ ≃ A × B) (a : X ≃ X₁₂ × Cc) (b₁ : Y₁ ≃ A' × Y₂₃) (b₂₃ : Y₂₃ ≃ B' × C')
    (b₁₂ : Y₁₂ ≃ A' × B') (b : Y' ≃ Y₁₂ × C') (φ₁ : Y₁ ≃ X₁) (φ₂₃ : Y₂₃ ≃ X₂₃) (φ₁₂ : Y₁₂ ≃ X₁₂) (φ : Y' ≃ X)
    (φA : A' ≃ A) (φB : B' ≃ B) (φC : C' ≃ Cc) (h₁ : ∀ x, a₁ (φ₁ x) = Prod.map φA φ₂₃ (b₁ x))
    (h₂₃ : ∀ x, a₂₃ (φ₂₃ x) = Prod.map φB φC (b₂₃ x)) (h₁₂ : ∀ x, a₁₂.symm (φA x.1, φB x.2) = φ₁₂ (b₁₂.symm x))
    (h : ∀ x, a.symm (φ₁₂ x.1, φC x.2) = φ (b.symm x)) (y : X₁) :
    b.symm ((b₁₂.symm.prodCongr (Equiv.refl C')) ((Equiv.prodAssoc A' B' C').symm
        (((Equiv.refl A').prodCongr b₂₃) (b₁ (φ₁.symm y))))) =
      φ.symm (a.symm ((a₁₂.symm.prodCongr (Equiv.refl Cc)) ((Equiv.prodAssoc A B Cc).symm
        (((Equiv.refl A).prodCongr a₂₃) (a₁ y))))) := by
  have e := assoc_chain_compat a₁ a₂₃ a₁₂ a b₁ b₂₃ b₁₂ b φ₁ φ₂₃ φ₁₂ φ φA φB φC h₁ h₂₃ h₁₂ h (φ₁.symm y)
  rw [Equiv.apply_symm_apply] at e
  rw [e, Equiv.symm_apply_apply]

/-- The inverse reassociation of the coordinates through comparisons of pairs commutes with the bijections. -/
theorem assoc_chain_compat_inv {X₁ X₂₃ X₁₂ X A B Cc Y₁ Y₂₃ Y₁₂ Y' A' B' C' : Type} (a₁ : X₁ ≃ A × X₂₃)
    (a₂₃ : X₂₃ ≃ B × Cc) (a₁₂ : X₁₂ ≃ A × B) (a : X ≃ X₁₂ × Cc) (b₁ : Y₁ ≃ A' × Y₂₃) (b₂₃ : Y₂₃ ≃ B' × C')
    (b₁₂ : Y₁₂ ≃ A' × B') (b : Y' ≃ Y₁₂ × C') (φ₁ : Y₁ ≃ X₁) (φ₂₃ : Y₂₃ ≃ X₂₃) (φ₁₂ : Y₁₂ ≃ X₁₂) (φ : Y' ≃ X)
    (φA : A' ≃ A) (φB : B' ≃ B) (φC : C' ≃ Cc) (h₁ : ∀ x, a₁ (φ₁ x) = Prod.map φA φ₂₃ (b₁ x))
    (h₂₃ : ∀ x, a₂₃ (φ₂₃ x) = Prod.map φB φC (b₂₃ x)) (h₁₂ : ∀ x, a₁₂.symm (φA x.1, φB x.2) = φ₁₂ (b₁₂.symm x))
    (h : ∀ x, a.symm (φ₁₂ x.1, φC x.2) = φ (b.symm x)) (z : X) :
    (b₁.trans (((Equiv.refl A').prodCongr b₂₃).trans ((Equiv.prodAssoc A' B' C').symm.trans
        ((b₁₂.symm.prodCongr (Equiv.refl C')).trans b.symm)))).symm (φ.symm z) =
      φ₁.symm ((a₁.trans (((Equiv.refl A).prodCongr a₂₃).trans ((Equiv.prodAssoc A B Cc).symm.trans
        ((a₁₂.symm.prodCongr (Equiv.refl Cc)).trans a.symm)))).symm z) := by
  have e := assoc_chain_compat a₁ a₂₃ a₁₂ a b₁ b₂₃ b₁₂ b φ₁ φ₂₃ φ₁₂ φ φA φB φC h₁ h₂₃ h₁₂ h
    (φ₁.symm ((a₁.trans (((Equiv.refl A).prodCongr a₂₃).trans ((Equiv.prodAssoc A B Cc).symm.trans
      ((a₁₂.symm.prodCongr (Equiv.refl Cc)).trans a.symm)))).symm z))
  rw [Equiv.apply_symm_apply] at e
  have e₂ := e.symm.trans (Equiv.apply_symm_apply (a₁.trans (((Equiv.refl A).prodCongr a₂₃).trans
    ((Equiv.prodAssoc A B Cc).symm.trans ((a₁₂.symm.prodCongr (Equiv.refl Cc)).trans a.symm)))) z)
  exact (Equiv.symm_apply_eq _).mpr ((Equiv.eq_symm_apply φ).mpr e₂).symm

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY

/-- **Maps carried to the pair of the cell tensor** (Lemmas 15.17 and 13.25): the tensor product of maps carried to
the pair of the cell carries the tensor product. -/
theorem carriedAt_pair₀_tensor {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {g' : U' ⟶ W'}
    {h : UcY[cellPair₀ Y, U] ⟶ UcY[cellPair₀ Y, W]} {h' : UcY[cellPair₀ Y, U'] ⟶ UcY[cellPair₀ Y, W']}
    (hg : CarriedAt Y (cellPair₀ Y) g h) (hg' : CarriedAt Y (cellPair₀ Y) g' h') :
    CarriedAt Y (cellPair₀ Y) (g ⊗ₘ g') (h ⊗ₘ h') := by
  refine (carriedAt_pair₀_iff Y (g ⊗ₘ g') (h ⊗ₘ h')).mpr ?_
  refine eq_of_submatrix_equiv ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y W W').symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y U U').symm) ?_
  have hW := copyBaseEquiv_append_coords Y (cellPair₀ Y) W W'
  have hU := copyBaseEquiv_append_coords Y (cellPair₀ Y) U U'
  have b₁ : copyTransport Y (U := UcY[cellPair₀ Y, U ⊗ U']) (W := UcY[cellPair₀ Y, W ⊗ W']) (h ⊗ₘ h') =
      copyTransportE Y ((FAlphY).realize (h ⊗ₘ h').hom) := rfl
  have b₂ : copyTransport Y (h ⊗ₘ h') = copyTransportE Y ((FAlphY).realize (h ⊗ₘ h').hom) := rfl
  have L₁ := congrArg₂ (fun r c => (copyTransport Y (U := UcY[cellPair₀ Y, U ⊗ U']) (W := UcY[cellPair₀ Y, W ⊗ W'])
    (h ⊗ₘ h')).submatrix r c) hW hU
  have L₂ := congrArg (fun M => M.submatrix
      (Prod.map id (copyAppendEquiv Y UcY[cellPair₀ Y, W] UcY[cellPair₀ Y, W']).symm ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) W).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) W').symm)))
      (Prod.map id (copyAppendEquiv Y UcY[cellPair₀ Y, U] UcY[cellPair₀ Y, U']).symm ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) U).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) U').symm)))) (b₁.trans b₂.symm)
  have P := carriedAt_tensor_pairs Y hg hg'
  have R := congrArg₂ (fun A B => rtensorMat A (Fine.wordTy (YB) ((CBaseY) W')) *
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι) B)
    (kronConj_of_eq_one (alpha_cellExch_pair₀ Y) ((CTY) g)) (kronConj_of_eq_one (alpha_cellExch_pair₀ Y) ((CTY) g'))
  have cT := (congrArg (fun φ => (cellTransportE Y φ).submatrix
      (Prod.map id ((WAY) ((AlphY).rword W) ((AlphY).rword W')).symm)
      (Prod.map id ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm))
    (Detectors.Alpha.Realized.realize_tensor (AlphY) g.hom g'.hom)).trans (cellTransportE_appendIso_tensorHom' Y _ _)
  have cL := ltensor_eq_ltensorMat Y ((BWY) ((ExtCY).wordObj ((AlphY).rword U)))
    (cellTransportE Y ((AlphY).realize g'.hom))
  have cT' := cT.trans (congrArg (fun M => Fine.rtensor ((BWY) ((ExtCY).wordObj ((AlphY).rword W')))
    (cellTransportE Y ((AlphY).realize g.hom)) * M) cL)
  exact L₁.trans (L₂.trans (P.trans (R.trans cT'.symm)))

/-- The inverse coordinates of a carried tensor product, at a pair of coordinates of the factors at the cell. -/
theorem cellAppendEquiv_symm_copyBase (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U U' : Detectors.Alpha.AWords (LObjY))
    (p : Fine.wordTy (YB) (copyBase Y UcY[c, U]) × Fine.wordTy (YB) (copyBase Y UcY[c, U'])) :
    (cellAppendEquiv Y U U').symm (copyBaseEquiv Y c U p.1, copyBaseEquiv Y c U' p.2) =
      copyBaseEquiv Y c (U ⊗ U') ((copyAppendEquiv Y UcY[c, U] UcY[c, U']).symm p) := by
  rw [Equiv.symm_apply_eq, copyBaseEquiv_append, Equiv.apply_symm_apply]
  rfl

/-- **The comparison of `U (V W)` with `(U V) W` at the cell, read on the coordinates of the carried words, is the
comparison of the carried words.** -/
theorem copyBaseEquiv_assoc_symm_apply (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U V W : Detectors.Alpha.AWords (LObjY))
    (y : Fine.wordTy (YB) ((CBaseY) (U ⊗ (V ⊗ W)))) :
    (copyAppendEquiv Y UcY[c, U ⊗ V] UcY[c, W]).symm
        (((copyAppendEquiv Y UcY[c, U] UcY[c, V]).symm.prodCongr (Equiv.refl _))
          ((Equiv.prodAssoc _ _ _).symm (((Equiv.refl _).prodCongr (copyAppendEquiv Y UcY[c, V] UcY[c, W]))
            (copyAppendEquiv Y UcY[c, U] UcY[c, V ⊗ W] ((copyBaseEquiv Y c (U ⊗ (V ⊗ W))).symm y))))) =
      (copyBaseEquiv Y c ((U ⊗ V) ⊗ W)).symm ((cellAppendEquiv Y (U ⊗ V) W).symm
        (((cellAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)) ((Equiv.prodAssoc _ _ _).symm
          (((Equiv.refl _).prodCongr (cellAppendEquiv Y V W)) (cellAppendEquiv Y U (V ⊗ W) y))))) :=
  assoc_chain_compat_symm (cellAppendEquiv Y U (V ⊗ W)) (cellAppendEquiv Y V W) (cellAppendEquiv Y U V)
    (cellAppendEquiv Y (U ⊗ V) W) (copyAppendEquiv Y UcY[c, U] UcY[c, V ⊗ W])
    (copyAppendEquiv Y UcY[c, V] UcY[c, W]) (copyAppendEquiv Y UcY[c, U] UcY[c, V])
    (copyAppendEquiv Y UcY[c, U ⊗ V] UcY[c, W]) (copyBaseEquiv Y c (U ⊗ (V ⊗ W))) (copyBaseEquiv Y c (V ⊗ W))
    (copyBaseEquiv Y c (U ⊗ V)) (copyBaseEquiv Y c ((U ⊗ V) ⊗ W)) (copyBaseEquiv Y c U) (copyBaseEquiv Y c V)
    (copyBaseEquiv Y c W) (copyBaseEquiv_append Y c U (V ⊗ W)) (copyBaseEquiv_append Y c V W)
    (cellAppendEquiv_symm_copyBase Y c U V) (cellAppendEquiv_symm_copyBase Y c (U ⊗ V) W) y

set_option maxHeartbeats 230000 in
/-- **A map carried to the pair of the cell, after the inverse associator** (Lemmas 15.17 and 13.19): the inverse
associator of the carried words carries the inverse associator of the words of the cell. -/
theorem carriedAt_pair₀_associator_inv_comp {U V W Z : Detectors.Alpha.AWords (LObjY)} {g : (U ⊗ V) ⊗ W ⟶ Z}
    {h : UcY[cellPair₀ Y, (U ⊗ V) ⊗ W] ⟶ UcY[cellPair₀ Y, Z]} (hg : CarriedAt Y (cellPair₀ Y) g h) :
    CarriedAt Y (cellPair₀ Y) ((α_ U V W).inv ≫ g)
      ((α_ UcY[cellPair₀ Y, U] UcY[cellPair₀ Y, V] UcY[cellPair₀ Y, W]).inv ≫ h) := by
  refine (carriedAt_pair₀_iff Y _ _).mpr ?_
  have hg₀ := (carriedAt_pair₀_iff Y g h).mp hg
  have r := Detectors.Alpha.Realized.realize_associator_inv_comp (FAlphY) (U := UcY[cellPair₀ Y, U])
    (V := UcY[cellPair₀ Y, V]) (W := UcY[cellPair₀ Y, W]) (Z := UcY[cellPair₀ Y, Z]) h.hom
  have kc := eq_submatrix_of_eq_mul _ ((congrArg (copyTransportE Y) r).trans (copyTransportE_comp Y _ _))
    (copyTransportE_assocWordIso Y _ _ _)
  have rc := Detectors.Alpha.Realized.realize_associator_inv_comp (AlphY) (U := U) (V := V) (W := W) (Z := Z) g.hom
  have kl := eq_submatrix_of_eq_mul _ ((congrArg (cellTransportE Y) rc).trans (cellTransportE_comp Y _ _))
    (cellTransportE_assocWordIso Y _ _ _)
  have fe := copyBaseEquiv_assoc_symm_apply Y (cellPair₀ Y) U V W
  have L₁ := congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
    (copyBaseEquiv Y (cellPair₀ Y) Z).symm) ((Equiv.refl (Fin Y.O.k)).prodCongr
      (copyBaseEquiv Y (cellPair₀ Y) (U ⊗ (V ⊗ W))).symm)) kc
  have fe₂ : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocEquiv Y ((FAlphY).rword UcY[cellPair₀ Y, U])
      ((FAlphY).rword UcY[cellPair₀ Y, V]) ((FAlphY).rword UcY[cellPair₀ Y, W]))) ∘
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) (U ⊗ (V ⊗ W))).symm) =
    ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) ((U ⊗ V) ⊗ W)).symm) ∘
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((cellAppendEquiv Y U (V ⊗ W)).trans (((Equiv.refl _).prodCongr
        (cellAppendEquiv Y V W)).trans ((Equiv.prodAssoc _ _ _).symm.trans
          (((cellAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans (cellAppendEquiv Y (U ⊗ V) W).symm))))) :=
    funext fun p => Prod.ext rfl (fe p.2)
  have L₂ := congrArg (fun f => (copyTransportE Y ((FAlphY).realize h.hom)).submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) Z).symm) f) fe₂
  have L₃ := congrArg (fun M => M.submatrix id ((Equiv.refl (Fin Y.O.k)).prodCongr
    (((cellAppendEquiv Y U (V ⊗ W)).trans (((Equiv.refl _).prodCongr (cellAppendEquiv Y V W)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (((cellAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans
        (cellAppendEquiv Y (U ⊗ V) W).symm))))))) hg₀
  exact L₁.trans (L₂.trans (L₃.trans kl.symm))

/-- The inverse comparison of `U (V W)` with `(U V) W` at the cell, read on the coordinates of the carried words. -/
theorem copyBaseEquiv_assoc_inv_apply (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U V W : Detectors.Alpha.AWords (LObjY))
    (z : Fine.wordTy (YB) ((CBaseY) ((U ⊗ V) ⊗ W))) :
    ((copyAppendEquiv Y UcY[c, U] UcY[c, V ⊗ W]).trans (((Equiv.refl _).prodCongr
        (copyAppendEquiv Y UcY[c, V] UcY[c, W])).trans ((Equiv.prodAssoc _ _ _).symm.trans
          (((copyAppendEquiv Y UcY[c, U] UcY[c, V]).symm.prodCongr (Equiv.refl _)).trans
            (copyAppendEquiv Y UcY[c, U ⊗ V] UcY[c, W]).symm)))).symm
        ((copyBaseEquiv Y c ((U ⊗ V) ⊗ W)).symm z) =
      (copyBaseEquiv Y c (U ⊗ (V ⊗ W))).symm (((cellAppendEquiv Y U (V ⊗ W)).trans (((Equiv.refl _).prodCongr
        (cellAppendEquiv Y V W)).trans ((Equiv.prodAssoc _ _ _).symm.trans
          (((cellAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans
            (cellAppendEquiv Y (U ⊗ V) W).symm)))).symm z) :=
  assoc_chain_compat_inv (cellAppendEquiv Y U (V ⊗ W)) (cellAppendEquiv Y V W) (cellAppendEquiv Y U V)
    (cellAppendEquiv Y (U ⊗ V) W) (copyAppendEquiv Y UcY[c, U] UcY[c, V ⊗ W])
    (copyAppendEquiv Y UcY[c, V] UcY[c, W]) (copyAppendEquiv Y UcY[c, U] UcY[c, V])
    (copyAppendEquiv Y UcY[c, U ⊗ V] UcY[c, W]) (copyBaseEquiv Y c (U ⊗ (V ⊗ W))) (copyBaseEquiv Y c (V ⊗ W))
    (copyBaseEquiv Y c (U ⊗ V)) (copyBaseEquiv Y c ((U ⊗ V) ⊗ W)) (copyBaseEquiv Y c U) (copyBaseEquiv Y c V)
    (copyBaseEquiv Y c W) (copyBaseEquiv_append Y c U (V ⊗ W)) (copyBaseEquiv_append Y c V W)
    (cellAppendEquiv_symm_copyBase Y c U V) (cellAppendEquiv_symm_copyBase Y c (U ⊗ V) W) z

set_option maxHeartbeats 230000 in
/-- **A map carried to the pair of the cell, after the associator** (Lemmas 15.17 and 13.19): the associator of the
carried words carries the associator of the words of the cell. -/
theorem carriedAt_pair₀_associator_hom_comp {U V W Z : Detectors.Alpha.AWords (LObjY)} {g : U ⊗ (V ⊗ W) ⟶ Z}
    {h : UcY[cellPair₀ Y, U ⊗ (V ⊗ W)] ⟶ UcY[cellPair₀ Y, Z]} (hg : CarriedAt Y (cellPair₀ Y) g h) :
    CarriedAt Y (cellPair₀ Y) ((α_ U V W).hom ≫ g)
      ((α_ UcY[cellPair₀ Y, U] UcY[cellPair₀ Y, V] UcY[cellPair₀ Y, W]).hom ≫ h) := by
  refine (carriedAt_pair₀_iff Y _ _).mpr ?_
  have hg₀ := (carriedAt_pair₀_iff Y g h).mp hg
  have r := realize_eq_assocWordIso_comp (FAlphY) (U := UcY[cellPair₀ Y, U]) (V := UcY[cellPair₀ Y, V])
    (W := UcY[cellPair₀ Y, W]) (Z := UcY[cellPair₀ Y, Z]) h.hom
  have kc := eq_submatrix_symm_of_eq _ (eq_submatrix_of_eq_mul _ ((congrArg (copyTransportE Y) r).trans
    (copyTransportE_comp Y _ _)) (copyTransportE_assocWordIso Y _ _ _))
  have rc := realize_eq_assocWordIso_comp (AlphY) (U := U) (V := V) (W := W) (Z := Z) g.hom
  have kl := eq_submatrix_symm_of_eq _ (eq_submatrix_of_eq_mul _ ((congrArg (cellTransportE Y) rc).trans
    (cellTransportE_comp Y _ _)) (cellTransportE_assocWordIso Y _ _ _))
  have fe := copyBaseEquiv_assoc_inv_apply Y (cellPair₀ Y) U V W
  have L₁ := congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
    (copyBaseEquiv Y (cellPair₀ Y) Z).symm) ((Equiv.refl (Fin Y.O.k)).prodCongr
      (copyBaseEquiv Y (cellPair₀ Y) ((U ⊗ V) ⊗ W)).symm)) kc
  have fe₂ : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocEquiv Y ((FAlphY).rword UcY[cellPair₀ Y, U])
      ((FAlphY).rword UcY[cellPair₀ Y, V]) ((FAlphY).rword UcY[cellPair₀ Y, W]))).symm ∘
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) ((U ⊗ V) ⊗ W)).symm) =
    ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) (U ⊗ (V ⊗ W))).symm) ∘
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((cellAppendEquiv Y U (V ⊗ W)).trans (((Equiv.refl _).prodCongr
        (cellAppendEquiv Y V W)).trans ((Equiv.prodAssoc _ _ _).symm.trans
          (((cellAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans (cellAppendEquiv Y (U ⊗ V) W).symm))))).symm :=
    funext fun p => Prod.ext rfl (fe p.2)
  have L₂ := congrArg (fun f => (copyTransportE Y ((FAlphY).realize h.hom)).submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) Z).symm) f) fe₂
  have L₃ := congrArg (fun M => M.submatrix id ((Equiv.refl (Fin Y.O.k)).prodCongr
    ((cellAppendEquiv Y U (V ⊗ W)).trans (((Equiv.refl _).prodCongr (cellAppendEquiv Y V W)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (((cellAppendEquiv Y U V).symm.prodCongr (Equiv.refl _)).trans
        (cellAppendEquiv Y (U ⊗ V) W).symm))))).symm) hg₀
  exact L₁.trans (L₂.trans (L₃.trans kl.symm))

/-- **Whiskering on the left of maps carried to the pair of the cell** (Lemmas 15.17 and 13.25): given the carried
identity of `X`, the left whiskering by `X` of a carried map carries the left whiskering. -/
theorem carriedAt_pair₀_whiskerLeft {X U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {h : UcY[cellPair₀ Y, U] ⟶ UcY[cellPair₀ Y, W]}
    (hX : CarriedAt Y (cellPair₀ Y) (𝟙 X) (𝟙 UcY[cellPair₀ Y, X])) (hg : CarriedAt Y (cellPair₀ Y) g h) :
    CarriedAt Y (cellPair₀ Y) (X ◁ g) (UcY[cellPair₀ Y, X] ◁ h) := by
  have T := carriedAt_pair₀_tensor Y hX hg
  exact (congrArg₂ (fun a b => CarriedAt Y (cellPair₀ Y) a b) (MonoidalCategory.id_tensorHom X g)
    (MonoidalCategory.id_tensorHom UcY[cellPair₀ Y, X] h)).mp T

/-- **Whiskering on the right of maps carried to the pair of the cell** (Lemmas 15.17 and 13.25): given the carried
identity of `X`, the right whiskering by `X` of a carried map carries the right whiskering. -/
theorem carriedAt_pair₀_whiskerRight {X U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {h : UcY[cellPair₀ Y, U] ⟶ UcY[cellPair₀ Y, W]}
    (hX : CarriedAt Y (cellPair₀ Y) (𝟙 X) (𝟙 UcY[cellPair₀ Y, X])) (hg : CarriedAt Y (cellPair₀ Y) g h) :
    CarriedAt Y (cellPair₀ Y) (g ▷ X) (h ▷ UcY[cellPair₀ Y, X]) := by
  have T := carriedAt_pair₀_tensor Y hg hX
  exact (congrArg₂ (fun a b => CarriedAt Y (cellPair₀ Y) a b) (MonoidalCategory.tensorHom_id g X)
    (MonoidalCategory.tensorHom_id h UcY[cellPair₀ Y, X])).mp T

end RNatCell

end SymPlGH.Evaluation.Odd.Record
