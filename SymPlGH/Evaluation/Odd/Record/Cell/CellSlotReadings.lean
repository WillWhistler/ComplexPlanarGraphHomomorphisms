module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotWhisker
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of the maps of the words of the cell and the crossings (Section 15)

Lemma 15.17 (the relative crossing at two independent slot pairs), Lemma 15.16 (for every lift `X` and every
actual R-bimodule projection `J` on `F_R(T)`, the passage of `X` satisfies `r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T`) and
Lemma 13.27 (the slot action `α_g` and the cables), as used for lifts of one sort for Lemma 15.17: the regular reading
is conjugation by the compressed slot action α on the free words, and this conjugation preserves both whiskerings
since the frame cable moves α through
each strand.

At the cell of a support pair, a map `g` of the words of the letters `W`, `Wᵛ` has **opened transport** `X`
(`OpenedTr g X`) when the transport of its realization to the openings of the base words is the compression of the
bimodule matrix `X`. An actual map has opened transport the compression of its full member (`openedTr_of_act`); the
opened transports compose (`OpenedTr.comp`), are unique (`OpenedTr.unique`), and are carried by the whiskerings to the
tensor rules (`OpenedTr.whiskerLeft`, `OpenedTr.whiskerRight`). Every member of the compressed whole bank is the opened
transport of a map supported over the whole bank (`exists_openedTr_of_mem`). The conjugation by the compressed slot
action keeps the compressed bank (`Fine.compress_mem_kronConj`) and commutes with the tensor rules, so a crossing
natural for the idempotent maps supported over the whole bank is natural, in the regular reading, for the slot
conjugates of the idempotent actual maps (`slotConj_square`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section RealizeWhisker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization of a map whiskered on the left by a word realized by a unitary** is the realization whiskered by
the realization word, between the comparisons of the words. -/
theorem realize_whiskerLeft_of_rproj {Z U W : FreeMonoidalCategory L} (hZ : A.rproj Z = 𝟙 _)
    (k : aread A.obj U ⟶ aread A.obj W) :
    A.realize (U := FreeMonoidalCategory.tensor Z U) (V := FreeMonoidalCategory.tensor Z W) (aread A.obj Z ◁ k) =
      (D.appendIso (A.rword Z) (A.rword U)).hom ≫ (D.wordObj (A.rword Z) ◁ A.realize k) ≫
        (D.appendIso (A.rword Z) (A.rword W)).inv := by
  have h := A.realize_tensor (𝟙 (aread A.obj Z)) k
  rw [A.realize_id, hZ, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at h
  exact h

/-- **The realization of a map whiskered on the right by a word realized by a unitary.** -/
theorem realize_whiskerRight_of_rproj {Z U W : FreeMonoidalCategory L} (hZ : A.rproj Z = 𝟙 _)
    (k : aread A.obj U ⟶ aread A.obj W) :
    A.realize (U := FreeMonoidalCategory.tensor U Z) (V := FreeMonoidalCategory.tensor W Z) (k ▷ aread A.obj Z) =
      (D.appendIso (A.rword U) (A.rword Z)).hom ≫ (A.realize k ▷ D.wordObj (A.rword Z)) ≫
        (D.appendIso (A.rword W) (A.rword Z)).inv := by
  have h := A.realize_tensor k (𝟙 (aread A.obj Z))
  rw [A.realize_id, hZ, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at h
  exact h

end RealizeWhisker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY

/-- **The compression of the full member of a map of the words of the cell** to the regular range. -/
def cmpFM {U V : (onePairRead Y).𝒜} (g : U ⟶ V) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V.obj)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U.obj)) ℂ :=
  FrameBank.cmp (R := Y.O.res) (Fine.lastPairOpen Y.O.sort ((CRY) g.hom))

/-- **The opened transport of a map of words over the alphabet of the cell**: the transport of its realization to the
openings of the base words is the compression of the bimodule matrix `X`. -/
def OpenedTr {U V : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ V)
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) : Prop :=
  ∃ hX : OpenedCarrierData.IsBimMat ((DWY) ((CBaseY) U)) ((DWY) ((CBaseY) V)) X,
    TrWY (ReadWords.extHom (jCY) ((AlphY).realize g.hom)).hom = OpenedCarrierData.cmpHom X hX

/-- **An actual map has opened transport the compression of its full member**, a member of the compressed bank. -/
theorem openedTr_of_act {U V : (onePairRead Y).𝒜} {g : U ⟶ V} (hg : (onePairRead Y).act g) :
    OpenedTr Y g.hom (cmpFM Y g) ∧
      cmpFM Y g ∈
        (CompY).mem ((CBaseY) U.obj) ((CBaseY) V.obj) := by
  have hφ := ReadWords.extHom_actual (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg)
  obtain ⟨Mb, hMb, hpo, rMb, g', hb, hgM, e⟩ := Fine.pairReads_pairRead hφ
  have hM : Mb = Fine.lastPairOpen Y.O.sort ((CRY) g.hom) := hpo.eq_lastPairOpen
  subst hM
  subst hgM
  exact ⟨⟨hb, e⟩, hb, _, hMb, rMb, rfl⟩

set_option maxHeartbeats 1700000 in
/-- **The opened transports compose.** -/
theorem OpenedTr.comp {U V W : Detectors.Alpha.AWords (LObjY)} {a : U ⟶ V} {b : V ⟶ W}
    {A : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    {B : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) ℂ}
    (ha : OpenedTr Y a A) (hb : OpenedTr Y b B) : OpenedTr Y (a ≫ b) (B * A) := by
  obtain ⟨hA, eA⟩ := ha
  obtain ⟨hB, eB⟩ := hb
  refine ⟨hA.comp hB, ?_⟩
  have e : (AlphY).realize (a ≫ b).hom = (AlphY).realize a.hom ≫ (AlphY).realize b.hom :=
    Detectors.Alpha.Realized.realize_comp (AlphY) a.hom b.hom
  rw [e, ReadWords.extHom_comp (fun a => ((RngY) a).iso), InducedCategory.comp_hom, Fine.wordTransport_comp, eA, eB]
  erw [OpenedCarrierData.cmpHom_comp hA hB]
  rfl

/-- The opened transport of a map is that of every equal map. -/
theorem OpenedTr.congr {U V : Detectors.Alpha.AWords (LObjY)} {g g' : U ⟶ V}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (e : g = g') (h : OpenedTr Y g X) : OpenedTr Y g' X := by
  subst e
  exact h

set_option maxHeartbeats 3200000 in
/-- **The opened transport is unique**: at the whole reference the compression is the matrix itself. -/
theorem OpenedTr.unique {U V : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ V}
    {X X' : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y g X) (h' : OpenedTr Y g X') : X = X' := by
  obtain ⟨hX, e⟩ := h
  obtain ⟨hX', e'⟩ := h'
  have m := congrArg BimCat.mat (e.symm.trans e')
  rw [Fine.mat_cmpHom_V, Fine.mat_cmpHom_V] at m
  simp only [conjTranspose_one, one_kronecker_one, Matrix.mul_one] at m
  exact (Matrix.one_mul X).symm.trans (m.trans (Matrix.one_mul X'))

/-- The corner of the identity is the identity. -/
theorem one_mul_one_adj_cornerOne : (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) * (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)ᴴ =
    1 := by
  rw [conjTranspose_one, Matrix.mul_one]

/-- **The opened transport of a left whiskering by a word in the wire**: the opened matrix carried past the base word
of the word, between the bijections of the coordinates. -/
def whiskerLeftTr (Z : Detectors.Alpha.AWords (LObjY)) {U W : Detectors.Alpha.AWords (LObjY)}
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (Z ⊗ W))) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (Z ⊗ U))) ℂ :=
      (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (wireAppendEquiv (ExtCY) (YB)
      (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((AlphY).rword Z) ((AlphY).rword W)).symm :
      Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (Z ⊗ W)))
        (Fin Y.O.k × Fine.wordTy (YB) (.tensor ((CBaseY) Z) ((CBaseY) W))) ℂ) *
    (Fine.ltensor Y.O.res (PcY) ((CBaseY) Z) X *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (wireAppendEquiv (ExtCY) (YB)
        (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((AlphY).rword Z) ((AlphY).rword U)) :
        Matrix (Fin Y.O.k × Fine.wordTy (YB) (.tensor ((CBaseY) Z) ((CBaseY) U)))
          (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (Z ⊗ U))) ℂ)))

/-- **The opened transport of a right whiskering by a word in the wire**. -/
def whiskerRightTr (Z : Detectors.Alpha.AWords (LObjY)) {U W : Detectors.Alpha.AWords (LObjY)}
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (W ⊗ Z))) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (U ⊗ Z))) ℂ :=
      (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (wireAppendEquiv (ExtCY) (YB)
      (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((AlphY).rword W) ((AlphY).rword Z)).symm :
      Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (W ⊗ Z)))
        (Fin Y.O.k × Fine.wordTy (YB) (.tensor ((CBaseY) W) ((CBaseY) Z))) ℂ) *
    (Fine.rtensor ((CBaseY) Z) X *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (wireAppendEquiv (ExtCY) (YB)
        (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((AlphY).rword U) ((AlphY).rword Z)) :
        Matrix (Fin Y.O.k × Fine.wordTy (YB) (.tensor ((CBaseY) U) ((CBaseY) Z)))
          (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (U ⊗ Z))) ℂ)))

/-- The slot conjugation commutes with the opened transport of a left whiskering. -/
theorem kronConj_whiskerLeftTr (g : SlotPerm (S.outer.slotCount Y.O.sort)) (Z : Detectors.Alpha.AWords (LObjY))
    {U W : Detectors.Alpha.AWords (LObjY)}
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) :
    kronConj (Y.O.res.α g) (whiskerLeftTr Y Z X) = whiskerLeftTr Y Z (kronConj (Y.O.res.α g) X) :=
  by unfold whiskerLeftTr; exact Fine.kronConj_opening_ltensor (PcY) g _ _ _ X

/-- The slot conjugation commutes with the opened transport of a right whiskering. -/
theorem kronConj_whiskerRightTr (g : SlotPerm (S.outer.slotCount Y.O.sort)) (Z : Detectors.Alpha.AWords (LObjY))
    {U W : Detectors.Alpha.AWords (LObjY)}
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) :
    kronConj (Y.O.res.α g) (whiskerRightTr Y Z X) = whiskerRightTr Y Z (kronConj (Y.O.res.α g) X) :=
  by unfold whiskerRightTr; exact Fine.kronConj_opening_rtensor g _ _ _ X

set_option maxHeartbeats 600000 in
/-- **The opened transport of a map whiskered on the left by a word in the wire** is its opened transport carried past
the base word of the word, between the bijections of the coordinates. -/
theorem OpenedTr.whiskerLeft {Z U W : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z) {k : U ⟶ W}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y k X) :
    OpenedTr Y (Z ◁ k) (whiskerLeftTr Y Z X) := by
  obtain ⟨hX, e⟩ := h
  have e1 : (AlphY).realize (Z ◁ k).hom = ((ExtCY).appendIso ((AlphY).rword Z) ((AlphY).rword U)).hom ≫
      ((ExtCY).wordObj ((AlphY).rword Z) ◁ (AlphY).realize k.hom) ≫
        ((ExtCY).appendIso ((AlphY).rword Z) ((AlphY).rword W)).inv :=
    realize_whiskerLeft_of_rproj (AlphY) (rproj_wire Y hZ) k.hom
  unfold OpenedTr
  rw [e1]
  exact (cellExt_whiskerLeft_transportY)
    (one_mul_one_adj_cornerOne Y) ((AlphY).rword Z) ((AlphY).realize k.hom) hX e

set_option maxHeartbeats 600000 in
/-- **The opened transport of a map whiskered on the right by a word in the wire** is its opened transport tensored with
the identity of the base word of the word, between the bijections of the coordinates. -/
theorem OpenedTr.whiskerRight {Z U W : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z) {k : U ⟶ W}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y k X) :
    OpenedTr Y (k ▷ Z) (whiskerRightTr Y Z X) := by
  obtain ⟨hX, e⟩ := h
  have e1 : (AlphY).realize (k ▷ Z).hom = ((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword Z)).hom ≫
      ((AlphY).realize k.hom ▷ (ExtCY).wordObj ((AlphY).rword Z)) ≫
        ((ExtCY).appendIso ((AlphY).rword W) ((AlphY).rword Z)).inv :=
    realize_whiskerRight_of_rproj (AlphY) (rproj_wire Y hZ) k.hom
  unfold OpenedTr
  rw [e1]
  exact (cellExt_whiskerRight_transportY)
    (one_mul_one_adj_cornerOne Y) ((AlphY).rword Z) ((AlphY).realize k.hom) hX e

set_option maxHeartbeats 500000 in
/-- **Every member of the compressed whole bank on a word in the wire is the opened transport of a map supported over
the whole bank**, idempotent when the member is. -/
theorem exists_openedTr_of_mem {U : (onePairRead Y).𝒜}
    {x : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U.obj)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U.obj)) ℂ}
    (hx : x ∈ (CompY).mem ((CBaseY) U.obj) ((CBaseY) U.obj)) :
    ∃ ψ : U ⟶ U, OpenedTr Y ψ.hom x ∧ (AlphY).realize ψ.hom.hom ∈ (FullCY).actual ∧
      (x * x = x → (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom) := by
  have hU := rproj_wire Y U.property
  have hJU := (cell_wordObj_coisoY) ((AlphY).rword U.obj)
  refine ⟨ObjectProperty.homMk ((cellLiftOfExtY) ((cellExtOfCompressY) hx)), ⟨hx.1, ?_⟩, ?_, fun hidem => ?_⟩
  · apply BimCat.mat_injective
    have h := (cellTransport_cellLiftOfExt_smulY) hx 1 hU hU hJU hJU
    simp only [one_smul] at h
    exact h
  · change (AlphY).realize ((cellLiftOfExtY) _).hom ∈ _
    rw [(realize_cellLiftOfExtY) _ hU hU]
    exact (cellExtOfCompress_actualY) hx
  · change (AlphY).realize ((cellLiftOfExtY) _).hom ≫ (AlphY).realize ((cellLiftOfExtY) _).hom =
      (AlphY).realize ((cellLiftOfExtY) _).hom
    rw [(realize_cellLiftOfExtY) _ hU hU]
    have h := (cellExtOfCompress_smul_idemY) hx 1 (by simpa only [one_smul] using hidem) hJU
    simpa only [one_smul] using h


/-- The slot exchanges beside the words are members of the whole bank of the cell. -/
theorem bank_slotExchange_cell (g : SlotPerm (S.outer.slotCount Y.O.sort)) (u : Word (ShoreCharged ⊕ Bool)) :
    (S.outer.slotExchange Y.O.sort g ⊗ₖ (1 : Matrix (Fine.wordTy (YB) u) (Fine.wordTy (YB) u) ℂ)) ∈ (BBY).mem u u :=
  (baseFrameData (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) Y.xfer
    C Y.positive Y.conj Y.keep Y.roots).bank_slotExchange Y.O.sort (outerCode_cross Y.xfer S.charts S.hL S.hR) g u

/-- The compression of the full member of an idempotent actual map is idempotent. -/
theorem cmpFM_idem {U : (onePairRead Y).𝒜} {h : U ⟶ U} (hh : (onePairRead Y).act h) (hidem : h ≫ h = h) :
    cmpFM Y h * cmpFM Y h = cmpFM Y h := by
  obtain ⟨th, -⟩ := openedTr_of_act Y hh
  have t2 := OpenedTr.comp Y th th
  have e : h.hom ≫ h.hom = h.hom := congrArg (fun φ : U ⟶ U => φ.hom) hidem
  exact OpenedTr.unique Y (OpenedTr.congr Y e t2) th

set_option maxHeartbeats 700000 in
/-- **The slot conjugate of an idempotent actual map by one slot permutation** is the opened transport of an idempotent
map supported over the whole bank. -/
theorem exists_slotConj₁ {U : (onePairRead Y).𝒜} {h : U ⟶ U} (hh : (onePairRead Y).act h) (hidem : h ≫ h = h)
    (g₁ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    ∃ ψ : U ⟶ U, OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) ∧
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual ∧
        (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom := by
  obtain ⟨-, mh⟩ := openedTr_of_act Y hh
  have m₁ : kronConj (Y.O.res.α g₁) (cmpFM Y h) ∈ (CompY).mem ((CBaseY) U.obj) ((CBaseY) U.obj) :=
    Fine.compress_mem_kronConj (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY)
      g₁ (bank_slotExchange_cell Y g₁) mh
  have E := exists_openedTr_of_mem Y (U := U) (x := kronConj (Y.O.res.α g₁) (cmpFM Y h)) m₁
  obtain ⟨ψ, tψ, fψ, iψ⟩ := E
  exact ⟨ψ, tψ, fψ, iψ (Fine.kronConj_idem g₁ (cmpFM_idem Y hh hidem))⟩

set_option maxHeartbeats 800000 in
/-- **The slot conjugate of an idempotent actual map by two slot permutations** is the opened transport of an
idempotent map supported over the whole bank. -/
theorem exists_slotConj₂ {U : (onePairRead Y).𝒜} {h : U ⟶ U} (hh : (onePairRead Y).act h) (hidem : h ≫ h = h)
    (g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    ∃ ψ : U ⟶ U, OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) ∧
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual ∧
        (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom := by
  obtain ⟨-, mh⟩ := openedTr_of_act Y hh
  have m₁ : kronConj (Y.O.res.α g₁) (cmpFM Y h) ∈ (CompY).mem ((CBaseY) U.obj) ((CBaseY) U.obj) :=
    Fine.compress_mem_kronConj (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY)
      g₁ (bank_slotExchange_cell Y g₁) mh
  have m₂ : kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h)) ∈
      (CompY).mem ((CBaseY) U.obj) ((CBaseY) U.obj) :=
    Fine.compress_mem_kronConj (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY)
      g₀ (bank_slotExchange_cell Y g₀) m₁
  have E := exists_openedTr_of_mem Y (U := U)
    (x := kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) m₂
  obtain ⟨ψ, tψ, fψ, iψ⟩ := E
  exact ⟨ψ, tψ, fψ, iψ (Fine.kronConj_idem g₀ (Fine.kronConj_idem g₁ (cmpFM_idem Y hh hidem)))⟩

set_option maxHeartbeats 700000 in
/-- **The crossing is natural for the slot conjugates of an idempotent actual map in the regular reading**
(Lemmas 15.16 and 15.17): when a crossing `x` of the word `Z` with a word `U` in
the wire is natural for every idempotent map of `U` supported over the whole bank, the compressions of the full members
satisfy `x · α₀α₁(Z ◁ h) = α₀α₁(h ▷ Z) · x` for every idempotent actual map `h` of `U` and slot permutations `g₀`,
`g₁`: the conjugate `α₀α₁(h)` is the opened transport of such a map `ψ` (`exists_openedTr_of_mem`), and the
conjugation commutes with the two tensor rules. -/
theorem slotConj_square {Z U : (onePairRead Y).𝒜} {h : U ⟶ U} (hh : (onePairRead Y).act h) (hidem : h ≫ h = h)
    {x : Z ⊗ U ⟶ U ⊗ Z} (hx : (onePairRead Y).act x) (g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hnat : ∀ ψ : U ⟶ U, (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
      (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom →
        (Z ◁ ψ) ≫ x = x ≫ (ψ ▷ Z)) :
    cmpFM Y x * kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁)
        (cmpFM Y (Z ◁ h))) =
      kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z))) *
        cmpFM Y x := by
  obtain ⟨th, -⟩ := openedTr_of_act Y hh
  obtain ⟨ψ, tψ, fψ, iψ⟩ := exists_slotConj₂ Y hh hidem g₀ g₁
  have sq := hnat ψ fψ iψ
  have tx := (openedTr_of_act Y hx).1
  have tl := OpenedTr.whiskerLeft Y Z.property tψ
  have tr := OpenedTr.whiskerRight Y Z.property tψ
  have sq' : (Z.obj ◁ ψ.hom) ≫ x.hom = x.hom ≫ (ψ.hom ▷ Z.obj) := congrArg (fun φ : Z ⊗ U ⟶ U ⊗ Z => φ.hom) sq
  have t₁ := OpenedTr.comp Y tl tx
  have t₂ := OpenedTr.comp Y tx tr
  have e1 := OpenedTr.unique Y (OpenedTr.congr Y sq' t₁) t₂
  have l1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerLeft Z hh)).1
    (OpenedTr.whiskerLeft Y Z.property th)
  have r1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerRight hh Z)).1
    (OpenedTr.whiskerRight Y Z.property th)
  have hl : kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y (Z ◁ h))) =
      whiskerLeftTr Y Z.obj (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) :=
    (congrArg (fun M => kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) M)) l1).trans
      ((congrArg (kronConj (Y.O.res.α g₀)) (kronConj_whiskerLeftTr Y g₁ Z.obj (cmpFM Y h))).trans
        (kronConj_whiskerLeftTr Y g₀ Z.obj _))
  have hr : kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z))) =
      whiskerRightTr Y Z.obj (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) :=
    (congrArg (fun M => kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) M)) r1).trans
      ((congrArg (kronConj (Y.O.res.α g₀)) (kronConj_whiskerRightTr Y g₁ Z.obj (cmpFM Y h))).trans
        (kronConj_whiskerRightTr Y g₀ Z.obj _))
  exact (congrArg (cmpFM Y x * ·) hl).trans (e1.trans (congrArg (· * cmpFM Y x) hr.symm))

set_option maxHeartbeats 500000 in
/-- **The crossing is natural for the slot conjugate of an idempotent actual map in the regular reading**, by one
slot permutation (the same argument as `slotConj_square`).
-/
theorem slotConj_square₁ {Z U : (onePairRead Y).𝒜} {h : U ⟶ U} (hh : (onePairRead Y).act h) (hidem : h ≫ h = h)
    {x : Z ⊗ U ⟶ U ⊗ Z} (hx : (onePairRead Y).act x) (g₁ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hnat : ∀ ψ : U ⟶ U, (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
      (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom →
        (Z ◁ ψ) ≫ x = x ≫ (ψ ▷ Z)) :
    cmpFM Y x * kronConj (Y.O.res.α g₁)
        (cmpFM Y (Z ◁ h)) =
      kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z)) *
        cmpFM Y x := by
  obtain ⟨th, -⟩ := openedTr_of_act Y hh
  obtain ⟨ψ, tψ, fψ, iψ⟩ := exists_slotConj₁ Y hh hidem g₁
  have sq := hnat ψ fψ iψ
  have tx := (openedTr_of_act Y hx).1
  have tl := OpenedTr.whiskerLeft Y Z.property tψ
  have tr := OpenedTr.whiskerRight Y Z.property tψ
  have sq' : (Z.obj ◁ ψ.hom) ≫ x.hom = x.hom ≫ (ψ.hom ▷ Z.obj) := congrArg (fun φ : Z ⊗ U ⟶ U ⊗ Z => φ.hom) sq
  have t₁ := OpenedTr.comp Y tl tx
  have t₂ := OpenedTr.comp Y tx tr
  have e1 := OpenedTr.unique Y (OpenedTr.congr Y sq' t₁) t₂
  have l1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerLeft Z hh)).1
    (OpenedTr.whiskerLeft Y Z.property th)
  have r1 := OpenedTr.unique Y (openedTr_of_act Y ((onePairRead Y).act_whiskerRight hh Z)).1
    (OpenedTr.whiskerRight Y Z.property th)
  have hl : kronConj (Y.O.res.α g₁) (cmpFM Y (Z ◁ h)) =
      whiskerLeftTr Y Z.obj (kronConj (Y.O.res.α g₁) (cmpFM Y h)) :=
    (congrArg (kronConj (Y.O.res.α g₁)) l1).trans (kronConj_whiskerLeftTr Y g₁ Z.obj (cmpFM Y h))
  have hr : kronConj (Y.O.res.α g₁) (cmpFM Y (h ▷ Z)) =
      whiskerRightTr Y Z.obj (kronConj (Y.O.res.α g₁) (cmpFM Y h)) :=
    (congrArg (kronConj (Y.O.res.α g₁)) r1).trans (kronConj_whiskerRightTr Y g₁ Z.obj (cmpFM Y h))
  exact (congrArg (cmpFM Y x * ·) hl).trans (e1.trans (congrArg (· * cmpFM Y x) hr.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
