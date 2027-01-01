module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQX
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSecCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupWeightUnit
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The coordinates of type Q at the cut from a coherent matrix-unit gauge of type Q

The coordinates restrict to the read projections, with the dual basis on a reversed wire, at the blocks of
type Q (Lemma 17.27).

At the cut, a coherent matrix-unit gauge of type Q of the inputs, with the left multiplication by the odd generator an
involution on `A` and squaring to the read projections on the typed `X` and its dual, gives coordinates of type Q of
the gauged fibre (`nonempty_cutQCoords`): the bit coordinates of the gauge on its live coordinates, the grades of the
gauge at the cut (the grade of the tag on `A`, the transition of the frame between the labels on the typed `X`, the
unit on a line), the tuples of the cut with matrix indices with the code of the multiplicity number and the bit on
every strand (`CutGaugeQ.qTuples`), the signed pure cups in their form at the sign of the cup of the gauge
(`CutGaugeQ.cupSgnQ`: `(-1)^{ε c}` on `A`), units for the involution, with the sector `CutGaugeQ.εSCut` of the
strand coordinates of `A` and the sign of the cup on the coordinates paired by the relaxed cups
(`CutGaugeQ.hwS_cut`), the cup partners and the bits of the tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.PRo Notation.PσL

/-- **The sector part of a multiplicity number of type Q**: the multiplicity number with its bit set to zero. -/
def qMultRest (K : ℕ) (k : Fin (2 * (2 * (2 * K)))) : Fin (2 * (2 * (2 * K))) :=
  finProdFinEquiv ((0 : Fin 2), (finProdFinEquiv.symm k).2)

/-- An index is determined by its rest and its bit. -/
theorem qMultRest_inj (K : ℕ) (k k' : Fin (2 * (2 * (2 * K)))) (h : qMultRest K k = qMultRest K k')
    (hb : (qMultStd K).bit k = (qMultStd K).bit k') : k = k' := by
  have e := congrArg (fun z => (finProdFinEquiv.symm z).2) h
  simp only [qMultRest, Equiv.symm_apply_apply] at e
  apply finProdFinEquiv.symm.injective
  exact Prod.ext hb e

/-- Toggling the bit of an index does not change its rest. -/
theorem qMultRest_tog (K : ℕ) (k : Fin (2 * (2 * (2 * K)))) : qMultRest K ((qMultStd K).tog k) = qMultRest K k := by
  show finProdFinEquiv ((0 : Fin 2), (finProdFinEquiv.symm (finProdFinEquiv
      ((finProdFinEquiv.symm k).1 + 1, (finProdFinEquiv.symm k).2))).2) = finProdFinEquiv ((0 : Fin 2), _)
  rw [Equiv.symm_apply_apply]

variable {K₀ : ℕ} [NeZero K₀]
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * K₀)))}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ}

set_option backward.proofsInPublic true in
open Classical in
/-- **The coordinates of type Q of the gauged fibre at the cut** (Lemma 17.27): for a coherent
matrix-unit gauge of type Q of the inputs at the cut (`hQ`), with the left multiplication by the odd generator an
involution on `A` (`hlA2`) and squaring to the read projections on the typed `X` and its dual (`hlX2`): the bit
coordinates `CutGaugeQ.qCoordsQ` of the gauge, the grades of the gauge at the cut and the tuples `CutGaugeQ.qTuples`. -/
def cutQCoordsOf
    (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      (qMultStd K₀))
    (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m) :
    CutQCoords T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) (cutLB T R)
      (D := I.D) := by
  have hσ : Function.Injective PσL := (compiledLetterIdx Lf.period).symm.injective
  let dflt : ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → I.Gy y := fun y l l' i =>
    Classical.choice (nonempty_tag I.Tf I.grOf (· = cutL .even) I.TF y l l' i)
  let fam := cutFam PRo PσL famA dflt
  let gr : ∀ x (l l' : I.J₀), I.Rg.Idx (.letter (someL PσL x)) l l' → I.Gl :=
    gaugeGr PRo cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) PσL I.grOf fam
  let g₀ : I.Gy (cutL .even) := I.tagIx (compiledLetterIdx Lf.period .even) 0
  let m₀ : Fin (2 * (2 * (2 * K₀))) := ⟨0, by have := NeZero.pos K₀; omega⟩
  have hA := isSortT_even PRo
  have hXA : ∀ b, (PRo).letter (.odd b) ≠ (PRo).letter .even := letter_odd_ne_even PRo
  have hgA : ∀ l m (c : I.Rg.Idx (.letter (cutL .even)) l m), gr ((PRo).letter .even) l m c = I.grOf _ (famA l m c) :=
    fun l m c => (gaugeGr_sort PRo cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) PσL I.grOf fam hA hXA
      l m c).trans (congrArg (I.grOf _) (congrFun (congrFun (congrFun (cutFam_A PRo PσL famA dflt) l) m) c))
  have hgX : ∀ b l m (c : I.Rg.Idx (.letter (cutL (.odd b))) l m), gr ((PRo).letter (.odd b)) l m c = cutTrXL b l m :=
    fun b l m c => gaugeGr_odd PRo cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) PσL I.grOf fam b l m c
  have hrest : ∀ k k', qMultRest K₀ k = qMultRest K₀ k' → (qMultStd K₀).bit k = (qMultStd K₀).bit k' → k = k' :=
    qMultRest_inj K₀
  have hline : ∀ (ℓ : LineLetter Lf.period) (l l' : I.J₀),
      Subsingleton (I.Rg.Idx (.letter (someL PσL ((PRo).letter (CompiledLetter.ofLine ℓ)))) l l') := fun ℓ l l' =>
    Fintype.card_le_one_iff_subsingleton.mp ((I.hlines ℓ l l').trans_le (by split <;> omega))
  have hgrA : ∀ l m (c c' : I.Rg.Idx (.letter (cutL .even)) l m), famA l m c = famA l m c' →
      gr ((PRo).letter .even) l m c = gr ((PRo).letter .even) l m c' := fun l m c c' h =>
    (hgA l m c).trans ((congrArg (I.grOf _) h).trans (hgA l m c').symm)
  have hgrX : ∀ b l m (c c' : I.Rg.Idx (.letter (cutL (.odd b))) l m),
      gr ((PRo).letter (.odd b)) l m c = gr ((PRo).letter (.odd b)) l m c' := fun b l m c c' =>
    (hgX b l m c).trans (hgX b l m c').symm
  have hnz : ∀ l m (c : I.Rg.Idx (.letter (cutL .even)) l m), I.Tf (cutL .even) (famA l m c) l m ≠ 0 := by
    intro l m c h0
    have e := congrFun (congrFun (hQ.diag_a (famA l m c) l m) c) c
    erw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Matrix.diagonal_apply_eq] at e
    split at e
    · exact zero_ne_one e
    · exact absurd rfl ‹¬_›
  have hdet : ∀ x (l l₁ l₂ : I.J₀) (i : I.Rg.Idx (.letter (someL PσL x)) l l₁)
      (j : I.Rg.Idx (.letter (someL PσL x)) l l₂), gr x l l₁ i = gr x l l₂ j → l₁ = l₂ := by
    intro x l l₁ l₂ i j hg
    by_cases hx : IsSortT PRo x
    · rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
      · have hg' := (hgA l l₁ i).symm.trans (hg.trans (hgA l l₂ j))
        rw [I.TF.shift _ rfl _ l l₁ (hnz l l₁ i), I.TF.shift _ rfl _ l l₂ (hnz l l₂ j), hg']
      · have hg := (hgX o l l₁ i).symm.trans (hg.trans (hgX o l l₂ j))
        exact (cutTrXL_smul o (I.hxShift o l l₁ i)).symm.trans ((congrArg (· • l) hg).trans
          (cutTrXL_smul o (I.hxShift o l l₂ j)))
    · obtain ⟨ℓ, rfl⟩ : ∃ ℓ : LineLetter Lf.period, (PRo).letter (CompiledLetter.ofLine ℓ) = x := by
        by_contra hne
        exact hx (fun ℓ h => hne ⟨ℓ, h⟩)
      have h1 := I.hlines ℓ l l₁
      have h2 := I.hlines ℓ l l₂
      have e1 : l₁ = I.lineR ℓ l := by
        by_contra hne
        rw [ite_eq_right hne] at h1
        exact absurd h1 (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨i⟩))
      have e2 : l₂ = I.lineR ℓ l := by
        by_contra hne
        rw [ite_eq_right hne] at h2
        exact absurd h2 (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨j⟩))
      rw [e1, e2]
  have hgrCupA : ∀ l m (c' : I.Rg.Idx (.letter (cutL .even)) l m) (c : I.Rg.Idx (.letter (cutL .even)) m l),
      famA l m c' = I.ιA (cutL .even) (famA m l c) →
      gr ((PRo).letter .even) l m c' = (gr ((PRo).letter .even) m l c)⁻¹ := fun l m c' c h =>
    (hgA l m c').trans ((congrArg (I.grOf _) h).trans ((I.hιg _).trans (congrArg (·⁻¹) (hgA m l c).symm)))
  have hgrCupX : ∀ b l m (c' : I.Rg.Idx (.letter (cutL (.odd (!b)))) l m)
      (c : I.Rg.Idx (.letter (cutL (.odd b))) m l),
      gr ((PRo).letter (.odd (!b))) l m c' = (gr ((PRo).letter (.odd b)) m l c)⁻¹ := fun b l m c' c =>
    (hgX (!b) l m c').trans ((cutTrXL_dual b m l).trans (congrArg (·⁻¹) (hgX b m l c).symm))
  have hgrCupL : ∀ (r : Fin Lf.period) (o : Bool) l m
      (c' : I.Rg.Idx (.letter (someL PσL ((PRo).letter (.line (-r) (!o))))) l m)
      (c : I.Rg.Idx (.letter (someL PσL ((PRo).letter (.line r o)))) m l),
      gr ((PRo).letter (.line (-r) (!o))) l m c' = (gr ((PRo).letter (.line r o)) m l c)⁻¹ := fun r o l m c' c => by
    show gaugeGr PRo cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) PσL I.grOf fam _ l m c' =
      (gaugeGr PRo cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) PσL I.grOf fam _ m l c)⁻¹
    simp only [gaugeGr, letterOf_letter, inv_one]
  have hlineDual : ∀ (r : Fin Lf.period) (o : Bool) (m l : I.J₀),
      I.Rg.Idx (.letter (someL PσL ((PRo).letter (.line r o)))) m l →
      Nonempty (I.Rg.Idx (.letter (someL PσL ((PRo).letter (.line (-r) (!o))))) l m) := fun r o m l j => by
    have h1 := I.hlines (r, o) m l
    have hl : l = I.lineR (r, o) m := by
      by_contra hne
      rw [ite_eq_right hne] at h1
      exact absurd h1 (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨j⟩))
    have h2 := I.hlines (-r, !o) l m
    rw [ite_eq_left (by rw [hl, I.hLdual])] at h2
    exact Fintype.card_pos_iff.mp (lt_of_lt_of_eq Nat.one_pos h2.symm)
  let Q := hQ.qTuples PRo PσL g₀ m₀ (qMultRest K₀) gr hlA2 hlX2 hσ hrest (qMultRest_tog K₀) hline hgrA hgrX hdet
  exact {
    live := hQ.LiveKG PRo PσL
    Cq := _
    Gq := I.Gl
    k := qCodeN PσL I.Pp (I.Gy (cutL .even)) I.Blk I.B (2 * (2 * (2 * K₀)))
    Q := Q
    sd := Fintype.card (I.Gl × Fin (qCodeN PσL I.Pp (I.Gy (cutL .even)) I.Blk I.B (2 * (2 * (2 * K₀)))))
    nz := ⟨@Fintype.card_ne_zero _ _ ⟨(1, 0)⟩⟩
    crd := (Fintype.equivFin _).toEmbedding
    dQ := fun x => Fintype.card (I.Gl × Fin (qCodeN PσL I.Pp (I.Gy (cutL .even)) I.Blk I.B (2 * (2 * (2 * K₀))))) ^
      sOf PRo x * (hQ.qCoordsQ PRo PσL hlA2 hlX2 hσ).μx x
    spS := fun x => finProdFinEquiv.symm
    cupW := hQ.cupSgnQ PRo PσL
    hform := hQ.qTuples_pureCupForm PRo PσL g₀ m₀ (qMultRest K₀) gr hlA2 hlX2 hσ hrest (qMultRest_tog K₀) hline hgrA
      hgrX hdet I.hιA hgrCupA hgrCupX hgrCupL (Pr := R.L.toMatrixValuePresentation I.D) R.L.complexEmbedding
      (Fintype.equivFin _).toEmbedding
    cupW_unit := fun x t => by
      cases x with
      | even => exact neg_one_pow_unit R.σ _
      | odd _ => exact (show R.σ 1 * 1 = 1 by rw [map_one, one_mul])
      | line _ _ => exact (show R.σ 1 * 1 = 1 by rw [map_one, one_mul])
    εS := CutGaugeQ.εSCut (P := I.Pp) (LB := cutLB T R) (V := V) (famA := famA) PRo PσL
      (Fintype.equivFin _).toEmbedding
    hwS := fun x l m d e' hS _ => hQ.hwS_cut PRo PσL g₀ m₀ (qMultRest K₀) gr hlA2 hlX2 hσ hrest (qMultRest_tog K₀)
      hline hgrA hgrX hdet (Fintype.equivFin _).toEmbedding (fun x => finProdFinEquiv.symm) Q.SpF
      (fun _ _ _ _ _ h => h) x l m d e' hS
    hdualF := hQ.qTuples_dualF PRo PσL g₀ m₀ (qMultRest K₀) gr hlA2 hlX2 hσ hrest (qMultRest_tog K₀) hline hgrA hgrX
      hdet I.hιA hgrCupA hgrCupX hgrCupL hlineDual
    hbits := hQ.qTuples_bits PRo PσL g₀ m₀ (qMultRest K₀) gr hlA2 hlX2 hσ hrest (qMultRest_tog K₀) hline hgrA hgrX
      hdet }

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
