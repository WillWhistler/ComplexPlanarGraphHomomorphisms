module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQCoordsGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsSCutFrame
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The sector of `A` of the strand coordinates of type Q at the cut

Section 17, Clifford summands (the sector `σ` of the tag), Lemma 17.27, Clifford summands.

At the coordinates of type Q of a gauge at the cut (`cutQCoordsOf`) the sector `εS` read off a strand coordinate is the
sector `qSecA` of `A` of every matrix part of `A` its frame reaches (`cutQCoordsOf_εS_frame`), and it vanishes off `A`
(`cutQCoordsOf_εS_ne`).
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

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.PRo Notation.PσL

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

open Classical in
/-- **The sector read off the strand coordinates of type Q at the cut is the sector of `A` of the matrix parts their
frames reach** (`CutGaugeQ.εSCut_frame`). -/
theorem cutQCoordsOf_εS_frame
    (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      (qMultStd K₀))
    (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)
    (x : Fin (physTables T R).letters) (l l' : I.J₀) (c : Fin ((cutQCoordsOf I R hQ hlA2 hlX2).sd ^ sOf PRo x))
    (t : Fin ((cutQCoordsOf I R hQ hlA2 hlX2).Cq.dim₀ x))
    (h : (cutQCoordsOf I R hQ hlA2 hlX2).Q.W₀ (cutQCoordsOf I R hQ hlA2 hlX2).crd x l l' c t ≠ 0)
    (hx : x = (PRo).letter .even) :
    (cutQCoordsOf I R hQ hlA2 hlX2).εS x l l' c =
      hQ.qSecA PRo PσL hlA2 hlX2 ((compiledLetterIdx Lf.period).symm.injective) x t := by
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
  exact hQ.εSCut_frame PRo PσL g₀ m₀ (qMultRest K₀) gr hlA2 hlX2 hσ hrest (qMultRest_tog K₀) hline hgrA hgrX hdet
    _ x l l' c t h hx

open Classical in
/-- **The sector read off the strand coordinates of type Q at the cut vanishes off `A`** (`CutGaugeQ.εSCut_ne`). -/
theorem cutQCoordsOf_εS_ne
    (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      (qMultStd K₀))
    (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)
    (y : Fin (physTables T R).letters) (l m : I.J₀) (u : Fin ((cutQCoordsOf I R hQ hlA2 hlX2).sd ^ sOf PRo y))
    (hy : y ≠ (PRo).letter .even) : (cutQCoordsOf I R hQ hlA2 hlX2).εS y l m u = 0 :=
  CutGaugeQ.εSCut_ne (P := I.Pp) (LB := cutLB T R) (V := V) (famA := famA) PRo PσL _ y l m u hy

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
