module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyOdd
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutSlotParTotal
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The parities at the cut for the parity sums of the keyed blocks

See Section 17.

At the data of the keyed blocks at the cut (`CutKeySums`) the parity of the coordinates (`cutGammaK`) differs from the
slot parity of the index slots (`cutCorr`) on `A` by the parity of the corner of the tag (`cutCorr_even_eq`), which
depends only on the labels and the tag (`cutCorr_even_congr`), and on a line by the parity of the line at its left label
(`cutCorr_line_eq`), which depends only on the labels (`cutCorr_other_congr`). With the parity of the coordinates of
the typed `X` (`cutParT_X`), the slot parities (`cutSlot_parA`, `cutSlot_parE`) and the commutation with the
projectors of the tags and the grade projectors (`cutGammaK_comm_gaugePt`, `cutGammaK_comm_gaugePg`) these are the
parity hypotheses of the total slot parity of the blocks (`cutTot_of_ports`).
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
open SymPlGH.OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

section Glue

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

variable [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {Kx : ℕ} {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx} (m₀ : Fin Kx)
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
    liveX πX)
  (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)
  (hμ : I.μ = 1) (parI : Fin (cutSlotN T I R Kx) → ZMod 2) (hp0 : parI 0 = 0)
  (hpS : ∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.GG_PΦ Notation.ΓK

set_option hygiene false in
local notation "CoreK" =>
  (coreT I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) (cutFamK I R famA) (cutBlkK I R famA blkX)
    (cutMultXK I R multX m₀))

open scoped Notation.MTupK

set_option hygiene false in
local notation "CorrK" =>
  (cutCorr (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) (cutFamK I R famA)
    (cutMultK I R hμ rowA colA) (cutEnc T I R Kx) (cutIdxK I R rowA rowX) (cutIdxK I R colA colX)
    (cutBlkK I R famA blkX) (cutMultXK I R multX m₀) (cutEncA T I R Kx) (cutEncE T I R Kx) (cutEncX T I R Kx)
    (cutIotaK I R) parI ΓK)

include hpS in
/-- **On `A` the parity of the coordinates differs from the slot parity by the parity of the corner of the tag.** -/
theorem cutCorr_even_eq (t : Fin (pdim PΦ PL ((physRoles T R).letter .even))) :
    CorrK ((physRoles T R).letter .even) t = τA (CoreK _ t).1.1 (CoreK _ t).1.2 (CoreK _ t).2.1 := by
  unfold cutCorr
  rw [coordSlotPar_two MTupK parI _ (sOf_even (physRoles T R)) t,
    tupT_cutA_zero (physRoles T R) I.Pp GG (physLetterT T R) (cutFamK I R famA) (cutMultK I R hμ rowA colA)
      (cutEnc T I R Kx) (cutIdxK I R rowA rowX) (cutIdxK I R colA colX) (cutBlkK I R famA blkX)
      (cutMultXK I R multX m₀) (cutEncA T I R Kx) (cutEncE T I R Kx) (cutEncX T I R Kx) (cutIotaK I R) t _ rfl,
    tupT_cutA_one (physRoles T R) I.Pp GG (physLetterT T R) (cutFamK I R famA) (cutMultK I R hμ rowA colA)
      (cutEnc T I R Kx) (cutIdxK I R rowA rowX) (cutIdxK I R colA colX) (cutBlkK I R famA blkX)
      (cutMultXK I R multX m₀) (cutEncA T I R Kx) (cutEncE T I R Kx) (cutEncX T I R Kx) (cutIotaK I R) t _
      (by simp), cutSlot_parA I R multPar parI hpS, cutSlot_parA I R multPar parI hpS]
  simp only [cutGammaK, cutParT, cutCorePar_A]
  rw [cutBlkK_coreA I R _ famA blkX multX m₀ t]
  have k : ∀ r c g : ZMod 2, r + c + g + (r + c) = g := by decide
  exact k _ _ _

include hpS in
/-- **On `A` the difference of the parity of the coordinates from the slot parity depends only on the labels and the
tag.** -/
theorem cutCorr_even_congr (t t' : Fin (pdim PΦ PL ((physRoles T R).letter .even)))
    (hl : coordLabels PΦ PL ((physRoles T R).letter .even) t = coordLabels PΦ PL ((physRoles T R).letter .even) t')
    (hg : (CoreK _ t).2.1 = (CoreK _ t').2.1) :
    CorrK ((physRoles T R).letter .even) t = CorrK ((physRoles T R).letter .even) t' := by
  rw [cutCorr_even_eq I R m₀ hGM τA multPar hμ parI hpS, cutCorr_even_eq I R m₀ hGM τA multPar hμ parI hpS, hg]
  obtain ⟨⟨⟨a, b⟩, i⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter .even)).surjective t
  obtain ⟨⟨⟨a', b'⟩, j⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter .even)).surjective t'
  rw [coordLabels_totEquiv, coordLabels_totEquiv] at hl
  rw [coreT_totEquiv, coreT_totEquiv]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  rfl

include hp0 in
/-- **On a line the parity of the coordinates differs from the slot parity by the parity of the line at the left
label.** -/
theorem cutCorr_line_eq (r : Fin Lf.period) (d : Bool) (t : Fin (pdim PΦ PL ((physRoles T R).letter (.line r d)))) :
    CorrK ((physRoles T R).letter (.line r d)) t = cutLineParity I.toCutRecordCore (r, d) (CoreK _ t).1.1 := by
  unfold cutCorr
  rw [coordSlotPar_two MTupK parI _ (sOf_line (physRoles T R) r d) t]
  have e0 := cutM_lineTup (physRoles T R) I.Pp GG (physLetterT T R) (cutFamK I R famA) (cutMultK I R hμ rowA colA)
    (cutEnc T I R Kx) (cutIdxK I R rowA rowX) (cutIdxK I R colA colX) (cutBlkK I R famA blkX)
    (cutMultXK I R multX m₀) (cutEncA T I R Kx) (cutEncE T I R Kx) (cutEncX T I R Kx) (cutIotaK I R) (r, d) t
  rw [e0, e0, hp0]
  simp only [cutGammaK, cutParT, rowT, colT, cutIdxK, mergeAX_line, cutCorePar_line]
  have k : ∀ a b w : ZMod 2, a + b + (w + a + b) + (0 + 0) = w := by decide
  exact k _ _ _

include hp0 in
/-- **On the letters other than `A` and the typed `X` the difference of the parity of the coordinates from the slot
parity depends only on the labels.** -/
theorem cutCorr_other_congr (x : Fin (physTables T R).letters) (hA : x ≠ (physRoles T R).letter .even)
    (hX : ∀ b, x ≠ (physRoles T R).letter (.odd b)) (t t' : Fin (pdim PΦ PL x))
    (hl : coordLabels PΦ PL x t = coordLabels PΦ PL x t') : CorrK x t = CorrK x t' := by
  have e : x = (physRoles T R).letter ((compiledLetterIdx Lf.period).symm x) :=
    ((compiledLetterIdx Lf.period).apply_symm_apply x).symm
  generalize (compiledLetterIdx Lf.period).symm x = y at e
  subst e
  cases y with
  | even => exact absurd rfl hA
  | odd b => exact absurd rfl (hX b)
  | line r d =>
    rw [cutCorr_line_eq I R m₀ hGM τA multPar hμ parI hp0, cutCorr_line_eq I R m₀ hGM τA multPar hμ parI hp0]
    obtain ⟨⟨⟨a, b⟩, i⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter (.line r d))).surjective t
    obtain ⟨⟨⟨a', b'⟩, j⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter (.line r d))).surjective t'
    rw [coordLabels_totEquiv, coordLabels_totEquiv] at hl
    rw [coreT_totEquiv, coreT_totEquiv]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
    rfl

end Glue

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
