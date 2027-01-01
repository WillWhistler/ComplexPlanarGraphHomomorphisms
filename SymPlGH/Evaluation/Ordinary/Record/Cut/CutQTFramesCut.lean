module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTSlotFramesOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTRoleTablesCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlockUnionQ
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The slot frames of type Q at the cut

Lemma 17.27 (type **Q**).

The slot frames at the cut (`cutQFrLc`, `cutQFrRLc`, `cutQPlainMLc`, with the sectors `cutQSecFc`, `cutQSecRc` of the
carriers) read the letters off the key blocks of the blind matrix parts of the configured family (`cutQBl`): at a line
swap its blind matrix part at the empty list of tags from a label to its steps by the two lines (`cutQSwapU`), at a
collected block the union of its blind matrix parts at the tags of a grade (`cutQBlockU`), the lines on the index pair
`(0, 0)` (`cutQLineIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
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

section FramesCut

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T} {hμ : I.μ = 2}
  {extra : Finset ℂ} {R : PhysRecordField P (physCover T extra)} {G : CutQGauge I hμ R}

open scoped Notation.PRo Notation.PσL

set_option hygiene false in
local notation "QK" => (qCodeN PσL I.Pp (I.Gy (cutL .even)) I.Blk I.B (2 * (2 * (2 * cutKXQ I))))

variable (d : CutQSplitDataG I hμ R G)

open scoped Notation.CC

open Classical in
/-- **The key block of a line swap at the cut**: its blind matrix part at the empty list of tags, from a label to its
steps by the two lines. -/
def cutQSwapU (ℓ ℓ' : LineLetter Lf.period) (l : I.J₀) (_ : I.Gl) :
    QAtomBlock (CC).Cq.dim₀ (Fin.castAdd (physTables T R).letters ((PRo).coupon (.swap ℓ ℓ'))) :=
  cutQBl d [] (Fin.castAdd (physTables T R).letters ((PRo).coupon (.swap ℓ ℓ')), refs₀) l (I.lineR ℓ' (I.lineR ℓ l))

open Classical in
/-- **The key block of a coupon at a grade at the cut**: the union of its blind matrix parts at the tags of the
grade. -/
def cutQBlockU (c : Fin (physTables T R).signature.coupons) (l : I.J₀) (g : I.Gl) :
    QAtomBlock (CC).Cq.dim₀ (Fin.castAdd (physTables T R).letters c) :=
  qTagBlockU I.tagTr (cutQBl d) c l g

/-- **The index pair of the lines at the cut**: `(0, 0)`. -/
def cutQLineIdx (_ : LineLetter Lf.period) (_ : I.J₀) : Fin (QK) × Fin (QK) := (0, 0)

/-- **The slot frame of the letters at the cut.** -/
abbrev cutQFrLc := cutQTFrL d (cutQBl d) (cutQSwapU d) (cutQBlockU d) cutQLineIdx

/-- **The slot frame of the readers at the cut.** -/
abbrev cutQFrRLc := cutQTFrRL d (cutQBl d) (cutQSwapU d) (cutQBlockU d) cutQLineIdx

/-- **The plain letters at the cut.** -/
abbrev cutQPlainMLc := cutQTPlainML d (cutQBl d) (cutQSwapU d) (cutQBlockU d) cutQLineIdx

/-- **The sectors of the carriers of the letters at the cut**: the sectors of the codes read by the carriers. -/
abbrev cutQSecFc := carSecF (d := I.D) (J₀ := I.J₀) (N := Lf.period) (L := (physTables T R).letters)
  (C := (physTables T R).signature.coupons) (qSecCode (σ' := PσL) (P := I.Pp) (G' := I.Gy (cutL .even))
    (Blk := I.Blk) (B := I.B) (Mq := qMultStd (cutKXQ I)))

/-- **The sectors of the carriers of the reader letters at the cut.** -/
abbrev cutQSecRc := carSecR (d := I.D) (G := I.Gl) (J₀ := I.J₀) (N := Lf.period) (L := (physTables T R).letters)
  (C := (physTables T R).signature.coupons) (qSecCode (σ' := PσL) (P := I.Pp) (G' := I.Gy (cutL .even))
    (Blk := I.Blk) (B := I.B) (Mq := qMultStd (cutKXQ I)))

end FramesCut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
