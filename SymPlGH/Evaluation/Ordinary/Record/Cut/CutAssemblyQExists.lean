module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQProof
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQRoleBits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQX
public import Mathlib.Analysis.Complex.IsIntegral
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The records assembly at the cut on blocks of type Q from the data of type Q

At multiplicity two a coherent matrix-unit gauge of type Q of the inputs at the cut for their odd generator
`CutRecordInputs.qU` (`CutGaugeQAt`) depends on the record field only through the generated maps of its coupons, which
are those of the palette (`cutGaugeQ_of_field`), so as for type M a record field covering the numbers of the assembly
(`cutNumsQ`) carries the gauge of a first field. On such a field (`CutQEntries`) the data of type Q of the gauged
fibre — the coordinates, the bit split and the tables with the label data of the printed templates (`CutQDataExists`),
from the bit laws of the coupon maps at the generator (`cutQBitLaws_of_twists`) and the twists of the lines and the
edges (`CutQTwistsExist`) — give the typed
record evaluation (`nonempty_faceEntries_cutRecordQ`); so the records assembly at the cut on blocks of type Q holds when
the gauges exist (`cutAssemblyQExists_of_gauge`), the multiplicity other than one being two (`hμ12`).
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
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk
attribute [local instance] CutQCoords.grp CutQCoords.deq CutQCoords.nz CutQTables.nzR CutQTables.nzT

section Gauge

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)

/-- The number of multiplicity numbers of the typed `X` and its dual at the cut. -/
abbrev cutKXQ : ℕ := I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1

/-- **A coherent matrix-unit gauge of type Q at the cut on a record field** for the odd generator `CutRecordInputs.qU`:
the gauge data and the facts of `CutGaugeQR` (`CutGaugeQ` with the right multiplication by the generator on `A`), the
coupons of the field given by their roles. -/
abbrev CutGaugeQAt {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2)
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * cutKXQ I))))
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l) :
    Prop :=
  CutGaugeQR (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even))
    I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX
    (fun l m => I.Rg.leftMulMat (cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R)
      (cutSigOut_copy T R)) (I.qU hμ l) m)
    (fun l m => gradingOp (I.par (.letter (cutL .even)) l m))
    (fun b l m => I.Rg.leftMulMat (cutActLXG I.toCutPalData T R b (cutRole_parity T R (.cup b) trivial)
      (cutRole_parity T R (.cap (!b)) trivial) (cutSigIn_cup T R b) (cutSigOut_cup T R b) (cutSigIn_cap_not T R b)
      (cutSigOut_cap T R (!b))) (I.qU hμ l) m)
    (fun b l m => I.Rg.rightMulMat (cutActRXG I.toCutPalData T R b (cutRole_parity T R (.split b) trivial)
      (cutSigIn_split T R b) (cutSigOut_split T R b)) (I.qU hμ m) l)
    (fun b l m => gradingOp (I.par (.letter (cutL (.odd b))) l m)) (qMultStd (cutKXQ I))
    (fun l m => I.Rg.rightMulMat (cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R)
      (cutSigOut_copy T R)) (I.qU hμ m) l)

/-- **A coherent matrix-unit gauge of type Q passes between record fields**: its fields involve the record field only
through the letters, the cups and the read projections of the physical record tables, and through the multiplications
by the odd generator, through the generated maps of the coupons, which are those of the palette
(`QCutPaletteLaws.mulF_eq`, `QCutPaletteLaws.actLX_eq`, `QCutPaletteLaws.actRX_eq`). -/
theorem cutGaugeQ_of_field {extra extra' : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (R' : PhysRecordField P (physCover T extra'))
    {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
    {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
    {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
    {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
    {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
    {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
    {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * cutKXQ I)))}
    {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
    {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
    (h : CutGaugeQAt I hμ R' V famA multA rowA colA blkX rowX colX multX liveX πX) :
    CutGaugeQAt I hμ R V famA multA rowA colA blkX rowX colX multX liveX πX := by
  have hQ := I.q_cut_palette_laws
  have eA : cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R) (cutSigOut_copy T R) =
      cutMulG I.toCutPalData T R' (cutRole_parity T R' .copy trivial) (cutSigIn_copy T R') (cutSigOut_copy T R') :=
    (hQ.mulF_eq R _ _ _).symm.trans (hQ.mulF_eq R' _ _ _)
  have eL : ∀ b, cutActLXG I.toCutPalData T R b (cutRole_parity T R (.cup b) trivial)
      (cutRole_parity T R (.cap (!b)) trivial) (cutSigIn_cup T R b) (cutSigOut_cup T R b) (cutSigIn_cap_not T R b)
      (cutSigOut_cap T R (!b)) =
    cutActLXG I.toCutPalData T R' b (cutRole_parity T R' (.cup b) trivial)
      (cutRole_parity T R' (.cap (!b)) trivial) (cutSigIn_cup T R' b) (cutSigOut_cup T R' b) (cutSigIn_cap_not T R' b)
      (cutSigOut_cap T R' (!b)) := fun b =>
    (hQ.actLX_eq R b _ _ _ _ _ _).symm.trans (hQ.actLX_eq R' b _ _ _ _ _ _)
  have eR : ∀ b, cutActRXG I.toCutPalData T R b (cutRole_parity T R (.split b) trivial) (cutSigIn_split T R b)
      (cutSigOut_split T R b) =
    cutActRXG I.toCutPalData T R' b (cutRole_parity T R' (.split b) trivial) (cutSigIn_split T R' b)
      (cutSigOut_split T R' b) := fun b =>
    (hQ.actRX_eq R b _ _ _).symm.trans (hQ.actRX_eq R' b _ _ _)
  exact ⟨⟨⟨h.unitary, h.alg, h.diag_a, h.injA, h.rowsA, h.colsA, h.leftA, h.rightA, h.cupA, h.partnerA, h.injX,
      h.rowsX, h.colsX, h.leftX, h.rightX, h.projX, h.partnerX, h.livePartnerX, h.cupX1, h.cupX0, h.lines⟩,
    fun l m => by rw [eA]; exact h.leftQA l m, h.parA, fun b l m => by rw [eL b]; exact h.leftQX b l m,
    fun b l m => by rw [eR b]; exact h.rightQX b l m, h.parX⟩, fun l m => by rw [eA]; exact h.rightQA l m⟩

/-- **The grading of the letters at the cut.** -/
abbrev cutGradingQ (y : PLetter Lf.period) (a b : I.J₀) :
    Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ :=
  gradingOp (I.par (.letter y) a b)

/-- **The laws of the twists of the odd generator at the edges** (Lemmas 17.20 and 17.27: `Ψ(u)` is central and
squares to minus the unit): even, central on the neutral fibre, squaring to minus the unit and of the unit grade. -/
def CutQEdgeTwistLaws (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ) : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) (o b : Bool)
    (a : I.J₀),
    gradingOp (I.par _ a a) *ᵥ φ o b a = φ o b a ∧
      (∀ w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ o b a) a w =
          I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) w a (φ o b a)) ∧
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ o b a) a (φ o b a) =
        -I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a ∧
      tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ o b a = φ o b a

/-- **The twists of the odd generator at the lines and at the edges** (Lemma 17.27): elements `s` of the
strand of the unit grade, central on the neutral fibre and their own star, with the exchanges of the strand past the
lines carrying the generator to its twists by `s`, and the fibre identities of the edges with the twists by `φ` after
the grading of the input, the twists `φ` with the laws of `CutQEdgeTwistLaws`. -/
def CutQTwists (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
    (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ) : Prop :=
  (∀ ℓ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul (mulF I.toCutPalData) (s ℓ a) a w = I.Rg.leftMul (mulF I.toCutPalData) w a (s ℓ a)) ∧
    (∀ ℓ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s ℓ a = s ℓ a) ∧
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) ℓ a,
      I.Rg.fibreStar (mulF I.toCutPalData) (cutUnitG I.toCutPalData T R (cutRole_parity T R .root trivial)
        (cutSigIn_root T R) (cutSigOut_root T R)) (s ℓ a) = s ℓ a) ∧
    (∀ ℓ : LineLetter Lf.period,
      PassesU (I.qU hμ) (qPass I.toCutPalData) (twistL (qActL I.toCutPalData) (I.qU hμ) (s ℓ))
        (cutL (.line ℓ.1 ℓ.2))) ∧
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : I.J₀),
      I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o))) (twistL (qActL I.toCutPalData) (I.qU hμ) (φ o false) a)
          c * I.Rg.map (edgeLetter T R o h) a c =
        I.Rg.map (edgeLetter T R o h) a c *
          (I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o))) (I.qU hμ c) a * cutGradingQ I (cutL (.odd o)) a c)) ∧
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : I.J₀),
      I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o))) (twistR (qActR I.toCutPalData) (I.qU hμ) (φ o true) c)
          a * I.Rg.map (edgeLetter T R o h) a c =
        I.Rg.map (edgeLetter T R o h) a c *
          (I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o))) (I.qU hμ a) c * cutGradingQ I (cutL (.odd o)) a c)) ∧
    CutQEdgeTwistLaws I φ

/-- **The bit laws of the coupon maps at the odd generator** with the twists `s` at the lines and `φ` at the edges
and the grading of the letters (`CutRecordInputs.roleBitLawsQ`). -/
abbrev CutQBitLaws (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
    (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ) : Prop :=
  RoleBitLaws T I.Pp (oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (I.qU hμ))
    (oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (I.qU hμ))
    (fun ℓ => oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (twistL (qActL I.toCutPalData) (I.qU hμ) (s ℓ)))
    (fun ℓ => oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (twistL (qActL I.toCutPalData) (I.qU hμ) (s ℓ)))
    (fun _ => oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (I.qU hμ))
    (fun o => oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (twistL (qActL I.toCutPalData) (I.qU hμ) (φ o false)))
    (fun o => oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (twistR (qActR I.toCutPalData) (I.qU hμ) (φ o true)))
    (fun y _ _ _ a b => cutGradingQ I y a b)

/-- **The bit laws of the coupon maps at the odd generator from its twists** (`CutRecordInputs.roleBitLawsQ`). -/
theorem cutQBitLaws_of_twists {s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ}
    {φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ} (h : CutQTwists I hμ s φ)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) : CutQBitLaws I hμ s φ :=
  I.roleBitLawsQ hμ R s φ (cutGradingQ I) h.1 h.2.1 (h.2.2.1 R) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1

end Gauge

section Data

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

/-- **A coherent matrix-unit gauge of type Q of the inputs at the cut on a record field**: its data with the facts of
`CutGaugeQAt` for the odd generator `CutRecordInputs.qU`. -/
structure CutQGauge {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) where
  V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ
  famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)
  multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2
  rowA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B
  colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B
  blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk
  rowX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B
  colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B
  multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m →
    Fin (2 * (2 * (2 * cutKXQ I)))
  liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool
  πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l
  gauge : CutGaugeQAt I hμ R V famA multA rowA colA blkX rowX colX multX liveX πX

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2 Notation.KR Notation.BPal_QB_etc

/-- **A record field covering the assembly at the cut for a gauge** (Lemma 17.26): its section is a section on the range
of its embedding, which reaches the entries of the gauge `V`, of the tensor maps and joinings along the suffixes of the
words of the atoms, of the unitors of the letters, of the coupon maps at refined tags, of the components of the
controlled projectors and of the fibres of the read projections, the scales of the controlled projectors and the
imaginary unit. -/
structure CutQEntries {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ) :
    Prop where
  hRf : ∀ z ∈ KR, R.L.complexEmbedding (R.f z) = z
  hVK : ∀ y l m, EntriesIn KR (V y l m)
  hJK : ∀ (a : Fin (PSig).coupons) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
    ((x :: w) <:+ (PSig).input a ∨ (x :: w) <:+ (PSig).output a) → ∀ l m : I.J₀,
    EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
      EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
      EntriesIn KR (I.Rg.map (appInv (F := BPal) PL [x] w) l m)
  hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
    EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m)
  hGK : ∀ c h (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ l m)
  hQK : ∀ x (b c : I.J₀) (v : Fin I.D), EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v))
  hSK : ∀ x, I.rqScale x ∈ KR
  hPK : ∀ x (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m)
  hIK : Complex.I ∈ KR

set_option hygiene false in
local notation "GQ" => (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary)

/-- **Coherent matrix-unit gauges of type Q exist at the cut** (Lemma 17.27, Clifford summands): at multiplicity
two, on every record field, for the odd generator `CutRecordInputs.qU` (`CutGaugeQAt`) of the inputs at the cut. -/
def CutGaugeQExistsAt : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)),
    ∃ (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
      (multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2)
      (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
      (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
      (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
      (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m →
        Fin (2 * (2 * (2 * cutKXQ I))))
      (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
      (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l),
      CutGaugeQAt I hμ R V famA multA rowA colA blkX rowX colX multX liveX πX

/-- **The twists of the odd generator exist** (Lemma 17.27): at multiplicity two the inputs at the cut have
twists of their odd generator at the lines and at the edges (`CutQTwists`). -/
def CutQTwistsExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2),
    ∃ (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
      (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ), CutQTwists I hμ s φ

/-- **The coordinates of type Q of the gauged fibre exist** (Lemma 17.27, Clifford summands; Theorem 17.23, the pure
cups): for every coherent matrix-unit gauge of type Q (`CutQCoords`). -/
def CutQCoordsExists : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R),
    Nonempty (CutQCoords T R BPal I.Pp (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary) (cutLB T R) (D := I.D))

/-- **The data of type Q exist** (Lemma 17.27, Clifford summands; Lemma 17.26): on a record field covering the
assembly, for every
coherent matrix-unit gauge of type Q, from the twists of the odd generator and the bit laws of the coupon maps at it,
there are coordinates of type Q of the gauged fibre, a bit split of type Q of the fibre family on them and the tables
of type Q with the label data of the printed templates (`CutQCoords`, `CutQSplit`, `CutQTables`). -/
def CutQDataExists : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R), CutQEntries I R G.V →
    ∀ (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
      (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ),
      CutQTwists I hμ s φ → CutQBitLaws I hμ s φ →
      ∃ (C : CutQCoords T R BPal I.Pp GQ (cutLB T R) (D := I.D))
        (S : CutQSplit T R BPal I.Pp GQ I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl QBl I.RQ QB
          (gRZ T R I.Z) GB (rReal_zero_cutPalB I.toCutPalData) I.e I.tagTr I.lineR C),
        Nonempty (CutQTables T R BPal I.Pp GQ I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl QBl I.RQ QB
          (gRZ T R I.Z) GB (rReal_zero_cutPalB I.toCutPalData) I.e I.tagTr I.lineR S)

end Data

section Assembly

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **The numbers a record field must cover for the assembly of type Q at the cut**: those of `cutNumsR` and the
imaginary unit. -/
def cutNumsQ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R₁ : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ) :
    Finset ℂ :=
  insert Complex.I (cutNumsR T I R₁ V)

/-- **The records assembly at the cut on blocks of type Q** (Lemma 17.27): the multiplicity of
the corners of `A` being two (`hμ12`), a first record field carries a coherent matrix-unit gauge of type Q (`hGQ`); a
record field covering the numbers of `cutNumsQ` exists, and with its section taken on the range of its embedding it
carries the gauge (`cutGaugeQ_of_field`) and the entries of the assembly; the twists of the odd generator give the
bit laws of the coupon maps (`cutQBitLaws_of_twists`), and the data of type Q on the gauged fibre the typed record
evaluation with its entries at the face labels (`nonempty_faceEntries_cutRecordQ`). -/
theorem cutAssemblyQFaceExists_of_gauge (hGQ : CutGaugeQExistsAt) (hTw : CutQTwistsExist) (hD : CutQDataExists) :
    CutAssemblyQFaceExists := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ1
  have hμ : I.μ = 2 := I.hμ12.resolve_left hμ1
  -- a coherent matrix-unit gauge of type Q on a first record field
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  obtain ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hGQ₁⟩ :=
    hGQ T I hμ R₁
  -- the final record field, covering the numbers of the assembly, with its section on the range of its embedding
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T (cutNumsQ T I R₁ V) I.htag fun z hz =>
    (Finset.mem_insert.mp hz).elim (fun h => h ▸ (Complex.isIntegral_I ℚ).isAlgebraic)
      (isAlgebraic_of_mem_cutNumsR T I R₁ V hGQ₁.alg z)
  obtain ⟨R, hRf⟩ : ∃ R : PhysRecordField P (physCover T (cutNumsQ T I R₁ V)),
      ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z :=
    ⟨R₀.withRange, fun z hz => rangeSection_spec R₀.L.complexEmbedding hz⟩
  have hGQR : ∀ z ∈ cutNumsQ T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.mem_range R (Finset.mem_union_right _ hz)
  have hGR : ∀ z ∈ cutNumsR T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGQR z (Finset.mem_insert_of_mem hz)
  have hG : ∀ z ∈ cutNums T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGR z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  let G : CutQGauge I hμ R := ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX,
    cutGaugeQ_of_field I hμ R R₁ hGQ₁⟩
  have hE : CutQEntries I R V :=
    ⟨hRf, cutNums_V T I R₁ V hG, fun a x w h l m => cutNums_J T I R₁ V hG a x w h l m, cutNums_U T I R₁ V hG,
      cutNums_C T I R₁ V hG R, fun x b c v => cutNums_Q T I R₁ V hG x b c v,
      fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)))),
      fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
          mem_entrySet _ i j⟩⟩⟩)), hGQR _ (Finset.mem_insert_self _ _)⟩
  -- the data of type Q
  obtain ⟨s, φ, hst⟩ := hTw T I hμ
  obtain ⟨C, S, ⟨Tb⟩⟩ := hD T I hμ R G hE s φ hst (cutQBitLaws_of_twists I hμ hst R)
  exact nonempty_faceEntries_cutRecordQ T I R hE.hRf V G.gauge.unitary hE.hVK hE.hJK hE.hGK hE.hQK hE.hPK Tb

/-- **The records assembly at the cut on blocks of type Q** (`cutAssemblyQFaceExists_of_gauge`). -/
theorem cutAssemblyQExists_of_gauge (hGQ : CutGaugeQExistsAt) (hTw : CutQTwistsExist) (hD : CutQDataExists) :
    CutAssemblyQExists :=
  CutAssemblyQFaceExists.toExists (cutAssemblyQFaceExists_of_gauge hGQ hTw hD)

end Assembly

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
