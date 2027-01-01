module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTAlphabetOf
public import SymPlGH.Evaluation.Ordinary.Record.Q.QHphysOf
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QImplKeySets
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The slot frames of the T-frame of type Q at the cut from the tables of the roles and the readers

See Lemma 17.27.

Slot frames `frL`, `frRL`, `plainML` with sectors `secF`, `secR` are slot frames of the cut (`CutQTSlotFrames`) when the
table of every role at a law path is its strand matrix at the twist (at the twist zero when the role has no carrier),
the same holds for the readers of the sort letters, and the tables of the atoms without a carrier vanish at the twist
one (`cutQTSlotFramesOfParts`, from `hphys_of_parts`).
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
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

section Over

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.HS Notation.PEx_2 Notation.PGr_2

variable {I hμ R G} (d : CutQSplitDataG I hμ R G)

open scoped Notation.CC Notation.LAW_TAB

set_option hygiene false in
local notation "STM" t:max a:max p:max τ:max =>
  (atomMatAtP PRo (physRoleOf T R) I.tagTr I.lineR cutTrXL (CC).crd (twFrL (qCar PRo) secF τ frL)
    (twFrRL (qCar PRo) secR τ frRL) (fun _ _ _ => 0) plainML R.σ 0 t (p 0) a)

variable
  (frL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Matrix (Fin (CC).k) (Fin (CC).k) R.L.K)
  (frRL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Matrix (Fin (CC).k) (Fin (CC).k) R.L.K)
  (plainML : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → I.J₀ →
    Matrix (Fin (CC).sd) (Fin (CC).sd) R.L.K)
  (secF : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Fin (CC).k × Fin (CC).k → Fin 2)
  (secR : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Fin (CC).k × Fin (CC).k → Fin 2)

/-- **The table of a role at the cut is its strand matrix**: at every law path and every twist (the twist zero when the
role has no carrier) the table of the matrix part of the role is its strand matrix at the slot frames. -/
def CutQTRoleTable (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) : Prop :=
  ∀ (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (refs : TagRefs)
    (p : Path I.J₀ ((PSig).input (Fin.castAdd (physTables T R).letters ((PRo).coupon k))))
    (q : Path I.J₀ ((PSig).output (Fin.castAdd (physTables T R).letters ((PRo).coupon k)))) (τ : Fin 2),
    (carrierPos k = none → τ = 0) → LAW G' t (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs) p q →
      TAB G' t (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs) p q τ =
        STM t (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs) p τ

/-- **The table of the reader of a sort letter at the cut is its strand matrix** at every law path and every twist
(the twist zero when the reader has no carrier). -/
def CutQTReaderTable (x : Fin (physTables T R).letters) : Prop :=
  ∀ (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (refs : TagRefs)
    (p : Path I.J₀ ((PSig).input (Fin.natAdd (physTables T R).signature.coupons x)))
    (q : Path I.J₀ ((PSig).output (Fin.natAdd (physTables T R).signature.coupons x))) (τ : Fin 2),
    (readerFlag PRo x = none → τ = 0) → LAW G' t (Fin.natAdd (physTables T R).signature.coupons x, refs) p q →
      TAB G' t (Fin.natAdd (physTables T R).signature.coupons x, refs) p q τ =
        STM t (Fin.natAdd (physTables T R).signature.coupons x, refs) p τ

/-- **The slot frames of the T-frame of type Q at the cut from the tables of the roles and of the readers**: the
tables of the roles (`hcoupon`) and of the readers of the sort letters (`hreader`) are their strand matrices, and the
tables of the atoms without a carrier vanish at the twist one (`hone`). -/
def cutQTSlotFramesOfParts
    (hcoupon : ∀ k, CutQTRoleTable d frL frRL plainML secF secR k)
    (hreader : ∀ x, IsSortT PRo x → CutQTReaderTable d frL frRL plainML secF secR x)
    (hone : ∀ (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (a : RefAtom PSig)
      (p : Path I.J₀ ((PSig).input a.1)) (q : Path I.J₀ ((PSig).output a.1)),
      xFlagC PRo (physRoleOf T R) a.1 = none → LAW G' t a p q → TAB G' t a p q 1 = 0) :
    CutQTSlotFrames d where
  frL := frL
  frRL := frRL
  plainML := plainML
  secF := secF
  secR := secR
  hphys G' t a p q τ hs hl :=
    hphys_of_parts PRo (physRoleOf T R)
      (fun t a p q τ => TAB G' t a p q τ) (fun t a p τ => STM t a p τ) (fun t a p q => LAW G' t a p q)
      (physRoles_coupon_roleOf T R) (physRoles_roleOf_coupon T R)
      (fun t k refs p q τ => hcoupon k G' t refs p q τ)
      (fun t x refs p q τ hx => hreader x hx G' t refs p q τ) (hone G') t a p q τ hs hl

/-- **The tables of the roles and of the readers at the cut**, one family of roles at a time. -/
structure CutQTRoleTables : Prop where
  root : CutQTRoleTable d frL frRL plainML secF secR .root
  copy : CutQTRoleTable d frL frRL plainML secF secR .copy
  counit : CutQTRoleTable d frL frRL plainML secF secR .counit
  split : ∀ o, CutQTRoleTable d frL frRL plainML secF secR (.split o)
  cup : ∀ o, CutQTRoleTable d frL frRL plainML secF secR (.cup o)
  edge : ∀ o, CutQTRoleTable d frL frRL plainML secF secR (.edge o)
  cap : ∀ o, CutQTRoleTable d frL frRL plainML secF secR (.cap o)
  evenField : ∀ r, CutQTRoleTable d frL frRL plainML secF secR (.evenField r)
  oddField : ∀ r o, CutQTRoleTable d frL frRL plainML secF secR (.oddField r o)
  oddLeaf : ∀ r o, CutQTRoleTable d frL frRL plainML secF secR (.oddLeaf r o)
  exch : ∀ ℓ o, CutQTRoleTable d frL frRL plainML secF secR (.exch ℓ o)
  swap : ∀ ℓ ℓ', CutQTRoleTable d frL frRL plainML secF secR (.swap ℓ ℓ')
  block : ∀ w, CutQTRoleTable d frL frRL plainML secF secR (.block w)
  reader : ∀ x, IsSortT PRo x → CutQTReaderTable d frL frRL plainML secF secR x

variable {d frL frRL plainML secF secR} in
/-- **Every role has its table** when every family of roles has. -/
theorem CutQTRoleTables.coupon (H : CutQTRoleTables d frL frRL plainML secF secR)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    CutQTRoleTable d frL frRL plainML secF secR k := by
  cases k with
  | root => exact H.root
  | copy => exact H.copy
  | counit => exact H.counit
  | split o => exact H.split o
  | cup o => exact H.cup o
  | edge o => exact H.edge o
  | cap o => exact H.cap o
  | evenField r => exact H.evenField r
  | oddField r o => exact H.oddField r o
  | oddLeaf r o => exact H.oddLeaf r o
  | exch ℓ o => exact H.exch ℓ o
  | swap ℓ ℓ' => exact H.swap ℓ ℓ'
  | block w => exact H.block w

variable {d frL frRL plainML secF secR} in
/-- **The slot frames of the T-frame of type Q at the cut from the tables of the families of roles.** -/
def CutQTRoleTables.frames (H : CutQTRoleTables d frL frRL plainML secF secR)
    (hone : ∀ (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (a : RefAtom PSig)
      (p : Path I.J₀ ((PSig).input a.1)) (q : Path I.J₀ ((PSig).output a.1)),
      xFlagC PRo (physRoleOf T R) a.1 = none → LAW G' t a p q → TAB G' t a p q 1 = 0) :
    CutQTSlotFrames d :=
  cutQTSlotFramesOfParts d frL frRL plainML secF secR H.coupon H.reader hone

end Over

section Frames

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T} {hμ : I.μ = 2}
  {extra : Finset ℂ} {R : PhysRecordField P (physCover T extra)} {G : CutQGauge I hμ R}
  (d : CutQSplitDataG I hμ R G)

open scoped Notation.PRo Notation.PSig_2 Notation.CC

set_option hygiene false in
local notation "STRc" => fun w o => toListS (sOf PRo) w (tupCoordsQ (sOf PRo) (CC).Q.gr₀ (CC).Q.tup₀ (CC).crd w o)

variable
  (Bl : List (Fin I.D) → ∀ a : RefAtom PSig, I.J₀ → I.J₀ →
    Matrix (WordIdx (CC).Cq.dim₀ ((PSig).output a.1)) (WordIdx (CC).Cq.dim₀ ((PSig).input a.1)) ℂ)
  (swapU : ∀ ℓ ℓ' : LineLetter Lf.period, I.J₀ → I.Gl →
    QAtomBlock (CC).Cq.dim₀ (Fin.castAdd (physTables T R).letters ((PRo).coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin (physTables T R).signature.coupons, I.J₀ → I.Gl →
    QAtomBlock (CC).Cq.dim₀ (Fin.castAdd (physTables T R).letters c))
  (lineIdx : LineLetter Lf.period → I.J₀ → Fin (CC).k × Fin (CC).k)

/-- The tuples of type Q at the cut have at least one index. -/
theorem cutQSplitData_k_neZero : NeZero (CutQSplitData.coords d).k := ⟨Nat.succ_ne_zero _⟩

attribute [local instance] cutQSplitData_k_neZero

set_option hygiene false in
local notation "KBW" => qTagKeyBlocksW PRo I.tagTr I.lineR Bl swapU blockU lineIdx

/-- **The slot frame of the letters at the cut**: the letters read off by keys of the matrix parts at the tags, with
the key sets of the implementers (`qTagKeyBlocksW`), at the plain parities zero. -/
def cutQTFrL := qKeyFrL (G := I.Gl) R.L.complexEmbedding (CC).crd (fun _ => 0) KBW STRc

/-- **The slot frame of the readers at the cut**: the reader letters read off by keys, at the transitions of the
readers of the typed `X` after the tag. -/
def cutQTFrRL := qKeyFrRL (G := I.Gl) I.tagTr (fun o l v => cutTrXL o l (I.tagTr v • l)) R.L.complexEmbedding
  (CC).crd KBW STRc

/-- **The plain letters at the cut** read off by keys, at the plain parities zero. -/
def cutQTPlainML := qKeyPlainML (G := I.Gl) R.L.complexEmbedding (CC).crd (fun _ => 0) KBW STRc

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
