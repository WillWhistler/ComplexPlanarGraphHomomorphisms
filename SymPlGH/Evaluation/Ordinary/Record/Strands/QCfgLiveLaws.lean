module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLiveUnitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGuard
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The unit laws of a configured family of type Q on the matrix parts of the live coordinates

See Lemma 17.27.

A configured family is its family between the projectors of the readers. When the units of the slots of the
coordinates commute with the projectors of the tags and the grade projectors, which keep the labels, the configured
Kronecker block carries the units that the family carries on the fibres (`cfg_comm`, …), so the restriction of the
configured family to the live coordinates carries the units of the slots of the matrix parts beside the identity on the
bits (`CutGaugeQ.krW_comm_live_cfg`, `krW_out_live_cfg`, `krW_in_live_cfg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ Notation.GQ
  Notation.GG_2_strands Notation.PΦ_strands Notation.CRow Notation.CCol SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC
  Notation.CoreQ Notation.BitK_BitY Notation.K₀ Notation.LK

namespace CutGaugeQ

open Classical

variable (hQ : GQ) (hσ : Function.Injective σ') (hlA2 : ∀ l m, lA l m * lA l m = 1)
  (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
include hQ
variable (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (Pr Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
  (hPl : ∀ x t s s', Pr x t s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hcP : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pr x t =
    Pr x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPg : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pg x t =
    Pg x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PΦ).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PΦ).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

open scoped Notation.CF_WO_etc

include hPl hPgl hcP hcPg in
/-- **The restriction of a configured family of type Q carries the units of the slots of the matrix parts** beside the
identity on the bits, when its family carries the units of the gauge at the positions and the units of the slots of
the coordinates commute with the projectors of the tags and the grade projectors. -/
theorem krW_comm_live_cfg (bo bi : Bool) (a : RefAtom (withReaders T.signature)) (b c : J₀) (m m' : ℕ)
    (hm : m < (WO).length) (hm' : m' < (WI).length) (ho : ActsT ρ (WO)[m]) (hi : ActsT ρ (WI)[m'])
    (i : Blk) (r s : Fin B)
    (hF : shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG bo i r s) (WO) m b c * Ψ a b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG bi i r s) (WI) m' b c) :
    krW (QC).sp (posOp (WO) (PosFam.single m (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) i r s))) 1 *
        (CF) a b c =
      (CF) a b c *
        krW (QC).sp (posOp (WI) (PosFam.single m' (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bi) i r s))) 1 := by
  have hK := cfg_comm ρ roleOf Pr Pg Ψ hPl hPgl a b c (letterOps (ActsT ρ) (hQ.cutSlotQ hσ bo) i r s)
    (letterOps (ActsT ρ) (hQ.cutSlotQ hσ bi) i r s) (hQ.labels_cutSlotQ hσ bo i r s) (hQ.labels_cutSlotQ hσ bi i r s)
    (letterComm_outProj ρ roleOf PΦ (someL σ') Pr Pg _ (hcP bo i r s) (hcPg bo i r s) a)
    (letterComm_inProj roleOf PΦ (someL σ') Pr Pg _ (hcP bi i r s) (hcPg bi i r s) a) m m'
    (by rw [hQ.shapeAt_cutSlotQ hσ bo i r s _ m hm ho, hQ.shapeAt_cutSlotQ hσ bi i r s _ m' hm' hi]; exact hF)
  have e := krW_comm_of_posOp (K := K₀) (live := LK) (C := QC)
    (kronFam PΦ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
      (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
      (cfgFamily ρ roleOf PΦ (someL σ') Pr Pg Ψ)) a b c
    (hQ.posSplit_slotQ hσ hlA2 hlX2 bo m i r s) (hQ.posSplit_slotQ hσ hlA2 hlX2 bi m' i r s) hK
  rw [posOp_single_id, posOp_single_id] at e
  exact e

include hPl hPgl hcP hcPg in
/-- **The restriction of a configured family of type Q carries the units of two slots alike on its output** when its
family carries the units of the gauge alike and the units of the slots commute with the projectors. -/
theorem krW_out_live_cfg (b₁ b₂ : Bool) (a : RefAtom (withReaders T.signature)) (b c : J₀) (m₁ m₂ : ℕ)
    (hm₁ : m₁ < (WO).length) (hm₂ : m₂ < (WO).length) (h₁ : ActsT ρ (WO)[m₁]) (h₂ : ActsT ρ (WO)[m₂])
    (i : Blk) (r₁ s₁ r₂ s₂ : Fin B)
    (hF : shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₁ i r₁ s₁) (WO) m₁ b c * Ψ a b c =
      shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₂ i r₂ s₂) (WO) m₂ b c * Ψ a b c) :
    krW (QC).sp (posOp (WO) (PosFam.single m₁ (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b₁) i r₁ s₁))) 1 *
        (CF) a b c =
      krW (QC).sp (posOp (WO) (PosFam.single m₂ (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b₂) i r₂ s₂))) 1 *
        (CF) a b c := by
  have hK := cfg_out ρ roleOf Pr Pg Ψ hPl hPgl a b c (letterOps (ActsT ρ) (hQ.cutSlotQ hσ b₁) i r₁ s₁)
    (letterOps (ActsT ρ) (hQ.cutSlotQ hσ b₂) i r₂ s₂) (hQ.labels_cutSlotQ hσ b₁ i r₁ s₁)
    (hQ.labels_cutSlotQ hσ b₂ i r₂ s₂)
    (letterComm_outProj ρ roleOf PΦ (someL σ') Pr Pg _ (hcP b₁ i r₁ s₁) (hcPg b₁ i r₁ s₁) a)
    (letterComm_outProj ρ roleOf PΦ (someL σ') Pr Pg _ (hcP b₂ i r₂ s₂) (hcPg b₂ i r₂ s₂) a) m₁ m₂
    (by rw [hQ.shapeAt_cutSlotQ hσ b₁ i r₁ s₁ _ m₁ hm₁ h₁, hQ.shapeAt_cutSlotQ hσ b₂ i r₂ s₂ _ m₂ hm₂ h₂]; exact hF)
  have e := krW_out_of_posOp (K := K₀) (live := LK) (C := QC)
    (kronFam PΦ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
      (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
      (cfgFamily ρ roleOf PΦ (someL σ') Pr Pg Ψ)) a b c
    (hQ.posSplit_slotQ hσ hlA2 hlX2 b₁ m₁ i r₁ s₁) (hQ.posSplit_slotQ hσ hlA2 hlX2 b₂ m₂ i r₂ s₂) hK
  rw [posOp_single_id, posOp_single_id] at e
  exact e

include hPl hPgl hcP hcPg in
/-- **The restriction of a configured family of type Q carries the units of two slots alike on its input** when its
family carries the units of the gauge alike after it and the units of the slots commute with the projectors. -/
theorem krW_in_live_cfg (b₁ b₂ : Bool) (a : RefAtom (withReaders T.signature)) (b c : J₀) (m₁ m₂ : ℕ)
    (hm₁ : m₁ < (WI).length) (hm₂ : m₂ < (WI).length) (h₁ : ActsT ρ (WI)[m₁]) (h₂ : ActsT ρ (WI)[m₂])
    (i : Blk) (r₁ s₁ r₂ s₂ : Fin B)
    (hF : Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₁ i r₁ s₁) (WI) m₁ b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₂ i r₂ s₂) (WI) m₂ b c) :
    (CF) a b c *
        krW (QC).sp (posOp (WI) (PosFam.single m₁ (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b₁) i r₁ s₁))) 1 =
      (CF) a b c *
        krW (QC).sp (posOp (WI) (PosFam.single m₂ (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b₂) i r₂ s₂))) 1 := by
  have hK := cfg_in ρ roleOf Pr Pg Ψ hPl hPgl a b c (letterOps (ActsT ρ) (hQ.cutSlotQ hσ b₁) i r₁ s₁)
    (letterOps (ActsT ρ) (hQ.cutSlotQ hσ b₂) i r₂ s₂) (hQ.labels_cutSlotQ hσ b₁ i r₁ s₁)
    (hQ.labels_cutSlotQ hσ b₂ i r₂ s₂)
    (letterComm_inProj roleOf PΦ (someL σ') Pr Pg _ (hcP b₁ i r₁ s₁) (hcPg b₁ i r₁ s₁) a)
    (letterComm_inProj roleOf PΦ (someL σ') Pr Pg _ (hcP b₂ i r₂ s₂) (hcPg b₂ i r₂ s₂) a) m₁ m₂
    (by rw [hQ.shapeAt_cutSlotQ hσ b₁ i r₁ s₁ _ m₁ hm₁ h₁, hQ.shapeAt_cutSlotQ hσ b₂ i r₂ s₂ _ m₂ hm₂ h₂]; exact hF)
  have e := krW_in_of_posOp (K := K₀) (live := LK) (C := QC)
    (kronFam PΦ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
      (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
      (cfgFamily ρ roleOf PΦ (someL σ') Pr Pg Ψ)) a b c
    (hQ.posSplit_slotQ hσ hlA2 hlX2 b₁ m₁ i r₁ s₁) (hQ.posSplit_slotQ hσ hlA2 hlX2 b₂ m₂ i r₂ s₂) hK
  rw [posOp_single_id, posOp_single_id] at e
  exact e

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
