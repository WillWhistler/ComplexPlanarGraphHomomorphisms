module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCfgLiveLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTagComm
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBlindLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The unit laws of the sector-blind matrix parts of a configured family of type Q

See Lemma 17.27.

The units of the slots at the cut commute with the Kronecker operator of blocks of a letter on its word followed by the
empty word when the units of the gauge commute with the blocks (`CutGaugeQ.cutSlotQ_comm_readerKron`). So when the
projector of a typed `X` is such a Kronecker operator (the projector of a sort letter taken from its controlled
projector) the units of the slots commute with the projectors of the tags in the gauge (`cutSlotQ_comm_gaugePt_kron`),
and with both families of projectors read at a list of tags (`hcP_ptAt_gauge`, `hcPg_ptAt_gauge`): the hypotheses
`hcP`, `hcPg` of the unit laws of a configured family.

The twist at the hub is read off sectors kept by the slots of the matrix parts, so the unit laws of the restriction of a
configured family pass to its sector-blind matrix part (`cfgBlind_comm`, `cfgBlind_out`, `cfgBlind_in`): the unit laws
`hC`, `hR`, `hU` of the keyed matrix parts of the roles (`copy_keyedQL`, …) with the row slot (`false`) and the column
slot (`true`).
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

section Kron

variable (hQ : GQ) (hσ : Function.Injective σ')
include hQ

variable {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] {d : ℕ} [NeZero d]
  (famG : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y) (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (ptX : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
  (hfam : ∀ x (_ : ActsT ρ x) (t t' : Fin (pdim PΦ (someL σ') x)),
    coreT P GG σ' FamQ BlkQ MultQ x t = coreT P GG σ' FamQ BlkQ MultQ x t' →
      famT P GG σ' famG x t = famT P GG σ' famG x t')
  (Dq : ∀ (o : Bool) (_ : Fin d) (c c' : J₀), Matrix ((PΦ).Idx (.letter (someL σ' (ρ.letter (.odd o)))) c c')
    ((PΦ).Idx (.letter (someL σ' (ρ.letter (.odd o)))) c c') ℂ)
  (hpt : ∀ o v, ptX (ρ.letter (.odd o)) v =
    readerKron PΦ (someL σ') (ρ.letter (.odd o)) (fun c c' => listEndFib PΦ c c' (Dq o v c c')))
  (hDq : ∀ o v (b : Bool) (i : Blk) (r s : Fin B) (c c' : J₀),
    unitQ (ML := ML) (MR := MR) GG b i r s (ρ.letter (.odd o)) c c' * Dq o v c c' =
      Dq o v c c' * unitQ (ML := ML) (MR := MR) GG b i r s (ρ.letter (.odd o)) c c')

end Kron

section Blind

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
  (sec : ∀ x, Fin ((hQ.qCoords hlA2 hlX2 hσ).dim₀ x) → Fin 2)
  (hsec : ∀ b x h m r, sec x ((hQ.slotQ hσ hlA2 hlX2 b x h).set m r) = sec x m)
  (Bt : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

open scoped Notation.CF_WO_etc Notation.BM_US

include hsec in
/-- **The units of the slots of the matrix parts keep the sectors of the tuples** at their nonzero entries. -/
theorem keysW_sec_slotQ (b : Bool) (p : ℕ) (i : Blk) (r s : Fin B) (w : List (Fin T.letters))
    (j j' : WordIdx (QC).dim₀ w) (hne : (US w p b i r s) j j' ≠ 0) : keysW sec w j = keysW sec w j' :=
  keysW_of_posOp _ _ (keys_letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b) sec (hsec b) p i r s) w j j' hne

include hPl hPgl hcP hcPg hsec in
/-- **The sector-blind matrix part of a configured family of type Q carries the units of the slots of the matrix
parts** when its family carries the units of the gauge at the positions (the hypotheses `hC`, `hR` of the keyed matrix
parts of the roles). -/
theorem cfgBlind_comm (bo bi : Bool) (a : RefAtom (withReaders T.signature)) (b c : J₀) (m m' : ℕ)
    (hm : m < (WO).length) (hm' : m' < (WI).length) (ho : ActsT ρ (WO)[m]) (hi : ActsT ρ (WI)[m'])
    (i : Blk) (r s : Fin B)
    (hF : shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG bo i r s) (WO) m b c * Ψ a b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG bi i r s) (WI) m' b c) :
    (US (WO) m bo i r s) * (BM) a b c = (BM) a b c * (US (WI) m' bi i r s) := by
  have hX := hQ.krW_comm_live_cfg hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ bo bi a b c m m' hm hm' ho hi i r s hF
  have hL := hubSec_keep_out (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec bo m i r s (WO))
  have hR := hubSec_keep_in (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec bi m' i r s (WI))
  exact blindM_comm Bt (hubSec (QC) sec hub) a b c _ _ hX hL hR

include hPl hPgl hcP hcPg hsec in
/-- **The sector-blind matrix part of a configured family of type Q carries the units of two slots alike on its
output** when its family carries the units of the gauge alike (the hypothesis `hU` of the keyed matrix parts). -/
theorem cfgBlind_out (b₁ b₂ : Bool) (a : RefAtom (withReaders T.signature)) (b c : J₀) (m₁ m₂ : ℕ)
    (hm₁ : m₁ < (WO).length) (hm₂ : m₂ < (WO).length) (h₁ : ActsT ρ (WO)[m₁]) (h₂ : ActsT ρ (WO)[m₂])
    (i : Blk) (r₁ s₁ r₂ s₂ : Fin B)
    (hF : shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₁ i r₁ s₁) (WO) m₁ b c * Ψ a b c =
      shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₂ i r₂ s₂) (WO) m₂ b c * Ψ a b c) :
    (US (WO) m₁ b₁ i r₁ s₁) * (BM) a b c = (US (WO) m₂ b₂ i r₂ s₂) * (BM) a b c := by
  have hX := hQ.krW_out_live_cfg hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ b₁ b₂ a b c m₁ m₂ hm₁ hm₂ h₁ h₂ i r₁ s₁
    r₂ s₂ hF
  have hL₁ := hubSec_keep_out (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec b₁ m₁ i r₁ s₁ (WO))
  have hL₂ := hubSec_keep_out (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec b₂ m₂ i r₂ s₂ (WO))
  exact blindPart_out_eq (QC).sp _ _ _ _ _ hX hL₁ hL₂

include hPl hPgl hcP hcPg hsec in
/-- **The sector-blind matrix part of a configured family of type Q carries the units of two slots alike on its
input** when its family carries the units of the gauge alike after it. -/
theorem cfgBlind_in (b₁ b₂ : Bool) (a : RefAtom (withReaders T.signature)) (b c : J₀) (m₁ m₂ : ℕ)
    (hm₁ : m₁ < (WI).length) (hm₂ : m₂ < (WI).length) (h₁ : ActsT ρ (WI)[m₁]) (h₂ : ActsT ρ (WI)[m₂])
    (i : Blk) (r₁ s₁ r₂ s₂ : Fin B)
    (hF : Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₁ i r₁ s₁) (WI) m₁ b c =
      Ψ a b c * shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b₂ i r₂ s₂) (WI) m₂ b c) :
    (BM) a b c * (US (WI) m₁ b₁ i r₁ s₁) = (BM) a b c * (US (WI) m₂ b₂ i r₂ s₂) := by
  have hX := hQ.krW_in_live_cfg hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ b₁ b₂ a b c m₁ m₂ hm₁ hm₂ h₁ h₂ i r₁ s₁
    r₂ s₂ hF
  have hR₁ := hubSec_keep_in (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec b₁ m₁ i r₁ s₁ (WI))
  have hR₂ := hubSec_keep_in (QC) sec hub a b c _ (hQ.keysW_sec_slotQ hσ hlA2 hlX2 sec hsec b₂ m₂ i r₂ s₂ (WI))
  exact blindPart_in_eq (QC).sp _ _ _ _ _ hX hR₁ hR₂

end Blind

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
