module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadSignedQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutHkeyImplQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QHreadKeySets
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the gates through implementers read off at the cut, type Q

See Lemma 17.27.

When the fibres of the coupon map of an edge, a line exchange, a field insertion, an odd field or an odd leaf carry
the units of the gauge through the implementers of its gate (Lemma 17.27), the letters of the key blocks with the
key sets of the implementers (`cutEdgeKeys`, `cutExchKeys`, `CutEvenKeys`, `CutOddKeys`, `CutLeafKeys`) are read off
from the sector-blind matrix part of the family at the tags (`edge_hread_cut_impl`, …: the hypotheses `hread` of
`qM₀TableK_edge`, … at the parities zero), the keying with rank one off the carrier from `*_hkey_cfg_impl`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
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

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K) [Nonempty Blk]

open scoped Notation.GG_2_strands Notation.PG Notation.QTup Notation.TupQ Notation.CRow Notation.CCol Notation.CoreOf
  Notation.RowOf Notation.ColOf

variable (hσ : Function.Injective σ')

variable (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  {Gq : Type} [CommGroup Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
  (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k') (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)

open scoped Notation.QT_strands SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC Notation.K₀ Notation.LK Notation.TupF

open Classical

variable {d : ℕ} (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)

variable [Nonempty Gq] {sd : ℕ} [NeZero sd] (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (tg : Fin d → G')
  (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
  (blkXv : Bool → Fin d → Blk × Blk)
  (hblkX : ∀ b v t, InSupp (Pt (ρ.letter (.odd b)) v) t → (CoreOf _ t).2.2.1 = blkXv b v)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (Pr Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (hPl : ∀ x t s s', Pr x t s s' ≠ 0 → coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hcP : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pr x t =
    Pr x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPg : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pg x t =
    Pg x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (sec : ∀ x, Fin ((hQ.qCoords hlA2 hlX2 hσ).dim₀ x) → Fin 2)
  (hsec : ∀ b x h m r, sec x ((hQ.slotQ hσ hlA2 hlX2 b x h).set m r) = sec x m)
  (Bt : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

open scoped Notation.CF_strands Notation.BM Notation.QPS Notation.STR SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AC
  Notation.WOC Notation.WIC Notation.WOK Notation.WIK Notation.AK Notation.UQ

variable [NeZero d] {Dp : ℕ} {e : Fin d ≃ Fin Dp} [MulAction Gq J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (Pgt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψt : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (tagTr : Fin d → Gq)
  (hgrPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → grT PG (someL σ') gr (ρ.letter .even) t = tagTr v)
  (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
    (coordLabels PG (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels PG (someL σ') x s).1)
  (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
    Ψt a (tagPointAt ι e t (idx a)) =
      cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t))
        (Fam (List.ofFn t)) a)
  (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
    Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hPlz : ∀ z x t s s', ptAt PG (someL σ') Pt z x t s s' ≠ 0 →
    coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hPglz : ∀ z x t s s', ptAt PG (someL σ') Pgt z x t s s' ≠ 0 →
    coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hcPz : ∀ z b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * ptAt PG (someL σ') Pt z x t =
    ptAt PG (someL σ') Pt z x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPgz : ∀ z b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * ptAt PG (someL σ') Pgt z x t =
    ptAt PG (someL σ') Pgt z x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Btz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (τz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ ((withReaders T.signature).output a.1) →
      WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ ((withReaders T.signature).input a.1) → Fin 2)
  (κ : Lp.K →+* ℂ) (par : Fin sd → ZMod 2)
  (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → Gq →
    QAtomBlock (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin T.signature.coupons, J₀ → Gq →
    QAtomBlock (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ (Fin.castAdd T.letters c))
  (lineIdx : LineLetter N → J₀ → Fin (qCodeN σ' P G' Blk B K) × Fin (qCodeN σ' P G' Blk B K))
  (Btc : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)

open scoped Notation.QCQ_strands Notation.LKG Notation.TWc Notation.STRf Notation.LFt Notation.CFt

variable {kyE : Bool → Fin 4 → Prop} {kyX : LineLetter N → Bool → Fin 6 → Prop} {kyEv : Fin N → Fin 3 → Prop}
  {kyO : Fin N → Bool → Fin 4 → Prop} {kyL : Fin N → Bool → Fin 3 → Prop}

open scoped Notation.QBB_KBE_etc Notation.CFG Notation.AT

variable (trXL : Bool → J₀ → J₀ → Gq)
  (hgrXL : ∀ b (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), grT PG (someL σ') gr (ρ.letter (.odd b)) t =
    trXL b (coordLabels PG (someL σ') _ t).1 (coordLabels PG (someL σ') _ t).2)
  (hshiftX : ∀ b v (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), InSupp (Pt (ρ.letter (.odd b)) v) t →
    (coordLabels PG (someL σ') _ t).2 = tagTr v • (coordLabels PG (someL σ') _ t).1)
  (hgrL : ∀ (ℓ : LineLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))),
    grT PG (someL σ') gr (ρ.letter (CompiledLetter.ofLine ℓ)) t = 1)

variable (hLD : LineDims ρ lineR PG (someL σ'))

open scoped Notation.GU Notation.FAt Notation.SHc


include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hblkX in
/-- **The letters of an edge at the cut through its two implementers are read off from the sector-blind matrix part of
the family at the tags** by the key set of the implementers, when the fibres of its coupon map carry the units of the
gauge through
the implementers (`hF…`; the hypothesis `hread` of `qM₀TableK_edge` at the parities zero). -/
theorem edge_hread_cut_impl
    (b : Bool) (JΨ JΦ : UnitImpl Blk B) (refs : TagRefs) (h : AT (.edge b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.edge b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.edge b) refs₀) 0 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.edge b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.edge b) * SHc (GU MR i r' r) (WIK (.edge b)) 0 =
        SHc (GU (unitConjF JΨ ML) i r r') (WOK (.edge b)) 0 * FAt (.edge b))
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.edge b) * SHc (GU ML i r' r) (WIK (.edge b)) 0 =
        SHc (GU (unitConjF JΦ MR) i r r') (WOK (.edge b)) 0 * FAt (.edge b))
    (hBt : Btc (AT (.edge b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.edge b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.edge b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.edge b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (EdgeCond crd (cfgTrX tagTr lineR trXL (.edge b) t refs (p 0))) (edgePos crd) (fun j => frCfg (qKeyFrL κ
      crd (fun _ => 0) KBE STRf) t refs (Slot.edge b j) (p 0))
      (fun o i => κ (edgeSign (fun _ => 0) (STRf _ i)) *
        blindM (LFt t) Btc TWc (AT (.edge b) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.edge b) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ports_one_one ρ roleOf tagTr lineR PG σ' Pt Pgt Fam (.edge b) (ρ.letter (.odd b))
      (ρ.letter (.odd b)) (edge_input ρ b) (edge_output ρ b) (CFG t refs) hP hQ₀ (p 0) o' i' hne')
  have hkey := hQ.edge_hkey_cfg_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt blkXv hblkX roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz
      _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub (fun bb x i r s v => hcPz [v] bb i r s x 0)
    b refs (p 0) (p (Fin.last _)) JΨ JΦ hF1 hF2 _ _ _ _ _ _ hnzc
  have hr := hread_role_LFS (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam
    LKG hΨ hFc hinj Btz τz κ crd
    (fun _ => 0) STRf swapU blockU lineIdx Btc TWc (.edge b) rfl (fun j => Slot.edge b j) (EdgeCond crd (cfgTrX tagTr
      lineR trXL (.edge b) t refs (p 0))) (edgePos crd) (if b then 2 else 1) (cutEdgeKeys b) refs h t p
    q hlaw hBt hτ
    (edge_hLW (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG Btz τz κ
      crd STRf swapU blockU lineIdx b t refs (p 0))
    (fun ys xs ys' xs' h₁ h₂ hp => edgePos_det crd _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey.1 hkey.2
      (cutEdgeKeys_carrier b) hbb hcov
  · have e : (fun o i => κ (edgeSign (fun _ => (0 : ZMod 2)) (STRf _ i)) *
        blindM (LFt t) Btc TWc (AT (.edge b) refs) (p 0) (p (Fin.last _)) o i) =
        fun o i => blindM (LFt t) Btc TWc (AT (.edge b) refs) (p 0) (p (Fin.last _)) o i := by
      funext o i
      rw [edgeSign_par_zero, map_one, one_mul]
    rw [e]
    exact hr
  · obtain ⟨ho, hi⟩ := hnzc o i hne
    exact hQ.edge_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt
      trXL hgrXL hshiftX hgrL b (p 0) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _ rfl (by simp) rfl
      (by simp) o i ho hi

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL hblkX in
/-- **The letters of a line exchange at the cut through its two implementers are read off from the sector-blind matrix
part of the family at the tags** by the key set of the implementers, when the fibres of its coupon map carry the units
of the gauge through
the implementers (`hF…`; the hypothesis `hread` of `qM₀TableK_exch` at the parities zero). -/
theorem exch_hread_cut_impl
    (ℓ : LineLetter N) (b : Bool) (JL JR : UnitImpl Blk B) (refs : TagRefs) (h : AT (.exch ℓ b) refs ∈ S) (t : Fin kt →
      Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.exch ℓ b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.exch ℓ b) refs₀) 1 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.exch ℓ b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF JL ML) i r r') (WOK (.exch ℓ b)) 0 * FAt (.exch ℓ b) =
        FAt (.exch ℓ b) * SHc (GU ML i r r') (WIK (.exch ℓ b)) 1)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF JR MR) i r r') (WOK (.exch ℓ b)) 0 * FAt (.exch ℓ b) =
        FAt (.exch ℓ b) * SHc (GU MR i r r') (WIK (.exch ℓ b)) 1)
    (hBt : Btc (AT (.exch ℓ b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.exch ℓ b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.exch ℓ b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.exch ℓ b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (ExchCond crd (cfgTrX tagTr lineR trXL (.exch ℓ b) t refs (p 0)) 1) (exchPos crd) (fun j => frCfg
      (qKeyFrL κ crd (fun _ => 0) KBX STRf) t refs (Slot.exch ℓ b j) (p 0))
      (fun o i => κ (exchSg (fun _ => 0) (STRf _ i)) *
        blindM (LFt t) Btc TWc (AT (.exch ℓ b) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.exch ℓ b) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ports_exchS ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hLD hshift (.exch ℓ b) ℓ (ρ.letter (.odd b))
      (isSortT_odd ρ b) (exch_input ρ ℓ b) (exch_output ρ ℓ b) (CFG t refs) hP hQ₀ (p 0) o' i' hne')
  have hkey := hQ.exch_hkey_cfg_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt blkXv hblkX roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz
      _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub (fun bb x i r s v => hcPz [v] bb i r s x 0)
    ℓ b refs (p 0) (p (Fin.last _)) JL JR hF1 hF2 _ _ _ _ _ _ hnzc
  have hr := hread_role_LFS (kyE := kyE) (kyEv := kyEv) (kyO := kyO) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam
    LKG hΨ hFc hinj Btz τz κ crd
    (fun _ => 0) STRf swapU blockU lineIdx Btc TWc (.exch ℓ b) rfl (fun j => Slot.exch ℓ b j) (ExchCond crd (cfgTrX
      tagTr lineR trXL (.exch ℓ b) t refs (p 0)) 1) (exchPos crd) (if b then 2 else 1) (cutExchKeys ℓ b) refs h t p
    q hlaw hBt hτ
    (exch_hLW (kyE := kyE) (kyEv := kyEv) (kyO := kyO) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG Btz τz κ
      crd STRf swapU blockU lineIdx ℓ b t refs (p 0))
    (fun ys xs ys' xs' h₁ h₂ hp => exchPos_det crd _ _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey.1 hkey.2
      (cutExchKeys_carrier ℓ b) hbb hcov
  · have e : (fun o i => κ (exchSg (fun _ => (0 : ZMod 2)) (STRf _ i)) *
        blindM (LFt t) Btc TWc (AT (.exch ℓ b) refs) (p 0) (p (Fin.last _)) o i) =
        fun o i => blindM (LFt t) Btc TWc (AT (.exch ℓ b) refs) (p 0) (p (Fin.last _)) o i := by
      funext o i
      rw [exchSg_par_zero, map_one, one_mul]
    rw [e]
    exact hr
  · obtain ⟨ho, hi⟩ := hnzc o i hne
    exact hQ.exch_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt
      trXL hgrXL hshiftX hgrL ℓ b (p 0) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _ lineR rfl
      (by simp) rfl (by simp) o i ho hi

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL in
/-- **The letters of the insertion of an even field at the cut through its two implementers are read off from the
sector-blind matrix part of the family at the tags** by the key set of the implementers, when the fibres of its coupon
map carry the units of the gauge through
the implementers (`hF…`; the hypothesis `hread` of `qM₀TableK_evenField` at the parities zero). -/
theorem evenField_hread_cut_impl
    (r₀ : Fin N) (JL JR : UnitImpl Blk B) (refs : TagRefs) (h : AT (.evenField r₀) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r₀)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r₀)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.evenField r₀) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.evenField r₀) refs₀) 1 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.evenField r₀) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF JL ML) i r r') (WOK (.evenField r₀)) 0 * FAt (.evenField r₀) =
        FAt (.evenField r₀) * SHc (GU ML i r r') (WIK (.evenField r₀)) 1)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF JR MR) i r r') (WOK (.evenField r₀)) 0 * FAt (.evenField r₀) =
        FAt (.evenField r₀) * SHc (GU MR i r r') (WIK (.evenField r₀)) 1)
    (hBt : Btc (AT (.evenField r₀) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.evenField r₀) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.evenField r₀) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.evenField r₀) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (EvenFieldCond crd (cfgTr tagTr t refs) 1) (evenFieldPos crd) (fun j => frCfg (qKeyFrL κ crd (fun _ => 0)
      KBV STRf) t refs (Slot.even r₀ j) (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT (.evenField r₀) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.evenField r₀) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ports_line_one ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hLD (.evenField r₀) (r₀, false)
      (ρ.letter .even) (ρ.letter .even) (evenField_input ρ r₀) (evenField_output ρ r₀) (CFG t refs) hP hQ₀ (p 0) o' i'
      hne')
  have hkey := hQ.evenField_hkey_cfg_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub (fun bb x i r s v => hcPz [v] bb i r s x 0)
    r₀ refs (p 0) (p (Fin.last _)) JL JR hF1 hF2 _ _ _ _ _ _ hnzc
  have hr := hread_role_LFS (kyE := kyE) (kyX := kyX) (kyO := kyO) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam
    LKG hΨ hFc hinj Btz τz κ crd
    (fun _ => 0) STRf swapU blockU lineIdx Btc TWc (.evenField r₀) rfl (fun j => Slot.even r₀ j) (EvenFieldCond crd
      (cfgTr tagTr t refs) 1) (evenFieldPos crd) 0 (CutEvenKeys r₀) refs h t p
    q hlaw hBt hτ
    (evenField_hLW (kyE := kyE) (kyX := kyX) (kyO := kyO) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG Btz τz
      κ crd (fun _ => 0) STRf swapU blockU lineIdx r₀ t refs (p 0))
    (fun ys xs ys' xs' h₁ h₂ hp => evenFieldPos_det crd _ _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey.1 hkey.2
      (cutEvenKeys_carrier r₀) hbb hcov
  · exact hr
  · obtain ⟨ho, hi⟩ := hnzc o i hne
    exact hQ.evenField_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr
      hgrPt trXL hgrXL hshiftX hgrL r₀ (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _ rfl rfl o i ho hi

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL hblkX in
/-- **The letters of the insertion of an odd field at the cut through its two implementers are read off from the
sector-blind matrix part of the family at the tags** by the key set of the implementers, when the fibres of its coupon
map carry the units of the gauge through
the implementers (`hF…`; the hypothesis `hread` of `qM₀TableK_oddField` at the parities zero). -/
theorem oddField_hread_cut_impl
    (r₀ : Fin N) (b : Bool) (JL JR : UnitImpl Blk B) (refs : TagRefs) (h : AT (.oddField r₀ b) refs ∈ S) (t : Fin kt →
      Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r₀ b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r₀ b)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.oddField r₀ b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.oddField r₀ b) refs₀) 1 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.oddField r₀ b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF JL ML) i r r') (WOK (.oddField r₀ b)) 0 * FAt (.oddField r₀ b) =
        FAt (.oddField r₀ b) * SHc (GU ML i r r') (WIK (.oddField r₀ b)) 1)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF JR MR) i r r') (WOK (.oddField r₀ b)) 0 * FAt (.oddField r₀ b) =
        FAt (.oddField r₀ b) * SHc (GU MR i r r') (WIK (.oddField r₀ b)) 1)
    (hBt : Btc (AT (.oddField r₀ b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.oddField r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.oddField r₀ b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.oddField r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (OddFieldCond crd (cfgTrX tagTr lineR trXL (.oddF r₀ b) t refs (p 0)) 1) (oddFieldPos crd) (fun j =>
      frCfg (qKeyFrL κ crd (fun _ => 0) KBO STRf) t refs (Slot.oddF r₀ b j) (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT (.oddField r₀ b) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.oddField r₀ b) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ports_line_one ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hLD (.oddField r₀ b) (r₀, !b)
      (ρ.letter .even) (ρ.letter (.odd b)) (oddField_input ρ r₀ b) (oddField_output ρ r₀ b) (CFG t refs) hP hQ₀ (p 0)
      o' i' hne')
  have hkey := hQ.oddField_hkey_cfg_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt blkXv hblkX roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz
      _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub (fun bb x i r s v => hcPz [v] bb i r s x 0)
    r₀ b refs (p 0) (p (Fin.last _)) JL JR hF1 hF2 _ _ _ _ _ _ hnzc
  have hr := hread_role_LFS (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam
    LKG hΨ hFc hinj Btz τz κ crd
    (fun _ => 0) STRf swapU blockU lineIdx Btc TWc (.oddField r₀ b) rfl (fun j => Slot.oddF r₀ b j) (OddFieldCond crd
      (cfgTrX tagTr lineR trXL (.oddF r₀ b) t refs (p 0)) 1) (oddFieldPos crd) 3 (CutOddKeys r₀ b) refs h t p
    q hlaw hBt hτ
    (oddField_hLW (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyL := kyL) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG Btz
      τz κ crd (fun _ => 0) STRf swapU blockU lineIdx r₀ b t refs (p 0))
    (fun ys xs ys' xs' h₁ h₂ hp => oddFieldPos_det crd _ _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey.1 hkey.2
      (cutOddKeys_carrier r₀ b) hbb hcov
  · exact hr
  · obtain ⟨ho, hi⟩ := hnzc o i hne
    exact hQ.oddField_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt
      trXL hgrXL hshiftX hgrL r₀ b (p 0) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _ rfl (by simp) rfl
      o i ho hi

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL hblkX in
/-- **The letters of an odd leaf at the cut through its implementer are read off from the sector-blind matrix part of
the family at the tags** by the key set of the implementers, when the fibres of its coupon map carry the units of the
gauge through
the implementers (`hF…`; the hypothesis `hread` of `qM₀TableK_oddLeaf` at the parities zero). -/
theorem oddLeaf_hread_cut_impl
    (r₀ : Fin N) (b : Bool) (J : UnitImpl Blk B) (refs : TagRefs) (h : AT (.oddLeaf r₀ b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r₀ b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r₀ b)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.oddLeaf r₀ b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.oddLeaf r₀ b) refs₀) 1 y = Pt y (CFG t refs).1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.oddLeaf r₀ b) * SHc (GU (unitConjF J ML) i r r') (WIK (.oddLeaf r₀ b)) 1 =
        FAt (.oddLeaf r₀ b) * SHc (GU MR i r r') (WIK (.oddLeaf r₀ b)) 1)
    (hBt : Btc (AT (.oddLeaf r₀ b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.oddLeaf r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.oddLeaf r₀ b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.oddLeaf r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (OddLeafCond crd (cfgTrX tagTr lineR trXL (.leaf r₀ b) t refs (p 0)) 1) (oddLeafPos crd) (fun j => frCfg
      (qKeyFrL κ crd (fun _ => 0) KBL STRf) t refs (Slot.leaf r₀ b j) (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT (.oddLeaf r₀ b) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.oddLeaf r₀ b) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ⟨wordIn_nil (oddLeaf_output ρ r₀ b)
      (PortSet ρ PG σ' Pt 0 (fun _ => (CFG t refs).1) (fun _ => (p 0, p 0))) o',
      ports_line_zero ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hLD (.oddLeaf r₀ b) (r₀, b) (ρ.letter (.odd b))
        (oddLeaf_input ρ r₀ b) (oddLeaf_output ρ r₀ b) (CFG t refs) hP (p 0) o' i' hne'⟩)
  have hkey := hQ.oddLeaf_hkey_cfg_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt blkXv hblkX roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz
      _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub (fun bb x i r s v => hcPz [v] bb i r s x 0)
    r₀ b refs (p 0) (p (Fin.last _)) J hF1 _ _ _ (fun o i h => (hnzc o i h).2)
  have hr := hread_role_LFS (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam
    LKG hΨ hFc hinj Btz τz κ crd
    (fun _ => 0) STRf swapU blockU lineIdx Btc TWc (.oddLeaf r₀ b) rfl (fun j => Slot.leaf r₀ b j) (OddLeafCond crd
      (cfgTrX tagTr lineR trXL (.leaf r₀ b) t refs (p 0)) 1) (oddLeafPos crd) 1 (CutLeafKeys r₀ b) refs h t p
    q hlaw hBt hτ
    (oddLeaf_hLW (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO) ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG Btz τz
      κ crd (fun _ => 0) STRf swapU blockU lineIdx r₀ b t refs (p 0))
    (fun ys xs ys' xs' h₁ h₂ hp => oddLeafPos_det crd _ _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey.1 hkey.2
      (cutLeafKeys_carrier r₀ b) hbb hcov
  · exact hr
  · obtain ⟨ho, hi⟩ := hnzc o i hne
    exact hQ.oddLeaf_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt
      trXL hgrXL hshiftX hgrL r₀ b (p 0) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _ lineR rfl
      (by simp) o i ho hi

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
