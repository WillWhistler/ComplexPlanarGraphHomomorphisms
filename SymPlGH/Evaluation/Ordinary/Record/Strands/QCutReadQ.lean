module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutHkeyQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutPatRolesQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QHreadLF
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QPortsShift
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGuardBlind
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the guarded roles read off at the cut, type Q

See Lemma 17.27.

At the cut the nonzero entries of the sector-blind matrix part of the configured family at a guarded role lie in the
sets of matrix parts of its ports (`blindM_guard_ports` with the ports of the blocks, `ports_one_twoS`, …), so the
condition of the role holds there (`copy_pat_cut`, …) and the matrix part is keyed (`copy_hkey_cfg`, …); the letters
of the role are therefore read off from the sector-blind matrix part of the family at the tags (`hread_role_LF`): the
hypothesis `hread` of the tables of the roles (`copy_hread_cut`, …).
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

open scoped Notation.KBc Notation.CFG Notation.AT

include hΨ hFc hinj in
/-- **The nonzero entries of the sector-blind matrix part of the configured family at a guarded role lie in the sets of
matrix parts of the ports** of its block at the configuration of the tags (`blindM_guard_ports`), at the cut. -/
theorem guard_cfg_ports_cut (k : CompiledRole N W) (hk : isGuardedRole k = true) (refs : TagRefs)
    (h : AT k refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT k refs) p = some q)
    (Qo Qi : ℕ → ∀ x : Fin T.letters, Fin (pdim PG (someL σ') x) → Prop)
    (hport : ∀ o i, guardBlk ρ roleOf tagTr lineR PG σ' Pt Pgt Fam k (CFG t refs) (p 0) o i ≠ 0 →
      WordIn Qo _ o ∧ WordIn Qi _ i)
    (o : WordIdx (QCQ).dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (QCQ).dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : blindM (CFt t) Btc TWc (AT k refs) (p 0) (p (Fin.last _)) o i ≠ 0) :
    WordIn₀ (LiftSet₀ (QCQ).sp (LiveSet (fullCoords PG (someL σ')) LKG Qo)) _ o ∧
      WordIn₀ (LiftSet₀ (QCQ).sp (LiveSet (fullCoords PG (someL σ')) LKG Qi)) _ i := by
  have eL := blindM_LF_cfg ρ roleOf PG σ' Pt Pgt Fam LKG hΨ Btc TWc t _ h (p 0) (p (Fin.last _))
  exact blindM_guard_ports ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ hFc hinj k hk
    refs h t p q hlaw Qo Qi hport o i (by rw [eL]; exact hne)

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz in
/-- **The letters of a copy at the cut are read off from the sector-blind matrix part of the family at the tags**
(the hypothesis `hread` of `qM₀TableK_copy`): its nonzero entries lie in the sets of the ports of the copy, where the
copy condition holds and the matrix part is keyed. -/
theorem copy_hread_cut (refs : TagRefs) (h : AT .copy refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .copy refs) p = some q)
    (hgl : tagTr (CFG t refs).1 = tagTr (CFG t refs).2.2 * tagTr (CFG t refs).2.1)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT .copy refs₀) 0 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT .copy refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hQ₁ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT .copy refs₀) 1 y = Pt y (CFG t refs).2.2)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') WOC 1 (p 0) (p (Fin.last _)) *
          Fam (List.ofFn t) (AT .copy refs) (p 0) (p (Fin.last _)) =
        Fam (List.ofFn t) (AT .copy refs) (p 0) (p (Fin.last _)) *
          shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') WIC 0 (p 0) (p (Fin.last _)))
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r' r) WOC 0 (p 0) (p (Fin.last _)) *
          Fam (List.ofFn t) (AT .copy refs) (p 0) (p (Fin.last _)) =
        shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG false i r r') WOC 1 (p 0) (p (Fin.last _)) *
          Fam (List.ofFn t) (AT .copy refs) (p 0) (p (Fin.last _)))
    (hBt : Btc (AT .copy refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT .copy refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT .copy refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT .copy refs₀) (p 0) (p (Fin.last _)))
    (hL : (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) (p 0)) =
      keyLetters κ (copyPos crd) 0 (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz)
        .copy (CFG t refs) (p 0) o i) (fun o => STRf _ o) (fun i => STRf _ i))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (CopyCond crd (cfgTr tagTr t refs)) (copyPos crd)
      (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT .copy refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) .copy rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ports_one_twoS ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hshift .copy
      (ρ.letter .even) (ρ.letter .even) (ρ.letter .even) (isSortT_even ρ) (copy_input ρ (ρ.coupon .copy) rfl)
      (copy_output ρ (ρ.coupon .copy) rfl) (CFG t refs) hP hQ₀ hQ₁ (p 0) o' i' hne')
  have hkey := hQ.copy_hkey_cfg ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt
    roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub refs (p 0) (p (Fin.last _)) hF1 hF2 _ _ _ _ _ _ hnzc
  refine hread_role_LF ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG hΨ hFc hinj Btz τz κ crd par STRf swapU blockU
    lineIdx Btc TWc .copy rfl (fun j => ![Slot.copyR, Slot.copyC, Slot.copyU] j) (CopyCond crd (cfgTr tagTr t refs))
    (copyPos crd) 0 refs h t p q hlaw hBt hτ hL
    (fun ys xs ys' xs' h₁ h₂ hp => copyPos_det crd _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey hbb hcov
  obtain ⟨ho, hi⟩ := hnzc o i hne
  exact hQ.copy_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt
    (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 hgl _ _ _ _ _ _ (by simp) (by simp) rfl o i ho hi

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
