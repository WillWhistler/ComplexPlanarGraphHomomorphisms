module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the guarded roles read off at the cut, type Q

See Lemma 17.27.

As for the copy (`copy_hread_cut`): the nonzero entries of the sector-blind matrix part of the configured family at a
split, a cup, a cap, an even or odd field or an odd leaf lie in the sets of matrix parts of its ports
(`guard_cfg_ports_cut` with `ports_one_twoS`, `ports_two_zeroS`, `ports_line_one`, `ports_line_zero`), where the
condition of the role holds (`split_pat_cut`, …) and the matrix part is keyed (`split_hkey_cfg`, …), so the letters of
the role are read off from the sector-blind matrix part of the family at the tags (`split_hread_cut`, `cup_hread_cut`,
`cap_hread_cut`, `evenField_hread_cut`, `oddField_hread_cut`, `oddLeaf_hread_cut`: the hypotheses `hread` of
`qM₀TableK_split`, …).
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

open scoped Notation.KBc Notation.KBcd Notation.CFG Notation.AT

variable (trXL : Bool → J₀ → J₀ → Gq)
  (hgrXL : ∀ b (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), grT PG (someL σ') gr (ρ.letter (.odd b)) t =
    trXL b (coordLabels PG (someL σ') _ t).1 (coordLabels PG (someL σ') _ t).2)
  (hshiftX : ∀ b v (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), InSupp (Pt (ρ.letter (.odd b)) v) t →
    (coordLabels PG (someL σ') _ t).2 = tagTr v • (coordLabels PG (someL σ') _ t).1)
  (hgrL : ∀ (ℓ : LineLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))),
    grT PG (someL σ') gr (ρ.letter (CompiledLetter.ofLine ℓ)) t = 1)

variable (hLD : LineDims ρ lineR PG (someL σ'))

open scoped Notation.UQc Notation.FAt Notation.SHc

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hblkX in
/-- **The letters of a split at the cut are read off from the sector-blind matrix part of the family at the tags**
(the hypothesis `hread` of `qM₀TableK_split`). -/
theorem split_hread_cut (b : Bool) (refs : TagRefs) (h : AT (.split b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.split b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.split b) refs₀) 0 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.split b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hQ₁ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.split b) refs₀) 1 y = Pt y (CFG t refs).2.2)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (UQc false i r r') (WOK (.split b)) 0 * FAt (.split b) =
        FAt (.split b) * SHc (UQc false i r r') (WIK (.split b)) 0)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (UQc true i r r') (WOK (.split b)) 1 * FAt (.split b) =
        FAt (.split b) * SHc (UQc true i r r') (WIK (.split b)) 0)
    (hF3 : ∀ (i : Blk) (r r' : Fin B),
      SHc (UQc true i r' r) (WOK (.split b)) 0 * FAt (.split b) =
        SHc (UQc false i r r') (WOK (.split b)) 1 * FAt (.split b))
    (hBt : Btc (AT (.split b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.split b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.split b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.split b) refs₀) (p 0) (p (Fin.last _)))
    (hL : (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (Slot.split b j) (p 0)) =
      keyLetters κ (splitPos crd) (if b then 2 else 1) (fun o i => qGuardBlk ρ tagTr lineR
        (qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz) (.split b) (CFG t refs) (p 0) o i)
        (fun o => STRf _ o) (fun i => STRf _ i))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (SplitCond crd (cfgTrX tagTr lineR trXL (.split b) t refs (p 0))) (splitPos crd)
      (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (Slot.split b j) (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT (.split b) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.split b) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ports_one_twoS ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hshift (.split b)
      (ρ.letter (.odd b)) (ρ.letter (.odd b)) (ρ.letter .even) (isSortT_odd ρ b) (split_input ρ b) (split_output ρ b)
      (CFG t refs) hP hQ₀ hQ₁ (p 0) o' i' hne')
  have hkey := hQ.split_hkey_cfg ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt
      blkXv hblkX
    roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub b refs (p 0) (p (Fin.last _))
    hF1 hF2 hF3 _ _ _ _ _ _ hnzc
  refine hread_role_LF ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG hΨ hFc hinj Btz τz κ crd par STRf swapU blockU
    lineIdx Btc TWc (.split b) rfl (fun j => Slot.split b j)
    (SplitCond crd (cfgTrX tagTr lineR trXL (.split b) t refs (p 0))) (splitPos crd)
    (if b then 2 else 1) refs h t p q hlaw
    hBt hτ hL
    (fun ys xs ys' xs' h₁ h₂ hp => splitPos_det crd _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey hbb hcov
  obtain ⟨ho, hi⟩ := hnzc o i hne
  exact hQ.split_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt trXL
    hgrXL hshiftX hgrL b (p 0) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _
    (by simp) (by simp) (by simp) (by simp) (by simp) o i ho hi

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hblkX in
/-- **The letters of a cup at the cut are read off from the sector-blind matrix part of the family at the tags**
(the hypothesis `hread` of `qM₀TableK_cup`). -/
theorem cup_hread_cut (b : Bool) (refs : TagRefs) (h : AT (.cup b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.cup b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.cup b) refs₀) 0 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.cup b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hQ₁ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.cup b) refs₀) 1 y = Pt y (CFG t refs).2.2)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (UQc false i r r') (WOK (.cup b)) 0 * FAt (.cup b) =
        FAt (.cup b) * SHc (UQc false i r r') (WIK (.cup b)) 0)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (UQc true i r r') (WOK (.cup b)) 1 * FAt (.cup b) =
        FAt (.cup b) * SHc (UQc true i r r') (WIK (.cup b)) 0)
    (hF3 : ∀ (i : Blk) (r r' : Fin B),
      SHc (UQc true i r' r) (WOK (.cup b)) 0 * FAt (.cup b) =
        SHc (UQc false i r r') (WOK (.cup b)) 1 * FAt (.cup b))
    (hBt : Btc (AT (.cup b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.cup b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.cup b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.cup b) refs₀) (p 0) (p (Fin.last _)))
    (hL : (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (Slot.cup b j) (p 0)) =
      keyLetters κ (cupPos crd) (if b then 3 else 2) (fun o i => qGuardBlk ρ tagTr lineR
        (qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz) (.cup b) (CFG t refs) (p 0) o i)
        (fun o => STRf _ o) (fun i => STRf _ i))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (CupCond crd (cfgTrX tagTr lineR trXL (.cup b) t refs (p 0))) (cupPos crd)
      (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (Slot.cup b j) (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT (.cup b) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.cup b) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ports_one_twoS ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hshift (.cup b)
      (ρ.letter .even) (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (isSortT_odd ρ b) (cup_input ρ b) (cup_output ρ b)
      (CFG t refs) hP hQ₀ hQ₁ (p 0) o' i' hne')
  have hkey := hQ.cup_hkey_cfg ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt
      blkXv hblkX
    roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub b refs (p 0) (p (Fin.last _))
    hF1 hF2 hF3 _ _ _ _ _ _ hnzc
  refine hread_role_LF ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG hΨ hFc hinj Btz τz κ crd par STRf swapU blockU
    lineIdx Btc TWc (.cup b) rfl (fun j => Slot.cup b j)
    (CupCond crd (cfgTrX tagTr lineR trXL (.cup b) t refs (p 0))) (cupPos crd) (if b then 3 else 2) refs h t p q hlaw
    hBt hτ hL
    (fun ys xs ys' xs' h₁ h₂ hp => cupPos_det crd _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey hbb hcov
  obtain ⟨ho, hi⟩ := hnzc o i hne
  exact hQ.cup_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt trXL
    hgrXL hshiftX hgrL b (p 0) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _
    (by simp) (by simp) (by simp) (by simp) (by simp) o i ho hi

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hblkX in
/-- **The letters of a cap at the cut are read off from the sector-blind matrix part of the family at the tags**
(the hypothesis `hread` of `qM₀TableK_cap`). -/
theorem cap_hread_cut (b : Bool) (refs : TagRefs) (h : AT (.cap b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.cap b) refs) p = some q)
    (hP₀ : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.cap b) refs₀) 0 y = Pt y (CFG t refs).1)
    (hP₁ : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.cap b) refs₀) 1 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.cap b) * SHc (UQc false i r r') (WIK (.cap b)) 1 =
        FAt (.cap b) * SHc (UQc true i r' r) (WIK (.cap b)) 0)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.cap b) * SHc (UQc false i r r') (WIK (.cap b)) 0 =
        FAt (.cap b) * SHc (UQc true i r' r) (WIK (.cap b)) 1)
    (hBt : Btc (AT (.cap b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.cap b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.cap b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.cap b) refs₀) (p 0) (p (Fin.last _)))
    (hL : (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (Slot.cap b j) (p 0)) =
      keyLetters κ (capPos crd) (if b then 1 else 2) (fun o i => qGuardBlk ρ tagTr lineR
        (qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz) (.cap b) (CFG t refs) (p 0) o i)
        (fun o => STRf _ o) (fun i => STRf _ i))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (CapCond crd (cfgTrX tagTr lineR trXL (.cap b) t refs (p 0))) (capPos crd)
      (fun j => frCfg (qKeyFrL κ crd par KBc STRf) t refs (Slot.cap b j) (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT (.cap b) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have hnzc := hQ.guard_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) (.cap b) rfl refs h t p q hlaw _ _
    (fun o' i' hne' => ⟨wordIn_nil (cap_output ρ b)
      (PortSet ρ PG σ' Pt 0 (fun _ => (CFG t refs).1) (fun _ => (p 0, p 0))) o',
      ports_two_zeroS ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hshift (.cap b)
      (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (isSortT_odd ρ b) (cap_input ρ b) (cap_output ρ b) (CFG t refs) hP₀ hP₁
      (p 0) o' i' hne'⟩)
  have hkey := hQ.cap_hkey_cfg ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt
      blkXv hblkX
    roleOf (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _)
    (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc hub b refs (p 0) (p (Fin.last _))
    hF1 hF2 _ _ _ (fun o i h => (hnzc o i h).2)
  refine hread_role_LF ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG hΨ hFc hinj Btz τz κ crd par STRf swapU blockU
    lineIdx Btc TWc (.cap b) rfl (fun j => Slot.cap b j)
    (CapCond crd (cfgTrX tagTr lineR trXL (.cap b) t refs (p 0))) (capPos crd) (if b then 1 else 2) refs h t p q hlaw
    hBt hτ hL
    (fun ys xs ys' xs' h₁ h₂ hp => capPos_det crd _ ys xs ys' xs' h₁ h₂ hp) (fun o i hne => ?_) hkey hbb hcov
  obtain ⟨ho, hi⟩ := hnzc o i hne
  exact hQ.cap_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt trXL
    hgrXL hshiftX hgrL b (p 0) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 _ _ _ _ _ _
    (by simp) (by simp) (by simp) (by simp) o i ho hi

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
