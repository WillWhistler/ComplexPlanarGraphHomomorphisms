module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadRolesQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadSignedQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QHubSecRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QRoleTablesSigned
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QSecZeroRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the guarded roles at the cut, type Q

See Lemma 17.27.

At the cut the letters of a guarded role are read off from the sector-blind matrix part of the family at the tags
(`split_hread_cut`, …), its twist is the sector of its carrier at the hub (`split_hubSec_code`, …, with the slot
sectors `carSecF` of the sector of the codes `qSecCode`) and its nonzero entries fit the label paths of the law
(`blindM_guard_fits`), so the table of its matrix part at a twist is its strand matrix at the letters of the twist
(`split_table_cut`, …: the hypothesis `hphys` at the guarded roles).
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

variable [Fintype Gq] (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (hhub : ∀ a, hub a = atomHub ρ roleOf hcoup a) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (hcX : ∀ (b : Bool) (t : Fin ((QCQ).dim₀ (ρ.letter (.odd b)))), sec (ρ.letter (.odd b)) t =
    qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq)
      (strandCodeAt (sOf ρ) (QT).tup₀ (ρ.letter (.odd b)) t (multIdx b)))
  (frRL : Slot N T.letters T.signature.coupons → Fin d → Gq → J₀ →
    Matrix (Fin (qCodeN σ' P G' Blk B K)) (Fin (qCodeN σ' P G' Blk B K)) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (secR : Slot N T.letters T.signature.coupons → Fin d → Gq → J₀ →
    Fin (qCodeN σ' P G' Blk B K) × Fin (qCodeN σ' P G' Blk B K) → Fin 2)

open scoped Notation.SCF Notation.GBc

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hhub hcX hblkX in
/-- **The table of the matrix part of a split at the cut at a twist is its strand matrix at the letters of the twist**
(the hypothesis `hphys` at a split). -/
theorem split_table_cut (b : Bool) (refs : TagRefs) (h : AT (.split b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.split b) refs) p = some q)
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
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.split b) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.split b) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc par t (p 0) (AT (.split b) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.split b) refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.split b) rfl refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_split ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) frRL frSh plainML σc par SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ hinj b refs t p q
    (hQ.split_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (blkXv := blkXv)
        (hblkX := hblkX) (roleOf := roleOf)
      (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ) (par := par)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL) (hgrXL := hgrXL)
      (hshiftX := hshiftX) (hgrL := hgrL) b refs h t p q hlaw hP hQ₀ hQ₁ hF1 hF2 hF3 hBt hτ (by funext j; rfl) hbb
      hcov)
    (fun o i _ => by
      rw [hub']
      exact split_hubSec_code ρ roleOf hcoup hinj (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX b refs _ _ o i)
    (fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ hFc
      hinj (.split b) rfl refs h t p q hlaw hfitG o i hne) τ

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hhub hcX hblkX in
/-- **The table of the matrix part of a cup at the cut is its strand matrix at the letters of the twist**
(the hypothesis `hphys` there). -/
theorem cup_table_cut (b : Bool) (refs : TagRefs) (h : AT (.cup b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.cup b) refs) p = some q)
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
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.cup b) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.cup b) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc par t (p 0) (AT (.cup b) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.cup b) refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.cup b) rfl refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_cup ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) frRL frSh plainML σc par SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
    (b := b) (refs := refs) (t := t) (p := p) (q := q) (τ := τ)
    (hread := (hQ.cup_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (blkXv := blkXv)
        (hblkX := hblkX) (roleOf := roleOf)
      (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc)
      (par := par) (trXL := trXL) (hgrXL := hgrXL) (hshiftX := hshiftX) (hgrL := hgrL) b refs h t p q hlaw hP hQ₀ hQ₁
        hF1 hF2 hF3 hBt hτ (by funext j; rfl) hbb hcov))
    (hsec := (fun o i _ => by
      rw [hub']
      exact cup_hubSec_code ρ roleOf hcoup hinj (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX b refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.cup b) rfl refs h t p q hlaw hfitG o i hne)

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hhub hcX hblkX in
/-- **The table of the matrix part of a cap at the cut is its strand matrix at the letters of the twist**
(the hypothesis `hphys` there). -/
theorem cap_table_cut (b : Bool) (refs : TagRefs) (h : AT (.cap b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.cap b) refs) p = some q)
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
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.cap b) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.cap b) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc par t (p 0) (AT (.cap b) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.cap b) refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.cap b) rfl refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_cap ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) frRL frSh plainML σc par SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
    (b := b) (refs := refs) (t := t) (p := p) (q := q) (τ := τ)
    (hread := (hQ.cap_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (blkXv := blkXv)
        (hblkX := hblkX) (roleOf := roleOf)
      (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc)
      (par := par) (trXL := trXL) (hgrXL := hgrXL) (hshiftX := hshiftX) (hgrL := hgrL) b refs h t p q hlaw hP₀ hP₁ hF1
        hF2 hBt hτ (by funext j; rfl) hbb hcov))
    (hsec := (fun o i _ => by
      rw [hub']
      exact cap_hubSec_code ρ roleOf hcoup hinj (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX b refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.cap b) rfl refs h t p q hlaw hfitG o i hne)

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hhub hsec0 in
/-- **The table of the matrix part of a copy at the cut is its strand matrix at the letters of the twist**
(the hypothesis `hphys` there, at the twist zero). -/
theorem copy_table_cut (refs : TagRefs) (h : AT .copy refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .copy refs) p = some q)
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
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.copy) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i)  :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.copy) refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF 0 (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR 0 frRL) frSh plainML σc par t (p 0) (AT (.copy) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.copy) refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.copy) rfl refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_copy ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) frRL frSh plainML σc par SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
     (refs := refs) (t := t) (p := p) (q := q)
    (hread := (hQ.copy_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (roleOf := roleOf)
      (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc)
      (par := par)  refs h t p q hlaw hgl hP hQ₀ hQ₁ hF1 hF2 hBt hτ (copy_hL ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG
        Btz τz κ crd par STRf swapU blockU lineIdx t refs (p 0)) hbb hcov))
    (hsec := (fun o i _ => copy_hubSec_zero ρ (QCQ) sec hsec0 hub refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.copy) rfl refs h t p q hlaw hfitG o i hne)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
