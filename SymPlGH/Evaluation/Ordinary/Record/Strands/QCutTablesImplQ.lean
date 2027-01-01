module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadImplQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImpls
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the gates through implementers at the cut, type Q

See Lemma 17.27.

The fibres of the coupon maps of the gates carry the units of the gauge through the implementers of the gates
(Lemma 17.27: the hypotheses `hmEdge`, `hmExch`, `hmEvenField`, `hmOddField`, `hmOddLeaf` of the records). At the cut
  the
letters of an edge, a line exchange, a field insertion, an odd field and an odd leaf read off by the key sets of the
implementers are read off from the sector-blind matrix part of the family at the tags (`edge_hread_cut_impl`, …), so
the table of its matrix part at a twist is its strand matrix at the letters of the twist (`edge_table_cut_impl`, …:
the hypothesis `hphys` at the gates).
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

variable (Im : GateImpls Blk B N J₀)
include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hgrXL hshiftX hgrL hhub hcX hblkX in
/-- **The table of the matrix part of an edge at the cut is its strand matrix at the letters of the twist**
through the implementers of its gate (the hypothesis `hphys` there). -/
theorem edge_table_cut_impl (b : Bool)
    (refs : TagRefs) (h : AT (.edge b) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.edge b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.edge b) refs₀) 0 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.edge b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.edge b) * SHc (GU MR i r' r) (WIK (.edge b)) 0 =
        SHc (GU (unitConjF (Im.edgeΨ b (p 0) (p (Fin.last _))) ML) i r r') (WOK (.edge b)) 0 * FAt (.edge b))
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.edge b) * SHc (GU ML i r' r) (WIK (.edge b)) 0 =
        SHc (GU (unitConjF (Im.edgeΦ b (p 0) (p (Fin.last _))) MR) i r r') (WOK (.edge b)) 0 * FAt (.edge b))
    (hBt : Btc (AT (.edge b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.edge b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.edge b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.edge b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.edge b) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.edge b) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd (fun _ => 0) KBE STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc (fun _ => 0) t (p 0) (AT (.edge b) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.edge b) refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.edge b) rfl refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_edge ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd (fun _ => 0) KBE STRf) frRL frSh plainML σc (fun _
    => 0) SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
    (b := b) (refs := refs) (t := t) (p := p) (q := q) (τ := τ)
    (hread := (hQ.edge_hread_cut_impl (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
      (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
      (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt)
      (roleOf := roleOf) (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL) (hgrXL := hgrXL)
      (hshiftX := hshiftX) (hgrL := hgrL) (blkXv := blkXv) (hblkX := hblkX) (kyX := kyX) (kyEv := kyEv) (kyO := kyO)
      (kyL := kyL) b (Im.edgeΨ b (p 0) (p (Fin.last _))) (Im.edgeΦ b (p 0) (p (Fin.last _))) refs h t p q hlaw hP hQ₀
        hF1 hF2 hBt hτ hbb hcov))
    (hsec := (fun o i _ => by
      rw [hub']
      exact edge_hubSec_code ρ roleOf hcoup hinj (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX b refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.edge b) rfl refs h t p q hlaw hfitG o i hne)

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL hhub hcX hblkX in
/-- **The table of the matrix part of a line exchange at the cut is its strand matrix at the letters of the twist**
through the implementers of its gate (the hypothesis `hphys` there). -/
theorem exch_table_cut_impl (ℓ : LineLetter N) (b : Bool)
    (refs : TagRefs) (h : AT (.exch ℓ b) refs ∈ S)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.exch ℓ b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.exch ℓ b) refs₀) 1 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.exch ℓ b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF (Im.exchL ℓ b (p 0) (p (Fin.last _))) ML) i r r') (WOK (.exch ℓ b)) 0 * FAt (.exch ℓ b) =
        FAt (.exch ℓ b) * SHc (GU ML i r r') (WIK (.exch ℓ b)) 1)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF (Im.exchR ℓ b (p 0) (p (Fin.last _))) MR) i r r') (WOK (.exch ℓ b)) 0 * FAt (.exch ℓ b) =
        FAt (.exch ℓ b) * SHc (GU MR i r r') (WIK (.exch ℓ b)) 1)
    (hBt : Btc (AT (.exch ℓ b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.exch ℓ b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.exch ℓ b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.exch ℓ b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.exch ℓ b) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.exch ℓ b) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd (fun _ => 0) KBX STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc (fun _ => 0) t (p 0) (AT (.exch ℓ b) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.exch ℓ b) refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.exch ℓ b) rfl refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_exch ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd (fun _ => 0) KBX STRf) frRL frSh plainML σc (fun _
    => 0) SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
    (ℓ := ℓ) (b := b) (refs := refs) (t := t) (p := p) (q := q) (τ := τ)
    (hread := (hQ.exch_hread_cut_impl (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
      (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
      (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt)
      (roleOf := roleOf) (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL) (hgrXL := hgrXL)
      (hshiftX := hshiftX) (hgrL := hgrL) (hLD := hLD) (blkXv := blkXv) (hblkX := hblkX) (kyE := kyE) (kyEv := kyEv)
        (kyO := kyO)
      (kyL := kyL) ℓ b (Im.exchL ℓ b (p 0) (p (Fin.last _))) (Im.exchR ℓ b (p 0) (p (Fin.last _))) refs h t p q hlaw hP
        hQ₀ hF1 hF2 hBt hτ hbb hcov))
    (hsec := (fun o i _ => by
      rw [hub']
      exact exch_hubSec_code ρ roleOf hcoup hinj (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX ℓ b refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.exch ℓ b) rfl refs h t p q hlaw hfitG o i hne)

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL hhub hsec0 in
/-- **The table of the matrix part of an even field at the cut is its strand matrix at the letters of the twist**
through the implementers of its gate (the hypothesis `hphys` there, at the twist zero). -/
theorem evenField_table_cut_impl (r₀ : Fin N) (refs : TagRefs) (h : AT (.evenField r₀) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r₀)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r₀)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.evenField r₀) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.evenField r₀) refs₀) 1 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.evenField r₀) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF (Im.evenFieldL r₀ (p 0) (p (Fin.last _))) ML) i r r') (WOK (.evenField r₀)) 0 * FAt
        (.evenField r₀) =
        FAt (.evenField r₀) * SHc (GU ML i r r') (WIK (.evenField r₀)) 1)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF (Im.evenFieldR r₀ (p 0) (p (Fin.last _))) MR) i r r') (WOK (.evenField r₀)) 0 * FAt
        (.evenField r₀) =
        FAt (.evenField r₀) * SHc (GU MR i r r') (WIK (.evenField r₀)) 1)
    (hBt : Btc (AT (.evenField r₀) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.evenField r₀) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.evenField r₀) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.evenField r₀) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.evenField r₀) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i)  :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.evenField r₀) refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF 0 (qKeyFrL κ crd (fun _ => 0) KBV STRf))
        (twFrRL (qCar ρ) secR 0 frRL) frSh plainML σc (fun _ => 0) t (p 0) (AT (.evenField r₀) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.evenField r₀) refs) p = some q
    := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.evenField r₀) rfl
      refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_evenField ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd (fun _ => 0) KBV STRf) frRL frSh plainML σc
    (fun _ => 0) SCF
    secR (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
    (r := r₀) (refs := refs) (t := t) (p := p) (q := q)
    (hread := (hQ.evenField_hread_cut_impl (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
      (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
      (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt)
      (roleOf := roleOf) (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL) (hgrXL := hgrXL)
      (hshiftX := hshiftX) (hgrL := hgrL) (hLD := hLD) (kyE := kyE) (kyX := kyX) (kyO := kyO)
      (kyL := kyL) r₀ (Im.evenFieldL r₀ (p 0) (p (Fin.last _))) (Im.evenFieldR r₀ (p 0) (p (Fin.last _))) refs h t p q
        hlaw hP hQ₀ hF1 hF2 hBt hτ hbb hcov))
    (hsec := (fun o i _ => evenField_hubSec_zero ρ (QCQ) sec hsec0 hub r₀ refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.evenField r₀) rfl refs h t p q hlaw hfitG o i hne)

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL hhub hcX hblkX in
/-- **The table of the matrix part of an odd field at the cut is its strand matrix at the letters of the twist**
through the implementers of its gate (the hypothesis `hphys` there). -/
theorem oddField_table_cut_impl (r₀ : Fin N) (b : Bool)
    (refs : TagRefs) (h : AT (.oddField r₀ b) refs ∈ S)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r₀ b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r₀ b)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.oddField r₀ b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.oddField r₀ b) refs₀) 1 y = Pt y (CFG t refs).1)
    (hQ₀ : ∀ y, outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.oddField r₀ b) refs₀) 0 y = Pt y (CFG t refs).2.1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF (Im.oddFieldL r₀ b (p 0) (p (Fin.last _))) ML) i r r') (WOK (.oddField r₀ b)) 0 * FAt
        (.oddField r₀ b) =
        FAt (.oddField r₀ b) * SHc (GU ML i r r') (WIK (.oddField r₀ b)) 1)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      SHc (GU (unitConjF (Im.oddFieldR r₀ b (p 0) (p (Fin.last _))) MR) i r r') (WOK (.oddField r₀ b)) 0 * FAt
        (.oddField r₀ b) =
        FAt (.oddField r₀ b) * SHc (GU MR i r r') (WIK (.oddField r₀ b)) 1)
    (hBt : Btc (AT (.oddField r₀ b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.oddField r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.oddField r₀ b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.oddField r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.oddField r₀ b) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.oddField r₀ b) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd (fun _ => 0) KBO STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc (fun _ => 0) t (p 0) (AT (.oddField r₀ b) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.oddField r₀ b) refs) p = some q
    := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.oddField r₀ b) rfl
      refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_oddField ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd (fun _ => 0) KBO STRf) frRL frSh plainML σc
    (fun _ => 0) SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
    (r := r₀) (b := b) (refs := refs) (t := t) (p := p) (q := q) (τ := τ)
    (hread := (hQ.oddField_hread_cut_impl (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
      (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
      (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt)
      (roleOf := roleOf) (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL) (hgrXL := hgrXL)
      (hshiftX := hshiftX) (hgrL := hgrL) (hLD := hLD) (blkXv := blkXv) (hblkX := hblkX) (kyE := kyE) (kyX := kyX)
        (kyEv := kyEv)
      (kyL := kyL) r₀ b (Im.oddFieldL r₀ b (p 0) (p (Fin.last _))) (Im.oddFieldR r₀ b (p 0) (p (Fin.last _))) refs h t
        p q hlaw hP hQ₀ hF1 hF2 hBt hτ hbb hcov))
    (hsec := (fun o i _ => by
      rw [hub']
      exact oddField_hubSec_code ρ roleOf hcoup hinj (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX r₀ b refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.oddField r₀ b) rfl refs h t p q hlaw hfitG o i hne)

include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hLD hgrXL hshiftX hgrL hhub hcX hblkX in
/-- **The table of the matrix part of an odd leaf at the cut is its strand matrix at the letters of the twist**
through the implementers of its gate (the hypothesis `hphys` there). -/
theorem oddLeaf_table_cut_impl (r₀ : Fin N) (b : Bool)
    (refs : TagRefs) (h : AT (.oddLeaf r₀ b) refs ∈ S)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r₀ b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r₀ b)))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.oddLeaf r₀ b) refs) p = some q)
    (hP : ∀ y, inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt (cfgList (CFG t refs)))
      (ptAt PG (someL σ') Pgt (cfgList (CFG t refs))) (AT (.oddLeaf r₀ b) refs₀) 1 y = Pt y (CFG t refs).1)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      FAt (.oddLeaf r₀ b) * SHc (GU (unitConjF (Im.oddLeaf r₀ b (p 0) (p (Fin.last _))) ML) i r r') (WIK (.oddLeaf r₀
        b)) 1 =
        FAt (.oddLeaf r₀ b) * SHc (GU MR i r r') (WIK (.oddLeaf r₀ b)) 1)
    (hBt : Btc (AT (.oddLeaf r₀ b) refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CFG t refs)) (AT (.oddLeaf r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.oddLeaf r₀ b) refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CFG t refs)) (AT (.oddLeaf r₀ b) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc (.oddLeaf r₀ b) t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.oddLeaf r₀ b) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd (fun _ => 0) KBL STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc (fun _ => 0) t (p 0) (AT (.oddLeaf r₀ b) refs) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.oddLeaf r₀ b) refs) p = some q
    := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.oddLeaf r₀ b) rfl
      refs)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  exact qM₀TableK_oddLeaf ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd (fun _ => 0) KBL STRf) frRL frSh plainML σc (fun
    _ => 0) SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ (hinj := hinj)
    (r := r₀) (b := b) (refs := refs) (t := t) (p := p) (q := q) (τ := τ)
    (hread := (hQ.oddLeaf_hread_cut_impl (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
      (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
      (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt)
      (roleOf := roleOf) (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL) (hgrXL := hgrXL)
      (hshiftX := hshiftX) (hgrL := hgrL) (hLD := hLD) (blkXv := blkXv) (hblkX := hblkX) (kyE := kyE) (kyX := kyX)
        (kyEv := kyEv) (kyO := kyO)
      r₀ b (Im.oddLeaf r₀ b (p 0) (p (Fin.last _))) refs h t p q hlaw hP hF1 hBt hτ hbb hcov))
    (hsec := (fun o i _ => by
      rw [hub']
      exact oddLeaf_hubSec_code ρ roleOf hcoup hinj (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX r₀ b refs _ _ o i))
    (hfit := fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ
      hFc hinj (.oddLeaf r₀ b) rfl refs h t p q hlaw hfitG o i hne)


end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
