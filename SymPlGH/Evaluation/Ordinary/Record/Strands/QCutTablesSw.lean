module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesU
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutSwapFitQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlockLetters
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QPlainTablesAdm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the line swaps and the collected blocks at the cut, type Q

The line swaps carry the signs of their crossings, at the blocks of type Q (Lemma 17.27).

At the cut the sector-blind matrix part of a line swap is its gate times the sign of its crossings times the signed
matrix part (`swap_hblk_cut`), its plain letter is read off from the signed matrix part where the gate does not vanish
(`swap_hread_cut`), its twist vanishes (`swap_hubSec_zero`) and its nonzero entries fit the label paths
(`swap_hfit_cut`); with the reader letters of the lines read off by keys, the table of its matrix part at the twist
zero is its strand matrix (`swap_table_cut`: the hypothesis `hphys` at a swap), at any key sets of the frames. With
the letters of a collected block and the cups of its lines read off by keys, its table at the twist zero is its strand
matrix when its sector-blind matrix part is its gate times a matrix `U` from which its letters are read off where the
gate does not vanish and its entries fit the label paths (`block_table_cut`).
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

variable (trX : Bool → J₀ → Fin d → Gq)

include hsec0 hΨ hFc hinj hgrL hLD in
/-- **The table of the matrix part of a line swap at the cut is its strand matrix** at the twist zero, with the plain
and reader letters read off by keys and the lines on the index pair `(0, 0)` (the hypothesis `hphys` at a swap). -/
theorem swap_table_cut (hlix : ∀ m l, lineIdx m l = (0, 0)) (ℓ ℓ' : LineLetter N)
    (hsw1 : ∀ l, swapU ℓ ℓ' l 1 =
      qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [] (AT (.swap ℓ ℓ') refs₀) l (lineR ℓ' (lineR ℓ l)))
    (refs : TagRefs) (h : AT (.swap ℓ ℓ') refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.swap ℓ ℓ') refs) p = some q)
    (hBt : Btc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) = Btz [] (AT (.swap ℓ ℓ') refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) = τz [] (AT (.swap ℓ ℓ') refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) (τ : Fin 2) (hτ0 : τ = 0) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.swap ℓ ℓ') refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ (qKeyFrRL tagTr trX κ crd KBc STRf)) frSh (qKeyPlainML κ crd par KBc STRf) σc par t
        (p 0) (AT (.swap ℓ ℓ') refs) := by
  subst hτ0
  have hb := fun o i => hQ.swap_hblk_cut (Ψt := Ψt) (idx := idx) (e := e) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀)
    (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (sec := sec)
    (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ)
    (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trX := trX) (par := par)
    (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL) (hgrL := hgrL) hlix ℓ ℓ' refs t p o i
  have hr := hQ.swap_hread_cut (Ψt := Ψt) (idx := idx) (e := e) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀)
    (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (sec := sec)
    (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ)
    (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trX := trX) (par := par)
    (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hgrL := hgrL) hlix ℓ ℓ' hsw1 refs h t p
    q hlawP hBt hτ hbb hcov
  exact qM₀TableK_swap ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) (qKeyFrRL tagTr trX κ crd KBc STRf)
    frSh (qKeyPlainML κ crd par KBc STRf) σc par SCF secR (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc)
    (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ hinj ℓ ℓ' refs t p q
    (fun g _ => keyLetters κ (swapPos crd) 0 (fun o i => κ (swapSg par (STRf _ i)) * (KBc).swap ℓ ℓ' (p 0) g o i)
      (fun o => STRf _ o) (fun i => STRf _ i) 0) rfl
    (fun s v g l' hs => qKeyFrRL_isDiag tagTr trX κ crd KBc STRf s v g l' hs)
    (fun j v g l' hg => qKeyFrRL_line_off tagTr trX κ crd KBc STRf ℓ' l' j v g hg) (qKeyCS crd KBc)
    (fun m v l' z => qKeyFrRL_line_codes tagTr trX κ crd KBc STRf m v l' z)
    (fun o i => κ (swapSg par (STRf _ i)) *
      blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i)
    hb hr (fun o i _ => swap_hubSec_zero ρ (QCQ) sec hsec0 hub ℓ ℓ' refs _ _ o i)
    (fun o i hne => hQ.swap_hfit_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
      (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) hLD ℓ ℓ' refs h t p q hlawP o i hne)

include hsec0 hinj in
/-- **The table of the matrix part of a collected block at the cut is its strand matrix** at the twist zero, with the
plain and reader letters read off by keys, when its sector-blind matrix part is its gate times `U` (`hblk`), its letters
are read off from `U` where the gate does not vanish (`hread`) and its nonzero entries fit the label paths (`hfit`). -/
theorem block_table_cut (w : W) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (U : Matrix (WordIdx (QCQ).dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (WordIdx (QCQ).dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))) ℂ)
    (hblk : ∀ o i, blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) o i =
      κ (blockGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) (qKeyPlainML κ crd par KBc STRf) (qKeyCL crd KBc) w
        t refs (p 0) (STRf _ o) (STRf _ i) * 1) * U o i)
    (hread : ReadOff κ (fun ys xs => BlockCond crd (tagTr (CFG t refs).1) (blockCodes ρ lineR (qKeyCL crd KBc) w (p 0))
        ys xs ∧ blockGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) (qKeyPlainML κ crd par KBc STRf)
          (qKeyCL crd KBc) w t refs (p 0) ys xs * 1 ≠ 0)
      (blockPos crd (2 * (ρ.words w).length))
      (fun j => keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1
        (fun o i => (KBc).block (ρ.coupon (.block w)) (p 0) (tagTr (CFG t refs).1) o i) (fun o => STRf _ o)
        (fun i => STRf _ i) j)
      (fun o i => if blockGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) (qKeyPlainML κ crd par KBc STRf)
          (qKeyCL crd KBc) w t refs (p 0) (STRf _ o) (STRf _ i) * 1 = 0 then 0 else U o i)
      (fun o => STRf _ o) (fun i => STRf _ i))
    (hfit : ∀ o i, blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) o i ≠ 0 →
      Fits₀Of (QCQ).lab₀ _ q o ∧ Fits₀Of (QCQ).lab₀ _ p i) (τ : Fin 2) (hτ0 : τ = 0) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.block w) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ (qKeyFrRL tagTr trX κ crd KBc STRf)) frSh (qKeyPlainML κ crd par KBc STRf) σc par t
        (p 0) (AT (.block w) refs) := by
  subst hτ0
  exact qM₀TableK_block_adm ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf)
    (qKeyFrRL tagTr trX κ crd KBc STRf) frSh (qKeyPlainML κ crd par KBc STRf) σc par SCF secR (fun _ => LFt t)
    (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ hinj w refs t p q (qKeyCL crd KBc)
    (fun g j => keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1
      (fun o i => (KBc).block (ρ.coupon (.block w)) (p 0) g o i) (fun o => STRf _ o) (fun i => STRf _ i) j)
    (fun j => qKeyPlainML_block κ crd par KBc STRf w (p 0) j)
    (fun s v g l' hs => qKeyFrRL_isDiag tagTr trX κ crd KBc STRf s v g l' hs)
    (fun j v g hg => qKeyFrRL_grade_off tagTr trX κ crd KBc STRf _ (p 0) j v g hg)
    (fun l' ℓ y x hne => qKeyPlainML_lineCup κ crd par KBc STRf ℓ l' y x hne) U hblk hread
    (fun o i _ => block_hubSec_zero ρ (QCQ) sec hsec0 hub w refs _ _ o i) hfit

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
