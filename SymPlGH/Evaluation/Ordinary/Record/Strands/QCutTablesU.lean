module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutUnitsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutRootFitQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QUnitSecZero
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the root and of the counit at the cut, type Q

At the counit the grade projectors are read, and the unit of `A` lies in the unit grade, at the blocks of type Q
(Lemma 17.27).

At the cut the letter of the root (of the counit) is read off from its sector-blind matrix part (`root_hread_cut`,
`counit_hread_cut`), its twist vanishes (`root_hubSec_zero`, `counit_hubSec_zero`) and its nonzero entries fit the
label paths of the law (`root_hfit_cut`, `blindM_guard_fits`), so the table of its matrix part at the twist zero is its
strand matrix (`root_table_cut`, `counit_table_cut`: the hypothesis `hphys` there), at any key sets of the frames.
The table of a copy is its strand matrix when the configured blocks keep their grade laws (`copy_table_cut_law`): off
the law of the copy at the transitions of its tags both vanish.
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

variable (GK : Gq → ∀ x : Fin T.letters, Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (GB : Gq → ∀ x : Fin T.letters, ∀ a b : J₀,
    Matrix ((PG).Idx (.letter (someL σ' x)) a b) ((PG).Idx (.letter (someL σ' x)) a b) ℂ)
  (hGK : ∀ h x s s', s ≠ s' → GK h x s s' = 0)
  (hGKt : ∀ t, GK (grT PG (someL σ') gr (ρ.letter .even) t) (ρ.letter .even) t t = 1)
  (hGKB : ∀ h a b, (letterCol PG (someL σ') (ρ.letter .even) a b)ᴴ * GK h (ρ.letter .even) *
    letterCol PG (someL σ') (ρ.letter .even) a b = GB h (ρ.letter .even) a b)
  (hroot : ∀ h : Gq, h ≠ 1 → ∀ a c : J₀,
    shapeAt PG (someL σ') (GB h) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))) 0 a c *
      Fam [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) a c = 0)
  (hGL : GuardLaws ρ roleOf tagTr lineR Pt Pgt Fam)
  (hgrPg : ∀ v s, InSupp (Pgt (ρ.letter .even) v) s → grT PG (someL σ') gr (ρ.letter .even) s = tagTr v)

include hsec0 hΨ hFc hinj hGK hGKt hGKB hroot in
/-- **The table of the matrix part of the root at the cut is its strand matrix** at the twist zero, with the plain
letters read off by keys (the hypothesis `hphys` at the root). -/
theorem root_table_cut (refs : TagRefs) (h : AT .root refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .root refs) p = some q)
    (hBt : Btc (AT .root refs) (p 0) (p (Fin.last _)) = Btz [] (AT .root refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT .root refs) (p 0) (p (Fin.last _)) = τz [] (AT .root refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) (τ : Fin 2) (hτ0 : τ = 0) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT .root refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh (qKeyPlainML κ crd par KBc STRf) σc par t (p 0) (AT .root refs) := by
  subst hτ0
  have hr := hQ.root_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (sec := sec) (hub := hub)
    (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btz := Btz)
    (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (GK := GK) (GB := GB)
    (hGK := hGK) (hGKt := hGKt) (hGKB := hGKB) (hroot := hroot) (kyE := kyE) (kyX := kyX) (kyEv := kyEv)
    (kyO := kyO) (kyL := kyL) refs h t p hBt hτ hbb hcov
  exact qM₀TableK_root ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) frRL frSh
    (qKeyPlainML κ crd par KBc STRf) σc par SCF secR (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb)
    (QT).gr₀ (QT).tup₀ (QT).inj₀ κ hinj refs t p q
    (keyLetters κ (rootPos crd) 0 (fun o i => (KBc).root (p 0) o i) (fun o => STRf _ o) (fun i => STRf _ i) 0) rfl hr
    (fun o i _ => root_hubSec_zero ρ (QCQ) sec hsec0 hub refs _ _ o i)
    (fun o i hne => hQ.root_hfit_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btc := Btc) refs h t p q hlawP o i hne)

include hsec0 hΨ hFc hinj hGL hgrPg in
/-- **The table of the matrix part of the counit at the cut is its strand matrix** at the twist zero (the hypothesis
`hphys` at the counit). -/
theorem counit_table_cut (refs : TagRefs) (h : AT .counit refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .counit refs) p = some q)
    (hBt : Btc (AT .counit refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList ((CFG t refs).1, (CFG t refs).1, (CFG t refs).1)) (AT .counit refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT .counit refs) (p 0) (p (Fin.last _)) =
      τz (cfgList ((CFG t refs).1, (CFG t refs).1, (CFG t refs).1)) (AT .counit refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range)
    (hfitG : ∀ o i, (GBc .counit t refs p) o i ≠ 0 →
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) (hτ0 : τ = 0) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT .counit refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc par t (p 0) (AT .counit refs) := by
  subst hτ0
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .counit refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj .counit rfl refs)]
    exact hlawP
  have hr := hQ.counit_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (sec := sec) (hub := hub)
    (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (Btz := Btz)
    (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (hGL := hGL)
    (hgrPg := hgrPg) (par := par) (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL)
    refs h t p q hlaw hBt hτ hbb hcov
  exact qM₀TableK_counit ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) frRL frSh plainML σc par SCF secR
    (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ hinj refs t p q hr
    (fun o i _ => counit_hubSec_zero ρ (QCQ) sec hsec0 hub refs _ _ o i)
    (fun o i hne => blindM_guard_fits ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ hFc
      hinj .counit rfl refs h t p q hlaw hfitG o i hne)


include hPt hsec hgrPt hshift hΨ hFc hinj hPlz hPglz hcPz hcPgz hhub hsec0 hGL in
/-- **The table of the matrix part of a copy at the cut is its strand matrix** at the twist zero (the hypothesis
`hphys` there), when the configured blocks keep their grade laws: where the transitions of the tags of the copy
satisfy its law this is `copy_table_cut`; elsewhere the sector-blind matrix part of the copy vanishes (`hGL`) and so
does its strand matrix, the condition of the copy holding nowhere. -/
theorem copy_table_cut_law (refs : TagRefs) (h : AT .copy refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .copy refs) p = some q)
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
      LabelsFit PG (someL σ') _ q o ∧ LabelsFit PG (someL σ') _ p i) (τ : Fin 2) (hτ0 : τ = 0) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.copy) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc par t (p 0) (AT (.copy) refs) := by
  subst hτ0
  by_cases hgl : tagTr (CFG t refs).1 = tagTr (CFG t refs).2.2 * tagTr (CFG t refs).2.1
  · exact hQ.copy_table_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (roleOf := roleOf)
      (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨ) (hFc := hFc) (hinj := hinj)
      (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ)
      (par := par) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL)
      (hcoup := hcoup) (hhub := hhub) (hsec0 := hsec0) (frRL := frRL) (frSh := frSh) (plainML := plainML)
      (σc := σc) (secR := secR)
      refs h t p q hlawP hgl hP hQ₀ hQ₁ hF1 hF2 hBt hτ hbb hcov hfitG
  · have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.copy) refs) p = some q := by
      rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_role ρ roleOf hinj (.copy) rfl refs)]
      exact hlawP
    have hlive : ∀ j i₀, (LFt t) (AT .copy refs) (p 0) (p (Fin.last _)) j i₀ = 0 := by
      intro j i₀
      by_contra hj
      rw [liveFam_guard ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG hΨ hFc hinj .copy rfl refs h t p q hlaw j i₀] at hj
      exact hgl (hGL.law .copy (CFG t refs) (p 0) _ _ hj)
    have hz : ∀ o i, blindM (LFt t) Btc TWc (AT .copy refs) (p 0) (p (Fin.last _)) o i = 0 := by
      intro o i
      by_contra hne
      obtain ⟨b', b, hne'⟩ := blindM_ne_zero_entry (LFt t) Btc TWc hne
      exact hne' (hlive _ _)
    exact qM₀TableK_copy ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) frRL frSh plainML σc par SCF
      secR (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ
      (hinj := hinj) (refs := refs) (t := t) (p := p) (q := q)
      (hread := ⟨fun _ _ hv => (by
        obtain ⟨⟨hg, -⟩, -⟩ := posVal_ne_zero_iff.1 hv
        exact (hgl hg).elim), fun o i hne _ => (hne (hz o i)).elim⟩)
      (hsec := fun o i hne => (hne (hz o i)).elim)
      (hfit := fun o i hne => (hne (hz o i)).elim)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
