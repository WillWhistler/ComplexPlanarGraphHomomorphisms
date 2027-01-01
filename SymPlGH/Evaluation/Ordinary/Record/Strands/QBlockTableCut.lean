module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesSw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlockCutQ
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The table of the matrix part of a collected block at the cut, type Q

See Lemma 17.27.

When the family of the record is configured by the projectors of the tags at its readers and at the input of every
collected block, the table of the matrix part of a collected block at the twist zero is its strand matrix
(`block_table_full_cut`, the hypothesis `hphys` at a collected block): its sector-blind matrix part is its gate times
itself, its letters are read off from it where the gate admits, and its nonzero entries fit the label paths.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq


without_info_trees
open scoped Notation.LA_strands

without_info_trees
open scoped Notation.FamQ

without_info_trees
open scoped Notation.RowQ

without_info_trees
open scoped Notation.ColQ

without_info_trees
open scoped Notation.BlkQ

without_info_trees
open scoped Notation.MultQ

without_info_trees
open scoped Notation.LiveQ

without_info_trees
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
  {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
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

namespace CutGaugeQ


without_info_trees
open scoped Notation.GG_2_strands

without_info_trees
open scoped Notation.PG

without_info_trees
open scoped Notation.QTup

without_info_trees
open scoped Notation.TupQ

without_info_trees
open scoped Notation.CRow

without_info_trees
open scoped Notation.CCol

without_info_trees
open scoped Notation.CoreOf

without_info_trees
open scoped Notation.RowOf

without_info_trees
open scoped Notation.ColOf

without_info_trees
open scoped Notation.QT_strands

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC

without_info_trees
open scoped Notation.K₀

without_info_trees
open scoped Notation.LK

without_info_trees
open scoped Notation.TupF

without_info_trees
open scoped Notation.CF_strands

without_info_trees
open scoped Notation.BM

without_info_trees
open scoped Notation.QPS

without_info_trees
open scoped Notation.STR

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AC

without_info_trees
open scoped Notation.WOC

without_info_trees
open scoped Notation.WIC

without_info_trees
open scoped Notation.WOK

without_info_trees
open scoped Notation.WIK

without_info_trees
open scoped Notation.AK

without_info_trees
open scoped Notation.UQ

without_info_trees
open scoped Notation.QCQ_strands

without_info_trees
open scoped Notation.LKG

without_info_trees
open scoped Notation.TWc

without_info_trees
open scoped Notation.STRf

without_info_trees
open scoped Notation.LFt

without_info_trees
open scoped Notation.CFt

without_info_trees
open scoped Notation.KBc

without_info_trees
open scoped Notation.KBcd

without_info_trees
open scoped Notation.CFG

without_info_trees
open scoped Notation.AT

without_info_trees
open scoped Notation.UQc

without_info_trees
open scoped Notation.FAt

without_info_trees
open scoped Notation.SHc

without_info_trees
open scoped Notation.SCF

without_info_trees
open scoped Notation.GBc

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CFr" z:max => liveFam (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ')
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pt z) (Fam z)))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "KBr" => QTagKeyBlocks ρ tagTr lineR (qBlindBl ρ roleOf PG σ' Pt Pt Fam (hQ.LiveKG ρ σ') Btz τz)
  swapU blockU lineIdx kyE kyX kyEv kyO kyL

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LFr" t:max => liveFam (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ')
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (fun a => Ψt a (tagPointAt ι e t (idx a))))

without_info_trees
variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

without_info_trees
variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K) [Nonempty Blk]
  (hσ : Function.Injective σ')
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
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

open Classical

without_info_trees
variable {d : ℕ} (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  [Nonempty Gq] {sd : ℕ} [NeZero sd] (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (tg : Fin d → G')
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
  [NeZero d] {Dp : ℕ} {e : Fin d ≃ Fin Dp} [MulAction Gq J₀] (lineR : LineLetter N → Equiv.Perm J₀)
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
  {kyE : Bool → Fin 4 → Prop} {kyX : LineLetter N → Bool → Fin 6 → Prop} {kyEv : Fin N → Fin 3 → Prop}
  {kyO : Fin N → Bool → Fin 4 → Prop} {kyL : Fin N → Bool → Fin 3 → Prop}
  (trXL : Bool → J₀ → J₀ → Gq)
  (hgrXL : ∀ b (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), grT PG (someL σ') gr (ρ.letter (.odd b)) t =
    trXL b (coordLabels PG (someL σ') _ t).1 (coordLabels PG (someL σ') _ t).2)
  (hshiftX : ∀ b v (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), InSupp (Pt (ρ.letter (.odd b)) v) t →
    (coordLabels PG (someL σ') _ t).2 = tagTr v • (coordLabels PG (someL σ') _ t).1)
  (hgrL : ∀ (ℓ : LineLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))),
    grT PG (someL σ') gr (ρ.letter (CompiledLetter.ofLine ℓ)) t = 1)
  (hLD : LineDims ρ lineR PG (someL σ'))
  [Fintype Gq] (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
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
  (trX : Bool → J₀ → Fin d → Gq)


include hsec0 hinj hFc hshift hgrPt hgrL hPlz hcPz hLD in
/-- **The table of the matrix part of a collected block at the cut is its strand matrix** at the twist zero (the
hypothesis `hphys` at a collected block), with the plain and reader letters read off by keys and the lines on the index
pair `(0, 0)`, when the family is configured by the projectors of the tags at its readers and at the input of the
collected block (`hΨr`), the families of the collected blocks commute with these projectors (`hcommr`) and carry the
units of `A` (`hFu`), the Kronecker operator of the reader of `A` at a tag is the projector of the tag (`hRd`), the
projectors of the tags on `A` are diagonal (`hPtA`), the tags of `A` are injective (`htg`), the bit matrices of the
families at the lists of tags have their bit blocks (`hbbz`) with the twist zero at the collected blocks (`hτ0`), and
the key blocks of the collected blocks are the unions of their matrix parts at the tags of a grade (`hbU`). -/
theorem block_table_full_cut (hιg : Function.Involutive ιg) (htg : Function.Injective tg)
    (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
    (hΨr : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψt a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pt (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hcommr : ∀ (z : List (Fin d)) (w : W), FamComm ρ PG (someL σ') (ptAt PG (someL σ') Pt z) (Fam z) (.block w))
    (hRd : ∀ (z : List (Fin d)) (t₀ : ℕ), readerKron PG (someL σ') (ρ.letter .even)
      (readerFam PG (someL σ') (Fam z) (ρ.letter .even) t₀) = Pt (ρ.letter .even) (z.getD t₀ 0))
    (hFu : ∀ (w : W) (bo : Bool) (z : List (Fin d)) (l c : J₀) (i : Blk) (r s : Fin B), shapeAt PG (someL σ')
        (unitQ (ML := ML) (MR := MR) GG bo i r s)
        ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))) (ρ.words w).length l c *
          Fam z (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c =
      Fam z (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c * shapeAt PG (someL σ')
        (unitQ (ML := ML) (MR := MR) GG bo i r s)
        ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))) 0 l c)
    (hτ0 : ∀ (w : W) (z : List (Fin d)) (l c : J₀) o i,
      τz z (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c o i = 0)
    (hPtA : ∀ v s s', Pt (ρ.letter .even) v s s' ≠ 0 → s = s')
    (hbbz : ∀ (v : Fin d) (l : J₀) j i, ∃ c : ℂ,
      bitBlk (QCQ).sp ((CFr [v]) (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs 0) l (tagTr v • l)) j i =
        c • Btz [v] (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs 0) l (tagTr v • l)
          (τz [v] (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs 0) l (tagTr v • l) j i))
    (hlix : ∀ m l, lineIdx m l = (0, 0)) (w : W)
    (hbU : ∀ l g, blockU (ρ.coupon (.block w)) l g =
      qTagBlockU tagTr (qBlindBl ρ roleOf PG σ' Pt Pt Fam LKG Btz τz) (ρ.coupon (.block w)) l g)
    (refs : TagRefs) (h : AT (.block w) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.block w) refs) p = some q)
    (hBt : Btc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      Btz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      τz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFr t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) (τ : Fin 2) (hτ0' : τ = 0) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AT (.block w) refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBr STRf))
        (twFrRL (qCar ρ) secR τ (qKeyFrRL tagTr trX κ crd KBr STRf)) frSh (qKeyPlainML κ crd par KBr STRf) σc par t
        (p 0) (AT (.block w) refs) := by
  have hb := fun o i => hQ.block_hblk_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (sec := sec)
    (hub := hub) (lineR := lineR) (Pgt := Pt) (Fam := Fam) (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift)
    (hΨ := hΨr) (hFc := hFc) (hinj := hinj) (Btz := Btz) (τz := τz) (κ := κ) (par := par) (swapU := swapU)
    (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (hPgA := fun _ => rfl) (hcomm := hcommr) (hRd := hRd)
    (trX := trX) (hgrL := hgrL) (hPtA := hPtA) (hbbz := hbbz) (kyE := kyE) (kyX := kyX) (kyEv := kyEv)
    (kyO := kyO) (kyL := kyL) hlix w refs h t p q hlaw hBt hτ o i
  have hr := hQ.block_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt)
    (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pt) (Fam := Fam) (tagTr := tagTr)
    (hgrPt := hgrPt) (hshift := hshift) (hΨ := hΨr) (hFc := hFc) (hinj := hinj) (hPlz := hPlz) (hPglz := hPlz)
    (hcPz := hcPz) (hcPgz := hcPz) (Btz := Btz) (τz := τz) (κ := κ) (par := par) (swapU := swapU)
    (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (hPgA := fun _ => rfl) (hcomm := hcommr) (hRd := hRd)
    (trX := trX) (hιg := hιg) (htg := htg) (hFu := hFu) (hτ0 := hτ0) (hgrL := hgrL) (kyE := kyE)
    (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL) hlix w hbU refs h t p q hlaw hBt hτ hbb hcov
  exact hQ.block_table_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
    (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA) (hgrX := hgrX)
    (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pt)
    (Fam := Fam) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (par := par) (swapU := swapU) (blockU := blockU)
    (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL) (hsec0 := hsec0) (frSh := frSh) (σc := σc) (secR := secR)
    (trX := trX) (hinj := hinj) w refs t p q hbb
    (blindM (LFr t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _))) hb hr
    (fun o i hne => hQ.block_hfit_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (Pgt := Pt) (Fam := Fam) (tagTr := tagTr)
      (hshift := hshift) (hΨ := hΨr) (hFc := hFc) (hinj := hinj) (Btc := Btc) (hPgA := fun _ => rfl)
      (hcomm := hcommr) hLD w refs h t p q hlaw o i hne) τ hτ0'

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
