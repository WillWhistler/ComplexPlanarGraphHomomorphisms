module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutSwapQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistZero
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The twists and the label fits of the plain roles at the cut, type Q

A neutral block made of lines and one `A`; at the blocks of type Q the twist is the sector of the
hub (Lemma 17.27).

The words of a line swap and of a collected block carry no typed `X`, so where the sectors vanish off the typed `X`
(`hsec0`) the twist of every pair of their matrix parts is zero (`swap_hubSec_zero`, `block_hubSec_zero`: the
hypotheses `hsec` of `qM₀TableK_swap` and `qM₀TableK_block`). Where the law holds the sector-blind matrix part of a
line swap at the tags is, at the live coordinates, its block at the configuration of the tags, so its nonzero entries
fit the label paths of the law (`swap_hfit_cut`, the hypothesis `hfit` of `qM₀TableK_swap`), the lines stepping their
labels.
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

section PlainSecZero

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

include hsec0 in
/-- **The twist of every pair of matrix parts of a line swap is zero.** -/
theorem swap_hubSec_zero (ℓ ℓ' : LineLetter N) (refs : TagRefs) (a c : J₀)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))) :
    hubSec C sec hub (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) a c j i = 0 := by
  refine hubSec_eq_zero (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) C sec hub
    (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) a c (fun x hx t => hsec0 x t ?_) j i
  rw [swap_output ρ ℓ ℓ', swap_input ρ ℓ ℓ'] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl)
  · exact not_qIsX_line ρ ℓ'.1 ℓ'.2
  · exact not_qIsX_line ρ ℓ.1 ℓ.2
  · exact not_qIsX_line ρ ℓ.1 ℓ.2
  · exact not_qIsX_line ρ ℓ'.1 ℓ'.2

include hsec0 in
/-- **The twist of every pair of matrix parts of a collected block is zero.** -/
theorem block_hubSec_zero (w : W) (refs : TagRefs) (a c : J₀)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))) :
    hubSec C sec hub (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) a c j i = 0 := by
  refine hubSec_eq_zero (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) C sec hub
    (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) a c (fun x hx t => hsec0 x t ?_) j i
  rw [block_output ρ w, block_input ρ w] at hx
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (⟨ℓ, -, rfl⟩ | rfl) | rfl
  · exact not_qIsX_line ρ ℓ.1 ℓ.2
  · exact not_qIsX_even ρ
  · exact not_qIsX_even ρ

end PlainSecZero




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
/-- **The nonzero entries of the sector-blind matrix part of a line swap at the cut fit the label paths of the law**
(the hypothesis `hfit` of `qM₀TableK_swap`), when the dimensions of the lines are those of their steps (`hL`). -/
theorem swap_hfit_cut (hL : LineDims ρ lineR PG (someL σ')) (ℓ ℓ' : LineLetter N) (refs : TagRefs)
    (h : AT (.swap ℓ ℓ') refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.swap ℓ ℓ') refs) p = some q)
    (o : WordIdx (QCQ).dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (i : WordIdx (QCQ).dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (hne : blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i ≠ 0) :
    Fits₀Of (QCQ).lab₀ _ q o ∧ Fits₀Of (QCQ).lab₀ _ p i := by
  have hend := last_eq_endOfP ρ roleOf tagTr lineR hinj (.swap ℓ ℓ') rfl _ refs p q hlaw
  refine blindM_fits (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) p q (fun j i₀ hj => ?_) o i hne
  have e : (LFt t) (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) j i₀ =
      couponBlk ρ roleOf PG σ' Pt Pgt Fam (ρ.coupon (.swap ℓ ℓ')) (cfgList (CFG t refs)) (p 0)
        (endOfP ρ tagTr lineR (.swap ℓ ℓ') (CFG t refs) (p 0))
        (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ j) (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ i₀) := by
    rw [← hend]
    unfold liveFam kronFam couponBlk
    dsimp only
    rw [hΨ t _ h, cfgFamily_swap_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (roleOf := roleOf) (Pt := Pt) (Pgt := Pgt)
        (Fam := Fam) (hinj := hinj) (z := List.ofFn t) (ℓ := ℓ) (ℓ' := ℓ') (r := refs),
      cfgFamily_swap_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (roleOf := roleOf) (Pt := Pt) (Pgt := Pgt)
        (Fam := Fam) (hinj := hinj) (z := cfgList (CFG t refs)) (ℓ := ℓ) (ℓ' := ℓ') (r := refs₀),
      hFc (List.ofFn t) (cfgList (CFG t refs)) (ρ.coupon (.swap ℓ ℓ')) refs refs₀]
  rw [e] at hj
  obtain ⟨h1, h2⟩ := plain_fitP ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hinj (.swap ℓ ℓ') rfl
    (swap_hio ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hL ℓ ℓ') refs t p q hlaw _ _ hj
  exact ⟨(fits_live (fullCoords PG (someL σ')) LKG _ q j).2 ((labelsFit_iff_fits PG (someL σ') _ q _).1 h1),
    (fits_live (fullCoords PG (someL σ')) LKG _ p i₀).2 ((labelsFit_iff_fits PG (someL σ') _ p _).1 h2)⟩

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
