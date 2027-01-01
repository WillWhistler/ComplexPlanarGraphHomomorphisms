module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReaderQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QReaderTablesRefs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the readers at the cut and the twist one without a carrier, type Q

The readers are placed at the half-edges, at the blocks of type Q (Lemma 17.27).

At an atom without a carrier the twist of every pair of matrix parts is zero, so its table at the twist one is zero
(`table_one_zero_cut`). The nonzero entries of the sector-blind matrix part of a reader fit the label paths of the law
(`reader_fits_cut`), so the table of the matrix part of the reader of `A` at the twist zero (`readerA_table_cut`) and
of a typed `X` at a twist (`readerX_table_cut`) at any references is its strand matrix at the letters of the twist:
the hypothesis `hphys` at the readers of the sort letters.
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

open scoped Notation.KBc Notation.CFG Notation.AT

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

open scoped Notation.SCF Notation.GBc Notation.AR Notation.WR Notation.WIR

include hhub hsec0 in
/-- **The table of an atom without a carrier at the twist one is zero.** -/
theorem table_one_zero_cut (a : RefAtom (withReaders T.signature)) (ha : xFlagC ρ roleOf a.1 = none)
    (t : Fin kt → Fin d) (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) a p q 1 = 0 := by
  apply qM₀TableK_eq_zero
  intro j i
  by_contra hne
  have h1 := (ofBlocks_M₀_ne_zero hbb hne).1
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  rw [hub', hubSec_eq_zero (QCQ) sec _ a _ _ (fun x hx t => hsec0 x t (noX_of_xFlagC_none ρ roleOf hcoup a.1 ha x hx))]
    at h1
  exact absurd h1 (by decide)

/-- **The nonzero entries of the sector-blind matrix part of a reader fit the label paths of the law.** -/
theorem reader_fits_cut (x : Fin T.letters) (r₀ : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ (WIR x)) (q : Path J₀ (WR x))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR x r₀) p = some q)
    (o : WordIdx (QCQ).dim₀ (WR x)) (i : WordIdx (QCQ).dim₀ (WIR x))
    (hne : blindM (LFt t) Btc TWc (AR x r₀) (p 0) (p (Fin.last _)) o i ≠ 0) :
    Fits₀Of (QCQ).lab₀ _ q o ∧ Fits₀Of (QCQ).lab₀ _ p i := by
  have hA := adm_of_fibreLaw ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (AR x r₀) p q hlaw
  refine blindM_fits (LFt t) Btc TWc (AR x r₀) (p 0) (p (Fin.last _)) p q (fun j i₀ hj => ?_) o i hne
  unfold liveFam kronFam at hj
  obtain ⟨-, -, -, -, -, -, -, hq, hp⟩ := kron_one_entry PG (someL σ')
    (⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩ : Fin 1 × Fin 1 ↪ Fin 1)
    (fun _ => 1) (fun _ _ _ _ => (0 : Fin 1)) (fun _ _ _ _ _ => 0)
    (withReaders_input_reader T.signature x) (withReaders_output_reader T.signature x)
    (fun b c => Ψt (AR x r₀) (tagPointAt ι e t (idx (AR x r₀))) b c) (p 0) (p (Fin.last _)) _ _ hj
  exact ⟨(fits_live (fullCoords PG (someL σ')) LKG (WR x) q j).2
      ((labelsFit_iff_fits PG (someL σ') (WR x) q _).1 (hq q hA.1 hA.2.1)),
    (fits_live (fullCoords PG (someL σ')) LKG (WIR x) p i₀).2
      ((labelsFit_iff_fits PG (someL σ') (WIR x) p _).1 (hp p rfl rfl))⟩

variable (trX : Bool → J₀ → Fin d → Gq)
  (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
    Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))

set_option hygiene false in
local notation "SCR" => carSecR (d := d) (G := Gq) (J₀ := J₀) (qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk)
  (B := B) (Mq := Mq))

set_option hygiene false in
local notation "FRc" => qKeyFrRL tagTr trX κ crd KBc STRf

open scoped Notation.RV Notation.AR0

/-- The carrier flag of an odd reader. -/
theorem qCar_readerX (bb : Bool) (j : Fin (sOf ρ (ρ.letter (.odd bb)))) :
    qCar ρ (.reader (ρ.letter (.odd bb)) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) = true ↔
      j = ⟨multIdx bb, multIdx_lt_sOf ρ bb⟩ := by
  have hj4 : j.val % 4 = j.val := Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt (sOf_le ρ _))
  have hne : ρ.letter (.odd true) ≠ ρ.letter (.odd false) := fun h => by
    have := ρ.letter_injective h
    simp at this
  rw [Fin.ext_iff]
  cases bb <;> simp [qCar, multIdx, hj4, hne, hne.symm]

/-- The strand reader is not a carrier. -/
theorem qCar_readerA (j : Fin 4) : qCar ρ (.reader (ρ.letter .even) j) = false := by
  have h1 : ρ.letter (.odd true) ≠ ρ.letter .even := letter_odd_ne_even ρ true
  have h2 : ρ.letter (.odd false) ≠ ρ.letter .even := letter_odd_ne_even ρ false
  simp [qCar, h1, h2]

include hPt hsec hgrXL hshiftX hΨ hFr hPlz hPglz hcPz hcPgz hhub hcX hblkX in
/-- **The table of the matrix part of the reader of a typed `X` at the cut at any references is its strand matrix at
the letters of the twist** (the hypothesis `hphys` at the reader), the transition of its reader being the transition
of the frame of `X` from the label by the tag (`htrX`). -/
theorem readerX_table_cut (bb : Bool) (htrX : ∀ l v, trX bb l v = trXL bb l (tagTr v • l)) (r₀ : TagRefs)
    (h : AR (ρ.letter (.odd bb)) r₀ ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ (WIR (ρ.letter (.odd bb)))) (q : Path J₀ (WR (ρ.letter (.odd bb))))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) p =
      some q)
    (hBt : Btc (AR (ρ.letter (.odd bb)) r₀) (p 0) (p (Fin.last _)) =
      Btz [RV t r₀] (AR0 (ρ.letter (.odd bb))) (p 0) (p (Fin.last _)))
    (hτ : TWc (AR (ρ.letter (.odd bb)) r₀) (p 0) (p (Fin.last _)) =
      τz [RV t r₀] (AR0 (ρ.letter (.odd bb))) (p 0) (p (Fin.last _)))
    (hRdS : ∀ (z : List (Fin d)) (u₀ : ℕ) (s s' : Fin (pdim PG (someL σ') (ρ.letter (.odd bb)))),
      readerKron PG (someL σ') _ (readerFam PG (someL σ') (Fam z) (ρ.letter (.odd bb)) u₀) s s' ≠ 0 →
        InSupp (Pt _ (z.getD u₀ 0)) s ∧ InSupp (Pt _ (z.getD u₀ 0)) s')
    (hFR : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG false i r r') (WR (ρ.letter (.odd bb))) 0 (p 0)
          (p (Fin.last _)) * Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) (p 0) (p (Fin.last _)) =
        Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) (p 0) (p (Fin.last _)) *
          shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG false i r r') (WIR (ρ.letter (.odd bb))) 0 (p 0)
            (p (Fin.last _)))
    (hFC : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WR (ρ.letter (.odd bb))) 0 (p 0)
          (p (Fin.last _)) * Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) (p 0) (p (Fin.last _)) =
        Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) (p 0) (p (Fin.last _)) *
          shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WIR (ρ.letter (.odd bb))) 0 (p 0)
            (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) (τ : Fin 2) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AR (ρ.letter (.odd bb)) r₀) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF τ (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) SCR τ FRc) frSh plainML σc par t (p 0) (AR (ρ.letter (.odd bb)) r₀) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) p =
      some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_reader roleOf _ r₀)]
    exact hlawP
  have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
  have hxl : ∀ r b, letterOf ρ (ρ.letter (.odd bb)) ≠ some (.line r b) := fun r b => by simp [letterOf_letter]
  exact qM₀TableK_reader_refs ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) FRc frSh plainML σc par SCF
    SCR (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ
    (ρ.letter (.odd bb)) r₀ t p q τ _ _
    (qKeyFrRL_reader (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Φ := PG) (σ' := σ') (Pt := Pt)
      (Pg := Pgt) (Fam := Fam) (live := LKG) (Btz := Btz) (τz := τz) (κ := κ) (crd := crd) (str := STRf)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (trX := trX) _ hxl _ (p 0))
    ⟨multIdx bb, multIdx_lt_sOf ρ bb⟩ (qCar_readerX ρ bb)
    (hQ.readerX_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (blkXv := blkXv)
        (hblkX := hblkX) (roleOf := roleOf)
      (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
      (hΨ := hΨ) (hFr := hFr) (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz)
      (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc) (trXL := trXL)
      (hgrXL := hgrXL) (hshiftX := hshiftX) (trX := trX) bb htrX r₀ h t p q hlaw hBt hτ hRdS hFR hFC hbb hcov)
    (fun o i _ => by
      rw [hub']
      exact reader_hubSec_code ρ roleOf hcoup (QCQ) sec (QT).gr₀ (QT).tup₀ crd _ hcX bb r₀ _ _ o i)
    (fun o i hne => hQ.reader_fits_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2)
      (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (tagTr := tagTr) (Btc := Btc) _ r₀ t p q hlaw
      o i hne)

include hPt hsec hgrPt hΨ hFr hPlz hPglz hcPz hcPgz hhub hsec0 in
/-- **The table of the matrix part of the reader of `A` at the cut at any references at the twist zero is its strand
matrix** (the hypothesis `hphys` at the reader). -/
theorem readerA_table_cut (r₀ : TagRefs) (h : AR (ρ.letter .even) r₀ ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ (WIR (ρ.letter .even))) (q : Path J₀ (WR (ρ.letter .even)))
    (hlawP : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR (ρ.letter .even) r₀) p =
      some q)
    (hBt : Btc (AR (ρ.letter .even) r₀) (p 0) (p (Fin.last _)) =
      Btz [RV t r₀] (AR0 (ρ.letter .even)) (p 0) (p (Fin.last _)))
    (hτ : TWc (AR (ρ.letter .even) r₀) (p 0) (p (Fin.last _)) =
      τz [RV t r₀] (AR0 (ρ.letter .even)) (p 0) (p (Fin.last _)))
    (hRdS : ∀ (z : List (Fin d)) (u₀ : ℕ) (s s' : Fin (pdim PG (someL σ') (ρ.letter .even))),
      readerKron PG (someL σ') _ (readerFam PG (someL σ') (Fam z) (ρ.letter .even) u₀) s s' ≠ 0 →
        InSupp (Pt _ (z.getD u₀ 0)) s ∧ InSupp (Pt _ (z.getD u₀ 0)) s')
    (hF : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WR (ρ.letter .even)) 0 (p 0)
          (p (Fin.last _)) * Fam (List.ofFn t) (AR (ρ.letter .even) r₀) (p 0) (p (Fin.last _)) =
        Fam (List.ofFn t) (AR (ρ.letter .even) r₀) (p 0) (p (Fin.last _)) *
          shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WIR (ρ.letter .even)) 0 (p 0)
            (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    qM₀TableK ((QT).W₀ crd) κ (QSplitK.ofBlocks hbb) (AR (ρ.letter .even) r₀) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) SCF 0 (qKeyFrL κ crd par KBc STRf))
        (twFrRL (qCar ρ) SCR 0 FRc) frSh plainML σc par t (p 0) (AR (ρ.letter .even) r₀) := by
  have hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR (ρ.letter .even) r₀) p =
      some q := by
    rw [← fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ (notPlain_reader roleOf _ r₀)]
    exact hlawP
  have hxl : ∀ r b, letterOf ρ (ρ.letter .even) ≠ some (.line r b) := fun r b => by simp [letterOf_letter]
  exact qM₀TableK_reader_zero_refs ρ roleOf tagTr lineR trXL crd (qKeyFrL κ crd par KBc STRf) FRc frSh plainML σc par
    SCF SCR (fun _ => LFt t) (fun _ => Btc) (fun _ => TWc) (fun _ => hbb) (QT).gr₀ (QT).tup₀ (QT).inj₀ κ
    (ρ.letter .even) r₀ t p q _ _
    (qKeyFrRL_reader (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Φ := PG) (σ' := σ') (Pt := Pt)
      (Pg := Pgt) (Fam := Fam) (live := LKG) (Btz := Btz) (τz := τz) (κ := κ) (crd := crd) (str := STRf)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (trX := trX) _ hxl _ (p 0))
    (qCar_readerA ρ)
    (hQ.readerA_hread_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (roleOf := roleOf)
      (sec := sec) (hsec := hsec) (hub := hub) (lineR := lineR) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr)
      (hgrPt := hgrPt) (hΨ := hΨ) (hFr := hFr) (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz)
      (Btz := Btz) (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (Btc := Btc)
      (trX := trX) r₀ h t p q hlaw hBt hτ hRdS hF hbb hcov)
    (fun o i _ => by
      have hub' : hub = atomHub ρ roleOf hcoup := funext hhub
      rw [hub']
      exact reader_hubSec_zero ρ roleOf hcoup (QCQ) sec hsec0 _ (not_qIsX_even ρ) r₀ _ _ o i)
    (fun o i hne => hQ.reader_fits_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2)
      (roleOf := roleOf) (sec := sec) (hub := hub) (lineR := lineR) (tagTr := tagTr) (Btc := Btc) _ r₀ t p q hlaw
      o i hne)
    (sOf_pos ρ _)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
