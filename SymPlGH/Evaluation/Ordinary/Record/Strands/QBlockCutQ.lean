module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlockKeyedQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlockLetters
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the collected blocks read off at the cut, type Q

See Lemma 17.27.

At the cut a matrix part of `A` in the set of the ports of a tag is represented by a coordinate of the port with its
tuple (`port_rep`); a strand of `A` fixes the tag of the coordinate (`tupQ_A_fam`), so a strand fixes the tag of the
port when the tags of `A` are injective (`port_sep`). The nonzero entries of the matrix part of a collected block at a
tag have both their matrix parts of `A` in the set of the port of the tag, between the label and its step by the tag
(`block_blind_ports`).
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

section OneLetterBlind

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (live : ∀ x, Fin ((fullCoords Φ σL).dim x) → Prop) [∀ x, DecidablePred (live x)]
  (C : QCoordsK (liveCoords (fullCoords Φ σL) live))

/-- **A diagonal entry of a family on a one-letter word at a live coordinate gives a nonzero entry of its sector-blind
matrix part** at the matrix part of the coordinate, when the bit blocks of the family are along the bit matrices
(`hbb`). -/
theorem blindPart_one_entry {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList σL v) b c) (Φ.Idx (ofList σL u) b c) ℂ) (l c : J₀)
    (Bt : Fin 2 → Matrix (WordIdx C.μx v) (WordIdx C.μx u) ℂ) (τ : WordIdx C.dim₀ v → WordIdx C.dim₀ u → Fin 2)
    (hbb : ∀ j i, ∃ z : ℂ, bitBlk C.sp (fun j' i' => (kronAt Φ σL v l c * M l c * (kronAt Φ σL u l c)ᴴ)
      (embW (liveEmb (fullCoords Φ σL) live) v j') (embW (liveEmb (fullCoords Φ σL) live) u i')) j i =
        z • Bt (τ j i))
    (a₀ : Fin (C.dim₀ x)) (b : Fin (C.μx x))
    (hl : coordLabels Φ σL x (liveEmb (fullCoords Φ σL) live x ((C.sp x).symm (a₀, b))) = (l, c))
    (hK : readerKron Φ σL x (castFam Φ σL hu hv M) (liveEmb (fullCoords Φ σL) live x ((C.sp x).symm (a₀, b)))
      (liveEmb (fullCoords Φ σL) live x ((C.sp x).symm (a₀, b))) ≠ 0) :
    ∃ o i, blindPart C.sp Bt τ (fun j' i' => (kronAt Φ σL v l c * M l c * (kronAt Φ σL u l c)ᴴ)
      (embW (liveEmb (fullCoords Φ σL) live) v j') (embW (liveEmb (fullCoords Φ σL) live) u i')) o i ≠ 0 ∧
      headOfW x hu i = a₀ := by
  subst hu hv
  refine ⟨(a₀, ()), (a₀, ()), fun h0 => hK ?_, rfl⟩
  obtain ⟨z, hz⟩ := hbb (a₀, ()) (a₀, ())
  have e := bitBlk_eq_blind C.sp Bt τ _ (a₀, ()) (a₀, ()) ⟨z, hz⟩
  rw [h0, zero_smul] at e
  have e' := congrFun (congrFun e (b, ())) (b, ())
  rw [readerKron_eq_entry Φ σL x _ l c _ _ hl]
  exact e'

/-- A coordinate tuple of a word equal to a one-letter word in sets by position has its coordinate in the first set. -/
theorem wordIn_head {x : Fin T.letters} {u : List (Fin T.letters)} (hu : u = [x])
    (Q : ℕ → ∀ y : Fin T.letters, Fin (pdim Φ σL y) → Prop) (i : WordIdx (pdim Φ σL) u) (h : WordIn Q u i) :
    ∃ t, Q 0 x t := by
  subst hu
  exact ⟨i.1, h.1⟩

end OneLetterBlind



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

open scoped Notation.KBc Notation.CFG Notation.AT Notation.WOB_WIB

set_option hygiene false in
local notation "FL" => (fun ℓ : LineLetter N => ρ.letter (CompiledLetter.ofLine ℓ))

set_option hygiene false in
local notation "CFz" z:max => liveFam (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ')
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z) (Fam z)))

/-- **A matrix part in the set of the ports is the matrix part of a coordinate of the port**, with its tuple. -/
theorem port_rep (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (x : Fin T.letters)
    (i : Fin ((QCQ).dim₀ x)) (hi : QPS len vs Ls m x i) :
    ∃ t, PortSet ρ PG σ' Pt len vs Ls m x t ∧ ∀ j, (QT).tup₀ x i j = TupQ x t j := by
  obtain ⟨b, hb⟩ := hi
  refine ⟨liveEmb (fullCoords PG (someL σ')) LKG x (((QCQ).sp x).symm (i, b)), hb, fun j => ?_⟩
  have e := congrFun ((QT).htup x (((QCQ).sp x).symm (i, b))) j
  rw [Equiv.apply_symm_apply] at e
  rw [← hQ.qTuples_tupF_fst ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet x _ j, e,
    Equiv.symm_apply_apply]

variable (hιg : Function.Involutive ιg)

include hιg in
/-- **A strand of a coordinate of `A` fixes its tag** at the cut. -/
theorem tupQ_A_fam (t t' : Fin (pdim PG (someL σ') (ρ.letter .even))) (j : Fin (sOf ρ (ρ.letter .even)))
    (h : TupQ _ t j = TupQ _ t' j) :
    Option.map Prod.fst (CoreOf _ t).2.1 = Option.map Prod.fst (CoreOf _ t').2.1 := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [mergeAX_A, Option.map_some]
  by_cases hj : j.val = 0
  · rw [tupT_tot, tupT_tot, cutTupM_even_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l' i j hj,
      cutTupM_even_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a a' i' j hj] at h
    have e := (qEncA σ' P G' Blk B K _).injective h
    simp only [cutFam_A, mergeAX_A, Prod.mk.injEq] at e
    rw [e.2.1]
  · rw [tupT_tot, tupT_tot, cutTupM_even_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l' i j hj,
      cutTupM_even_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a a' i' j hj] at h
    have e := (qEncA σ' P G' Blk B K _).injective h
    simp only [cutFam_A, cutIota_A, mergeAX_A, Prod.mk.injEq] at e
    rw [hιg.injective e.2.1]

include hPt hιg in
/-- **A strand fixes the tag of the port of a matrix part of `A`** at one pair of labels, when the tags of `A` are
injective (`htg`). -/
theorem port_sep (htg : Function.Injective tg) (Ls : J₀ × J₀) (j : Fin (sOf ρ (ρ.letter .even))) (v v' : Fin d)
    (a a' : Fin ((QCQ).dim₀ (ρ.letter .even))) (h : QPS 1 (fun _ => v) (fun _ => Ls) 0 _ a)
    (h' : QPS 1 (fun _ => v') (fun _ => Ls) 0 _ a') (e : (QT).tup₀ _ a j = (QT).tup₀ _ a' j) : v = v' := by
  obtain ⟨t, ht, htt⟩ := hQ.port_rep ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt 1
    (fun _ => v) (fun _ => Ls) 0 _ a h
  obtain ⟨t', ht', htt'⟩ := hQ.port_rep ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt 1
    (fun _ => v') (fun _ => Ls) 0 _ a' h'
  have hf := hQ.tupQ_A_fam ρ σ' g₀ m₀ rest hιg t t' j (by rw [← htt, ← htt', e])
  have e1 := hPt v t (ht.2.1 (isSortT_even ρ))
  have e2 := hPt v' t' (ht'.2.1 (isSortT_even ρ))
  exact htg (Option.some.inj (e1.symm.trans (hf.trans e2)))

variable (hPgA : ∀ v, Pgt (ρ.letter .even) v = Pt (ρ.letter .even) v)
  (hcomm : ∀ (z : List (Fin d)) (w : W), FamComm ρ PG (someL σ') (ptAt PG (someL σ') Pgt z) (Fam z) (.block w))

include hinj hFc hcomm hPgA hshift in
/-- **The nonzero entries of the matrix part of a collected block at a tag** have both their matrix parts of `A` in the
set of the port of the tag, between the label and its step by the tag, when the grade projectors of `A` are the
projectors of the tags (`hPgA`) and the families of the collected blocks commute with them (`hcomm`). -/
theorem block_blind_ports (w : W) (v : Fin d) (l c : J₀) (hc : c = tagTr v • l)
    (o : WordIdx (QCQ).dim₀ (WOB w)) (i : WordIdx (QCQ).dim₀ (WIB w))
    (hne : qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [v] (AT (.block w) refs₀) l c o i ≠ 0) :
    QPS 1 (fun _ => v) (fun _ => (l, c)) 0 _ (headOfW (ρ.letter .even) (block_input ρ w) i) ∧
      QPS 1 (fun _ => v) (fun _ => (l, c)) 0 _ (lastOfW FL (ρ.letter .even) (ρ.words w) (block_output ρ w) o) := by
  have hconv : ∀ (Q : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
      (hQe : ∀ s, InSupp (Q (ρ.letter .even) 0) s → InSupp (Pt (ρ.letter .even) v) s) (L : ℕ)
      {wd : List (Fin T.letters)} (qq : Path J₀ wd) (hlen : wd.length = L + 1) (hq0 : qq 0 = l)
      (hql : qq (Fin.last _) = c) (m : ℕ) (x : Fin T.letters) (t : Fin (pdim PG (someL σ') x))
      (ht : m = L → x = ρ.letter .even ∧ InSupp (Q x 0) t ∧
        coordLabels PG (someL σ') x t = (lab qq m, lab qq (m + 1))),
      m = L → PortSet ρ PG σ' Pt 1 (fun _ => v) (fun _ => (l, c)) 0 x t := by
    intro Q hQe L wd qq hlen hq0 hql m x t ht hm
    obtain ⟨rfl, hs, hl⟩ := ht hm
    rw [hm] at hl
    have hP := hQe t hs
    refine ⟨Nat.one_pos, fun _ => hP, ?_⟩
    have hr : lab qq (L + 1) = c := by rw [← hlen, lab_last, hql]
    have st := hshift _ v t (isSortT_even ρ) hP
    rw [hl, tagSteps_smul] at st
    simp only at st
    rw [hr, hc] at st
    rw [hl, hr, smul_left_cancel (tagTr v) st.symm]
  have hsupp : ∀ j i₀, (CFz [v]) (AT (.block w) refs₀) l c j i₀ ≠ 0 →
      WordIn₀ (LiveSet (fullCoords PG (someL σ')) LKG (fun m x t => m = (ρ.words w).length →
        PortSet ρ PG σ' Pt 1 (fun _ => v) (fun _ => (l, c)) 0 x t)) (WOB w) j ∧
      WordIn₀ (LiveSet (fullCoords PG (someL σ')) LKG (fun m x t => m = 0 →
        PortSet ρ PG σ' Pt 1 (fun _ => v) (fun _ => (l, c)) 0 x t)) (WIB w) i₀ := by
    intro j i₀ hj
    unfold liveFam kronFam at hj
    obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, -, hpi⟩ :=
      cfgFamily_ports ρ roleOf PG (someL σ') Pt Pgt Fam [v] (AT (.block w) refs₀) l c _ _ hj
    rw [inProj_block ρ roleOf PG σ' Pt Pgt hinj w [v]] at hpi
    have hout := block_out_supp ρ roleOf PG σ' Pt Pgt Fam hinj hFc hcomm w [v] l c _ _ hj
    have Wo := wordIn_last_posOp FL (ρ.letter .even) (projAt (ptAt PG (someL σ') Pgt [v]) 0) (ρ.words w)
      (block_output ρ w) q _ hqf hout
    have Wi := wordIn_last_posOp FL (ρ.letter .even) (projAt (ptAt PG (someL σ') Pgt [v]) 0) []
      (block_input ρ w) p _ hpf hpi
    have hQe : ∀ s, InSupp (ptAt PG (someL σ') Pgt [v] (ρ.letter .even) 0) s → InSupp (Pt (ρ.letter .even) v) s :=
      fun s hs => by
        have e : ptAt PG (someL σ') Pgt [v] (ρ.letter .even) 0 = Pt (ρ.letter .even) v := hPgA v
        rwa [e] at hs
    refine ⟨(wordIn₀_liveSet_iff (fullCoords PG (someL σ')) LKG _ _ j).2 ((wordIn₀_iff_wordIn _ _ _).2
      (wordIn_mono (fun m x t ht => hconv (ptAt PG (someL σ') Pgt [v]) hQe (ρ.words w).length q
        (by rw [block_output]; simp) hq0 hql m x t ht) _ _ Wo)),
      (wordIn₀_liveSet_iff (fullCoords PG (someL σ')) LKG _ _ i₀).2 ((wordIn₀_iff_wordIn _ _ _).2
      (wordIn_mono (fun m x t ht => hconv (ptAt PG (someL σ') Pgt [v]) hQe 0 p
        (by rw [block_input]; rfl) hp0 hpl m x t ht) _ _ Wi))⟩
  have hb := blindM_ports (CFz [v]) (Btz [v]) (τz [v]) (AT (.block w) refs₀) l c _ _ hsupp o i hne
  obtain ⟨b₁, hb₁⟩ := wordIn₀_lastOfW FL (ρ.letter .even) (ρ.words w) (block_output ρ w) _ o hb.1
  obtain ⟨b₂, hb₂⟩ := wordIn₀_headOfW (ρ.letter .even) (block_input ρ w) _ i hb.2
  exact ⟨⟨b₂, hb₂ rfl⟩, ⟨b₁, hb₁ rfl⟩⟩

set_option hygiene false in
local notation "AR" x:max t₀:max =>
  ((Fin.natAdd T.signature.coupons x, readerRefs t₀) : RefAtom (withReaders T.signature))

open scoped Notation.WR Notation.WIR

variable (hRd : ∀ (z : List (Fin d)) (t₀ : ℕ), readerKron PG (someL σ') (ρ.letter .even)
    (readerFam PG (someL σ') (Fam z) (ρ.letter .even) t₀) = Pt (ρ.letter .even) (z.getD t₀ 0))

include hRd in
/-- **The input of a nonzero entry of the matrix part of the reader of `A` at a tag is in the set of the port of the
tag**, when the Kronecker operator of the family of the reader of `A` at a tag is the projector of the tag (`hRd`). -/
theorem readerA_blind_ports (v : Fin d) (b c : J₀) (o : WordIdx (QCQ).dim₀ (WR (ρ.letter .even)))
    (i : WordIdx (QCQ).dim₀ (WIR (ρ.letter .even)))
    (hne : qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [v] (AR (ρ.letter .even) 0) b c o i ≠ 0) :
    QPS 1 (fun _ => v) (fun _ => (b, c)) 0 _
      (headOfW (ρ.letter .even) (withReaders_input_reader T.signature (ρ.letter .even)) i) := by
  have hwo := withReaders_output_reader T.signature (ρ.letter .even)
  have hwi := withReaders_input_reader T.signature (ρ.letter .even)
  have hb := blindM_ports (CFz [v]) (Btz [v]) (τz [v]) (AR (ρ.letter .even) 0) b c
    (LiveSet (fullCoords PG (someL σ')) LKG (PortSet ρ PG σ' Pt 1 (fun _ => v) (fun _ => (b, c))))
    (LiveSet (fullCoords PG (someL σ')) LKG (PortSet ρ PG σ' Pt 1 (fun _ => v) (fun _ => (b, c))))
    (fun j i₀ hj => ?_) o i hne
  · exact wordIn₀_headOfW (ρ.letter .even) hwi _ i hb.2
  have hj' : (kronAt PG (someL σ') (WR (ρ.letter .even)) b c * Fam [v] (AR (ρ.letter .even) 0) b c *
      (kronAt PG (someL σ') (WIR (ρ.letter .even)) b c)ᴴ)
      (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ j) (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ i₀) ≠ 0 := by
    have e := cfgFamily_reader ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt [v])
      (ptAt PG (someL σ') Pgt [v]) (Fam [v]) (ρ.letter .even) (readerRefs 0)
    unfold liveFam kronFam at hj
    rw [e] at hj
    exact hj
  obtain ⟨h1, h2⟩ := wordIn_one_entry PG σ' hwi hwo _ b c _ _ hj'
    (PortSet ρ PG σ' Pt 1 (fun _ => v) (fun _ => (b, c)))
    (fun s s' hl hl' hK => by
      have hK2 : readerKron PG (someL σ') (ρ.letter .even) (readerFam PG (someL σ') (Fam [v]) (ρ.letter .even) 0)
          s s' ≠ 0 := hK
      rw [hRd [v] 0] at hK2
      exact ⟨⟨Nat.one_pos, fun _ => ⟨s', Or.inl hK2⟩, hl⟩, ⟨Nat.one_pos, fun _ => ⟨s, Or.inr hK2⟩, hl'⟩⟩)
  exact ⟨(wordIn₀_liveSet_iff (fullCoords PG (someL σ')) LKG _ _ j).2 ((wordIn₀_iff_wordIn _ _ _).2 h1),
    (wordIn₀_liveSet_iff (fullCoords PG (someL σ')) LKG _ _ i₀).2 ((wordIn₀_iff_wordIn _ _ _).2 h2)⟩

variable (trX : Bool → J₀ → Fin d → Gq)

include hRd in
/-- **A nonzero diagonal entry of a grade reader of `A` read off by keys at a tag** sits at the transition of the tag,
at the strand of a matrix part of `A` in the set of the port of the tag at the label. -/
theorem qGradeReader_supp (j : Fin 4) (hj : j.val < sOf ρ (ρ.letter .even)) (v : Fin d) (l : J₀) (z : Fin sd)
    (hz : rdDiag crd (qKeyFrRL tagTr trX κ crd KBc STRf) (.gradeReader (ρ.letter .even) j) v l z ≠ 0) :
    ∃ a, QPS 1 (fun _ => v) (fun _ => (l, tagTr v • l)) 0 _ a ∧ z = crd (tagTr v, (QT).tup₀ _ a ⟨j.val, hj⟩) := by
  obtain ⟨h', μ, rfl, hF⟩ := exists_of_readerL_diag_ne crd hz
  simp only [qKeyFrRL, qKeyGradeReader] at hF
  split_ifs at hF with hh
  · rw [Matrix.diagonal_apply_eq] at hF
    split_ifs at hF with hex
    · obtain ⟨o, i, hne, hμ⟩ := hex
      refine ⟨_, readerA_blind_ports (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
        (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (Btz := Btz) (τz := τz) (hRd := hRd) v l (tagTr v • l) o i hne, ?_⟩
      rw [hh, ← hμ]
      exact congrArg (fun m => crd (tagTr v, m)) (crdAt_singleW (sOf ρ) crd (QT).gr₀ (QT).tup₀ (ρ.letter .even)
        (withReaders_input_reader T.signature (ρ.letter .even)) i j.val hj)
    · exact absurd rfl hF
  · exact absurd rfl hF

set_option backward.proofsInPublic true in
include hRd in
/-- **The strands of `A` admitted by the gate of a collected block at the cut** are on each strand the strand of a
matrix part of `A` in the set of the port of the first tag at the label. -/
theorem blockGate_adm_cut (w : W) {kt' : ℕ} (t : Fin kt' → Fin d) (refs : TagRefs) (l : J₀) (ys xs : List (Fin sd))
    (hg : blockGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) (qKeyPlainML κ crd par KBc STRf)
      (qKeyCL crd KBc) w t refs l ys xs * 1 ≠ 0) :
    ∃ a₀ a₁, QPS 1 (fun _ => (CFG t refs).1) (fun _ => (l, tagTr (CFG t refs).1 • l)) 0 _ a₀ ∧
      QPS 1 (fun _ => (CFG t refs).1) (fun _ => (l, tagTr (CFG t refs).1 • l)) 0 _ a₁ ∧
      crdAt crd xs 0 = (QT).tup₀ _ a₀ ⟨0, by rw [sOf_even]; omega⟩ ∧
      crdAt crd xs 1 = (QT).tup₀ _ a₁ ⟨1, by rw [sOf_even]; omega⟩ := by
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  rw [mul_one] at hg
  unfold blockGate at hg
  obtain ⟨a₀, ha₀, hz₀⟩ := qGradeReader_supp (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest)
      (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
    (lineR := lineR) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU)
    (lineIdx := lineIdx) (hRd := hRd) (trX := trX)
    ⟨0, by norm_num⟩ h0 _ l _
    (left_ne_zero_of_mul (right_ne_zero_of_mul hg))
  obtain ⟨a₁, ha₁, hz₁⟩ := qGradeReader_supp (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest)
      (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
    (lineR := lineR) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU)
    (lineIdx := lineIdx) (hRd := hRd) (trX := trX)
    ⟨1, by norm_num⟩ h1 _ l _
    (right_ne_zero_of_mul (right_ne_zero_of_mul hg))
  refine ⟨a₀, a₁, ha₀, ha₁, ?_, ?_⟩
  · show crdIdx crd (xs.getD 0 0) = _
    rw [hz₀, crdIdx_crd]
  · show crdIdx crd (xs.getD 1 0) = _
    rw [hz₁, crdIdx_crd]

omit [Fintype J₀] [DecidableEq J₀] in
/-- Units commuting with every summand commute with the sum. -/
theorem opCommute_sum {O I Bk : Type} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [DecidableEq Bk]
    {Bn : ℕ} {ι' : Type} (SO : IdxShift O Bk Bn) (SI : IdxShift I Bk Bn) (s : Finset ι') (Km : ι' → Matrix O I ℂ)
    (h : ∀ v ∈ s, OpCommute SO SI (Km v)) : OpCommute SO SI (∑ v ∈ s, Km v) := fun i r s' => by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun v hv => h v hv i r s'

set_option hygiene false in
local notation "BU" w:max l:max g:max => qTagBlockU tagTr (qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz)
  (ρ.coupon (.block w)) l g

include hPlz hPglz hcPz hcPgz in
/-- **The units of a slot of `A` commute with the matrix part of a collected block at a list of tags** when its family
carries them (`hF`) and its twist vanishes (`hτ0`). -/
theorem block_blind_opComm (bo : Bool) (w : W) (z : List (Fin d)) (l c : J₀)
    (hτ0 : ∀ o i, τz z (AT (.block w) refs₀) l c o i = 0)
    (hF : ∀ (i : Blk) (r s : Fin B), shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG bo i r s) (WOB w)
        (ρ.words w).length l c * Fam z (AT (.block w) refs₀) l c =
      Fam z (AT (.block w) refs₀) l c * shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG bo i r s) (WIB w) 0 l c) :
    OpCommute (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) (WOB w) (ρ.words w).length (block_hmo ρ w)
        (block_hao ρ w))
      (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) (WIB w) 0 (block_hmi ρ w) (block_hai ρ w))
      (qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz z (AT (.block w) refs₀) l c) := fun i r s => by
  rw [← posOp_single_op (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) i r s _ _ (block_hmo ρ w) (block_hao ρ w),
    ← posOp_single_op (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) i r s _ 0 (block_hmi ρ w) (block_hai ρ w)]
  have hX := hQ.krW_comm_live_cfg hσ hlA2 hlX2 roleOf (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z) (hPlz z)
    (hPglz z) (hcPz z) (hcPgz z) (Fam z) bo bo (AT (.block w) refs₀) l c _ 0 (block_hmo ρ w) (block_hmi ρ w)
    (block_hao ρ w) (block_hai ρ w) i r s (hF i r s)
  exact blindM_comm (Btz z) (τz z) (AT (.block w) refs₀) l c _ _ hX (fun j j' i _ => by rw [hτ0, hτ0])
    (fun j i' i _ => by rw [hτ0, hτ0])

include hPlz hPglz hcPz hcPgz in
/-- The units of a slot of `A` commute with the union of the matrix parts of a collected block of a grade. -/
theorem blockU_opComm (bo : Bool) (w : W) (l : J₀) (g : Gq)
    (hτ0 : ∀ (z : List (Fin d)) (l c : J₀) o i, τz z (AT (.block w) refs₀) l c o i = 0)
    (hF : ∀ (z : List (Fin d)) (l c : J₀) (i : Blk) (r s : Fin B), shapeAt PG (someL σ')
        (unitQ (ML := ML) (MR := MR) GG bo i r s) (WOB w) (ρ.words w).length l c * Fam z (AT (.block w) refs₀) l c =
      Fam z (AT (.block w) refs₀) l c * shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG bo i r s) (WIB w) 0 l c) :
    OpCommute (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) (WOB w) (ρ.words w).length (block_hmo ρ w)
        (block_hao ρ w))
      (wordShift (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 bo) (WIB w) 0 (block_hmi ρ w) (block_hai ρ w)) (BU w l g) :=
  opCommute_sum _ _ _ _ fun v _ => block_blind_opComm (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (Pt := Pt) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (hPlz := hPlz) (hPglz := hPglz)
      (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) bo w [v] l (g • l) (hτ0 _ _ _) (hF _ _ _)

/-- **A nonzero entry of the union of the matrix parts of a collected block of a grade** is a nonzero entry of its
matrix part at a tag of the grade. -/
theorem blockU_entry (w : W) (l : J₀) (g : Gq) (o : WordIdx (QCQ).dim₀ (WOB w)) (i : WordIdx (QCQ).dim₀ (WIB w))
    (hne : (BU w l g) o i ≠ 0) :
    ∃ v, tagTr v = g ∧ qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [v] (AT (.block w) refs₀) l (g • l) o i ≠ 0 := by
  unfold qTagBlockU at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨v, hv, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨v, (Finset.mem_filter.mp hv).2, hne'⟩

include hinj hFc hcomm hPgA hshift in
/-- **The nonzero entries of the union of the matrix parts of a collected block of a grade** have both their matrix
parts of `A` in the set of the port of one tag of the grade. -/
theorem blockU_ports (w : W) (l : J₀) (g : Gq) (o : WordIdx (QCQ).dim₀ (WOB w)) (i : WordIdx (QCQ).dim₀ (WIB w))
    (hne : (BU w l g) o i ≠ 0) :
    ∃ v, tagTr v = g ∧ QPS 1 (fun _ => v) (fun _ => (l, g • l)) 0 _ (headOfW (ρ.letter .even) (block_input ρ w) i) ∧
      QPS 1 (fun _ => v) (fun _ => (l, g • l)) 0 _ (lastOfW FL (ρ.letter .even) (ρ.words w) (block_output ρ w) o) := by
  obtain ⟨v, hv, hne'⟩ := blockU_entry (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2)
    (Pt := Pt) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (Btz := Btz) (τz := τz) w l g o i hne
  exact ⟨v, hv, block_blind_ports (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (hshift := hshift) (hFc := hFc) (hinj := hinj)
    (Btz := Btz) (τz := τz) (hPgA := hPgA) (hcomm := hcomm) w v l (g • l) (by rw [hv]) o i hne'⟩

set_option hygiene false in
local notation "GATE" w:max t:max refs:max l:max => blockGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf)
  (qKeyPlainML κ crd par KBc STRf) (qKeyCL crd KBc) w t refs l

open scoped Notation.C1

variable (htg : Function.Injective tg)
  (hFu : ∀ (w : W) (bo : Bool) (z : List (Fin d)) (l c : J₀) (i : Blk) (r s : Fin B), shapeAt PG (someL σ')
      (unitQ (ML := ML) (MR := MR) GG bo i r s) (WOB w) (ρ.words w).length l c * Fam z (AT (.block w) refs₀) l c =
    Fam z (AT (.block w) refs₀) l c * shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG bo i r s) (WIB w) 0 l c)
  (hτ0 : ∀ (w : W) (z : List (Fin d)) (l c : J₀) o i, τz z (AT (.block w) refs₀) l c o i = 0)

include hinj hFc hcomm hPgA hshift hPt hRd hPlz hPglz hcPz hcPgz hιg htg hFu hτ0 in
/-- **The union of the matrix parts of a collected block at the grade of the first tag at the cut is keyed at its
column letter on the strand lists the gate admits** (Lemma 17.27), when the tags of `A` are injective (`htg`), the
family of the collected block carries the units of `A` (`hFu`) and its twist vanishes (`hτ0`). -/
theorem blockU_keyedOn (w : W) {kt' : ℕ} (t : Fin kt' → Fin d) (refs : TagRefs) (l : J₀) :
    KeyedOn (· = 1) (blockPos crd (2 * (ρ.words w).length)) (fun o i => (BU w l (tagTr (CFG t refs).1)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) (fun ys xs => (GATE w t refs l) ys xs * 1 ≠ 0) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  exact block_keyedOn₀ (sOf ρ) crd (QT).gr₀ (QT).tup₀ FL (ρ.letter .even) (sOf_ofLine ρ) (sOf_even ρ) (ActsT ρ)
    (hQ.slotQ hσ hlA2 hlX2 false) (hQ.slotQ hσ hlA2 hlX2 true) hA
    (fun v a => QPS 1 (fun _ => v) (fun _ => (l, tagTr (CFG t refs).1 • l)) 0 _ a) (ρ.words w) (block_output ρ w)
    (block_input ρ w) _ (block_hmo ρ w) (block_hao ρ w) (block_hmi ρ w) (block_hai ρ w)
    (blockU_opComm (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz)
      (tagTr := tagTr) (Btz := Btz) (τz := τz) false w l _ (hτ0 w) (hFu w false))
    (blockU_opComm (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (hPlz := hPlz) (hPglz := hPglz) (hcPz := hcPz) (hcPgz := hcPgz)
      (tagTr := tagTr) (Btz := Btz) (τz := τz) true w l _ (hτ0 w) (hFu w true))
    (hQ.slotKeeps₀_rowA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet hA)
    (hQ.slotKeeps₀_colA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet hA)
    (fun v => hQ.idxStrand₀_rowA_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt hA tg
      hPt 1 (fun _ => v) (fun _ => (l, tagTr (CFG t refs).1 • l)) 0)
    (fun v => hQ.idxStrand₀_colA_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt hA tg
      hPt 1 (fun _ => v) (fun _ => (l, tagTr (CFG t refs).1 • l)) 0)
    (fun o i h => by
      obtain ⟨v, -, h1, h2⟩ := blockU_ports (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2)
        (Pt := Pt) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (hshift := hshift) (hFc := hFc)
        (hinj := hinj) (Btz := Btz) (τz := τz) (hPgA := hPgA) (hcomm := hcomm) w l _ o i h
      exact ⟨v, h1, h2⟩)
    (fun j v v' a a' h h' e => port_sep (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest)
      (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog)
      (hline := hline) (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (tg := tg) (hPt := hPt)
      (hιg := hιg) htg _ j v v' a a' h h' e)
    _ (fun ys xs h => by
      obtain ⟨a₀, a₁, h₀, h₁, e₀, e₁⟩ := blockGate_adm_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀)
        (rest := rest) (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest)
        (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt)
        (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (lineR := lineR) (tagTr := tagTr) (Btz := Btz)
        (τz := τz) (κ := κ) (par := par) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (hRd := hRd)
        (trX := trX) w t refs l ys xs h
      exact ⟨_, a₀, a₁, h₀, h₁, e₀, e₁⟩)

/-- **The strands of the lines of a collected block read off by keys at the cut** are unit strands, the lines on the
index pair `(0, 0)`. -/
theorem blockCodes_qcut (hlix : ∀ m l, lineIdx m l = (0, 0)) (w : W) (l : J₀) :
    blockCodes ρ lineR (qKeyCL crd KBc) w l = (ρ.words w).flatMap (fun _ => [C1, C1]) := by
  have hK : ∀ m l, (KBc).lineIdx m l = (0, 0) := hlix
  unfold blockCodes
  simp only [digits_qKeyCL, hK]
  exact flatMap_pairsFrom_fst lineR (fun _ => [C1, C1]) _ _

variable (hgrL : ∀ (ℓ : LineLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))),
    grT PG (someL σ') gr (ρ.letter (CompiledLetter.ofLine ℓ)) t = 1)

include hinj hFc hcomm hPgA hshift hgrPt hgrL in
/-- **The strand lists of a nonzero entry of the union of the matrix parts of a collected block of a grade at the cut
satisfy the condition of the block at the grade**, the lines on the index pair `(0, 0)`. -/
theorem blockU_pat (hlix : ∀ m l, lineIdx m l = (0, 0)) (w : W) (l : J₀) (g : Gq) (o : WordIdx (QCQ).dim₀ (WOB w))
    (i : WordIdx (QCQ).dim₀ (WIB w)) (hne : (BU w l g) o i ≠ 0) :
    BlockCond crd g (blockCodes ρ lineR (qKeyCL crd KBc) w l) (STRf _ o) (STRf _ i) := by
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  obtain ⟨v, hv, hi, ho⟩ := blockU_ports (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2)
    (Pt := Pt) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (hshift := hshift) (hFc := hFc)
    (hinj := hinj) (Btz := Btz) (τz := τz) (hPgA := hPgA) (hcomm := hcomm) w l g o i hne
  have hgo : (QT).gr₀ (ρ.letter .even) (lastOfW FL (ρ.letter .even) (ρ.words w) (block_output ρ w) o) = g :=
    (hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt 1
      (fun _ => v) (fun _ => (l, g • l)) 0 _ ho).trans hv
  have hgi : (QT).gr₀ (ρ.letter .even) (headOfW (ρ.letter .even) (block_input ρ w) i) = g :=
    (hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt 1
      (fun _ => v) (fun _ => (l, g • l)) 0 _ hi).trans hv
  have hlineS : ∀ (b : LineLetter N) (x : Fin ((QCQ).dim₀ (FL b))),
      (List.ofFn fun j => crd ((QT).gr₀ (FL b) x, (QT).tup₀ (FL b) x j)) = [C1, C1] := fun b x =>
    hQ.line_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd hgrL b x
  have hys := toListS_lines_lastW (sOf ρ) crd (QT).gr₀ (QT).tup₀ FL (ρ.letter .even) (sOf_ofLine ρ) C1 hlineS
    (ρ.words w) (block_output ρ w) o
  have hxs := toListS_singleW (sOf ρ) crd (QT).gr₀ (QT).tup₀ (ρ.letter .even) (block_input ρ w) i
  have c0 := crdAt_lines_lastW (sOf ρ) crd (QT).gr₀ (QT).tup₀ FL (ρ.letter .even) (sOf_ofLine ρ) (ρ.words w)
    (block_output ρ w) o 0 h0
  have c1 := crdAt_lines_lastW (sOf ρ) crd (QT).gr₀ (QT).tup₀ FL (ρ.letter .even) (sOf_ofLine ρ) (ρ.words w)
    (block_output ρ w) o 1 h1
  have d0 := crdAt_singleW (sOf ρ) crd (QT).gr₀ (QT).tup₀ (ρ.letter .even) (block_input ρ w) i 0 h0
  have d1 := crdAt_singleW (sOf ρ) crd (QT).gr₀ (QT).tup₀ (ρ.letter .even) (block_input ρ w) i 1 h1
  rw [Nat.add_zero] at c0
  rw [hgo, ofFn_of_eq_two (sOf_even ρ)] at hys
  rw [hgi, ofFn_of_eq_two (sOf_even ρ)] at hxs
  refine ⟨?_, ?_⟩
  · beta_reduce
    rw [length_blockCodes, c0, c1, blockCodes_qcut (hQ := hQ) (ρ := ρ) (σ' := σ')
      (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt) (crd := crd) (roleOf := roleOf)
      (Pgt := Pgt) (Fam := Fam) (lineR := lineR) (tagTr := tagTr) (Btz := Btz) (τz := τz) (swapU := swapU)
      (blockU := blockU) (lineIdx := lineIdx) hlix, hys]
  · beta_reduce
    rw [d0, d1, hxs]

include hinj hFc hcomm hPgA hshift hPt hRd hιg htg in
/-- **Where the gate of a collected block admits, the union of its matrix parts at the grade of the first tag is its
matrix part at the first tag**: a strand of `A` fixes the tag. -/
theorem blockU_collapse (w : W) {kt' : ℕ} (t : Fin kt' → Fin d) (refs : TagRefs) (l : J₀)
    (o : WordIdx (QCQ).dim₀ (WOB w)) (i : WordIdx (QCQ).dim₀ (WIB w))
    (hg : (GATE w t refs l) (STRf _ o) (STRf _ i) * 1 ≠ 0) :
    (BU w l (tagTr (CFG t refs).1)) o i =
      qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [(CFG t refs).1] (AT (.block w) refs₀) l
        (tagTr (CFG t refs).1 • l) o i := by
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  obtain ⟨a₀, -, h₀, -, e₀, -⟩ := blockGate_adm_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀)
      (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf)
    (Pgt := Pgt) (Fam := Fam) (lineR := lineR) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (par := par)
    (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (hRd := hRd) (trX := trX) w t refs l _ _ hg
  unfold qTagBlockU
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_single (CFG t refs).1 (fun v hv hne => ?_)
    (fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim)
  by_contra hB
  have hvg : tagTr v = tagTr (CFG t refs).1 := (Finset.mem_filter.mp hv).2
  obtain ⟨hi, -⟩ := block_blind_ports (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2)
    (Pt := Pt) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (hshift := hshift) (hFc := hFc)
    (hinj := hinj) (Btz := Btz) (τz := τz) (hPgA := hPgA) (hcomm := hcomm) w v l _ (by rw [hvg]) o i hB
  have d0 := crdAt_singleW (sOf ρ) crd (QT).gr₀ (QT).tup₀ (ρ.letter .even) (block_input ρ w) i 0 h0
  exact hne (port_sep (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (tg := tg)
    (hPt := hPt) (hιg := hιg) htg _ ⟨0, h0⟩ v _ _ a₀ hi h₀ (d0.symm.trans e₀))

include hinj hFc hcomm hPgA hshift hPt hRd hιg htg hFu hτ0 hgrPt hgrL hPlz hPglz hcPz hcPgz hΨ in
/-- **The letters of a collected block at the cut are read off from its sector-blind matrix part where its gate
admits** (the hypothesis `hread` of `qM₀TableK_block_adm`, with `Mg g` the keyed letters of the union of the matrix
parts at the grade `g` and `U` the sector-blind matrix part), when the union of the matrix parts of a grade is the sum
of the matrix parts at the tags of the grade (`hbU`), the lines sit on the index pair `(0, 0)`, the law holds and the
bit matrices and the twists at the tags are those at the first tag. -/
theorem block_hread_cut (hlix : ∀ m l, lineIdx m l = (0, 0)) (w : W)
    (hbU : ∀ l g, blockU (ρ.coupon (.block w)) l g = BU w l g) (refs : TagRefs) (h : AT (.block w) refs ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ (WIB w)) (q : Path J₀ (WOB w))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.block w) refs) p = some q)
    (hBt : Btc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      Btz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      τz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (fun ys xs => BlockCond crd (tagTr (CFG t refs).1) (blockCodes ρ lineR (qKeyCL crd KBc) w (p 0)) ys xs ∧
        (GATE w t refs (p 0)) ys xs * 1 ≠ 0) (blockPos crd (2 * (ρ.words w).length))
      (keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1
        (fun o i => (KBc).block (ρ.coupon (.block w)) (p 0) (tagTr (CFG t refs).1) o i) (fun o => STRf _ o)
        (fun i => STRf _ i))
      (fun o i => if (GATE w t refs (p 0)) (STRf _ o) (STRf _ i) * 1 = 0 then 0
        else blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have e : (fun o i => (KBc).block (ρ.coupon (.block w)) (p 0) (tagTr (CFG t refs).1) o i) =
      fun o i => (BU w (p 0) (tagTr (CFG t refs).1)) o i := by
    funext o i
    exact congrFun (congrFun (hbU (p 0) _) o) i
  rw [e]
  have hB := qBlockBlk_blind (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (lineR := lineR)
    (tagTr := tagTr) (Btz := Btz) (τz := τz) (Btc := Btc) (sec := sec) (hub := hub) w refs h t p q hlaw hBt hτ
  refine readOff_gated_keyedOn κ (fun ys xs => (GATE w t refs (p 0)) ys xs * 1)
    (fun ys xs ys' xs' h₁ h₂ hp => ?_) (fun o i hne => ?_)
    (blockU_keyedOn (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
          (lineR := lineR)
      (tagTr := tagTr) (hshift := hshift) (hFc := hFc) (hinj := hinj) (hPlz := hPlz) (hPglz := hPglz)
      (hcPz := hcPz) (hcPgz := hcPgz) (Btz := Btz) (τz := τz) (κ := κ) (par := par) (swapU := swapU)
      (blockU := blockU) (lineIdx := lineIdx) (tg := tg) (hPt := hPt) (hPgA := hPgA) (hcomm := hcomm) (hRd := hRd)
      (trX := trX) (hιg := hιg) (htg := htg) (hFu := hFu) (hτ0 := hτ0) w t refs (p 0))
    (fun o i hg => ?_) (fun o i _ => ?_)
  · exact blockPos_det crd _ _ ys xs ys' xs' h₁ h₂ (by rw [length_blockCodes]; exact hp)
  · exact blockU_pat (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
          (lineR := lineR)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hFc := hFc) (hinj := hinj) (Btz := Btz) (τz := τz)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (hPgA := hPgA) (hcomm := hcomm) (hgrL := hgrL)
      hlix w (p 0) _ o i hne
  · rw [blockU_collapse (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
          (lineR := lineR)
      (tagTr := tagTr) (hshift := hshift) (hFc := hFc) (hinj := hinj) (Btz := Btz) (τz := τz) (κ := κ) (par := par)
      (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (tg := tg) (hPt := hPt) (hPgA := hPgA)
      (hcomm := hcomm) (hRd := hRd) (trX := trX) (hιg := hιg) (htg := htg) w t refs (p 0) o i hg, hB]
  · obtain ⟨c, hc⟩ := blindM_mem_range κ hbb hcov _ _ _ o i
    exact ⟨c, hc⟩

/-- **The cups of the lines of a collected block read off by keys at the cut are one** at the strands of its lines. -/
theorem blockCupVal_qcut (hlix : ∀ m l, lineIdx m l = (0, 0)) (w : W) (l : J₀) :
    blockCupVal ρ lineR (qKeyPlainML κ crd par KBc STRf) (qKeyCL crd KBc) w l = 1 := by
  have hK : ∀ m l, (KBc).lineIdx m l = (0, 0) := hlix
  unfold blockCupVal blockPairs
  rw [← List.map_reverse]
  generalize (pairsFrom lineR l (ρ.words w)).reverse = L
  induction L with
  | nil => rfl
  | cons pr L ih =>
    rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.prod_cons, ih, mul_one]
    simp [qKeyPlainML, digits_qKeyCL, hK]

variable (hPtA : ∀ v s s', Pt (ρ.letter .even) v s s' ≠ 0 → s = s')
  (hbbz : ∀ (v : Fin d) (l : J₀) j i, ∃ c : ℂ,
    bitBlk (QCQ).sp ((CFz [v]) (AR (ρ.letter .even) 0) l (tagTr v • l)) j i =
    c • Btz [v] (AR (ρ.letter .even) 0) l (tagTr v • l) (τz [v] (AR (ρ.letter .even) 0) l (tagTr v • l) j i))

include hRd hPtA hbbz in
/-- **The diagonal entry of a grade reader of `A` read off by keys at the strand of a matrix part of `A` in the set of
the port of a tag is one**: the matrix part of the reader of `A` at the tag is nonzero at the matrix part, the
Kronecker operator of the family of the reader being the projector of the tag (`hRd`), diagonal on `A` (`hPtA`). -/
theorem qGradeReader_one (j : Fin 4) (hj : j.val < sOf ρ (ρ.letter .even)) (v : Fin d) (l : J₀)
    (a : Fin ((QCQ).dim₀ (ρ.letter .even))) (ha : QPS 1 (fun _ => v) (fun _ => (l, tagTr v • l)) 0 _ a) :
    rdDiag crd (qKeyFrRL tagTr trX κ crd KBc STRf) (.gradeReader (ρ.letter .even) j) v l
      (crd (tagTr v, (QT).tup₀ _ a ⟨j.val, hj⟩)) = 1 := by
  obtain ⟨b, hb⟩ := ha
  have hP : Pt (ρ.letter .even) v (liveEmb (fullCoords PG (someL σ')) LKG _ (((QCQ).sp _).symm (a, b)))
      (liveEmb (fullCoords PG (someL σ')) LKG _ (((QCQ).sp _).symm (a, b))) ≠ 0 := by
    obtain ⟨s', hs'⟩ := hb.2.1 (isSortT_even ρ)
    rcases hs' with h | h
    · rwa [← hPtA v _ _ h] at h
    · rwa [hPtA v _ _ h] at h
  have hK : readerKron PG (someL σ') (ρ.letter .even) (castFam PG (someL σ')
      (withReaders_input_reader T.signature (ρ.letter .even)) (withReaders_output_reader T.signature (ρ.letter .even))
      (Fam [v] (AR (ρ.letter .even) 0))) (liveEmb (fullCoords PG (someL σ')) LKG _ (((QCQ).sp _).symm (a, b)))
      (liveEmb (fullCoords PG (someL σ')) LKG _ (((QCQ).sp _).symm (a, b))) ≠ 0 := by
    have e := hRd [v] 0
    unfold readerFam at e
    rw [e]
    exact hP
  have hX : (CFz [v]) (AR (ρ.letter .even) 0) l (tagTr v • l) = fun j' i' =>
      (kronAt PG (someL σ') (WR (ρ.letter .even)) l (tagTr v • l) * Fam [v] (AR (ρ.letter .even) 0) l (tagTr v • l) *
        (kronAt PG (someL σ') (WIR (ρ.letter .even)) l (tagTr v • l))ᴴ)
      (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ j') (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ i') := by
    funext j' i'
    unfold liveFam kronFam
    rw [cfgFamily_reader ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt [v]) (ptAt PG (someL σ') Pgt [v]) (Fam [v])
      (ρ.letter .even) (readerRefs 0)]
  have hbb' := hbbz v l
  rw [hX] at hbb'
  obtain ⟨o, i, hne, hi⟩ := blindPart_one_entry PG (someL σ') LKG QCQ
    (withReaders_input_reader T.signature (ρ.letter .even)) (withReaders_output_reader T.signature (ρ.letter .even))
    (Fam [v] (AR (ρ.letter .even) 0)) l (tagTr v • l) _ _ hbb' a b hb.2.2 hK
  have hne' : (KBc).reader (ρ.letter .even) v l o i ≠ 0 := by
    show blindM (CFz [v]) (Btz [v]) (τz [v]) (AR (ρ.letter .even) 0) l (tagTr v • l) o i ≠ 0
    unfold blindM
    rw [hX]
    exact hne
  have hc := crdAt_singleW (sOf ρ) crd (QT).gr₀ (QT).tup₀ (ρ.letter .even)
    (withReaders_input_reader T.signature (ρ.letter .even)) i j.val hj
  rw [hi] at hc
  simp only [rdDiag, readerL, gradedL_crd, blockL, id, ↓reduceIte, qKeyFrRL, qKeyGradeReader, Matrix.diagonal_apply_eq]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨o, i, hne', hc⟩)

include hinj hFc hcomm hPgA hshift hgrPt hgrL hRd hPtA hbbz in
/-- **The gate of a collected block at the cut is one at the nonzero entries of its matrix part at the first tag**:
the cups of its lines at their unit strands, the class readers of the tag at the strands of its `A`. -/
theorem block_gate_one (hlix : ∀ m l, lineIdx m l = (0, 0)) (w : W) {kt' : ℕ} (t : Fin kt' → Fin d)
    (refs : TagRefs) (l : J₀) (o : WordIdx (QCQ).dim₀ (WOB w)) (i : WordIdx (QCQ).dim₀ (WIB w))
    (hne : qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [(CFG t refs).1] (AT (.block w) refs₀) l
      (tagTr (CFG t refs).1 • l) o i ≠ 0) :
    (GATE w t refs l) (STRf _ o) (STRf _ i) = 1 := by
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  obtain ⟨hi, -⟩ := block_blind_ports (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2)
    (Pt := Pt) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (hshift := hshift) (hFc := hFc)
    (hinj := hinj) (Btz := Btz) (τz := τz) (hPgA := hPgA) (hcomm := hcomm) w _ l _ rfl o i hne
  have hgi : (QT).gr₀ (ρ.letter .even) (headOfW (ρ.letter .even) (block_input ρ w) i) = tagTr (CFG t refs).1 :=
    hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt 1
      (fun _ => (CFG t refs).1) (fun _ => (l, tagTr (CFG t refs).1 • l)) 0 _ hi
  have hxs := toListS_singleW (sOf ρ) crd (QT).gr₀ (QT).tup₀ (ρ.letter .even) (block_input ρ w) i
  rw [hgi, ofFn_of_eq_two (sOf_even ρ)] at hxs
  have hlineS : ∀ (b : LineLetter N) (x : Fin ((QCQ).dim₀ (FL b))),
      (List.ofFn fun j => crd ((QT).gr₀ (FL b) x, (QT).tup₀ (FL b) x j)) = [C1, C1] := fun b x =>
    hQ.line_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd hgrL b x
  have htk := take_lines_lastW (sOf ρ) crd (QT).gr₀ (QT).tup₀ FL (ρ.letter .even) (sOf_ofLine ρ) C1 hlineS
    (ρ.words w) (block_output ρ w) o
  have hcodes := blockCodes_qcut (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (lineR := lineR) (tagTr := tagTr) (Btz := Btz)
    (τz := τz) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (kyE := kyE) (kyX := kyX)
    (kyEv := kyEv) (kyO := kyO) (kyL := kyL) hlix w l
  have hr0 : rdDiag crd (qKeyFrRL tagTr trX κ crd KBc STRf) (.gradeReader (ρ.letter .even) ⟨0, by norm_num⟩)
      (CFG t refs).1 l (crd (tagTr (CFG t refs).1,
        (QT).tup₀ (ρ.letter .even) (headOfW (ρ.letter .even) (block_input ρ w) i) ⟨0, h0⟩)) = 1 := qGradeReader_one
            (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
          (lineR := lineR)
    (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU)
    (lineIdx := lineIdx) (hRd := hRd) (trX := trX) (hPtA := hPtA) (hbbz := hbbz) ⟨0, by norm_num⟩ h0 _ l _ hi
  have hr1 : rdDiag crd (qKeyFrRL tagTr trX κ crd KBc STRf) (.gradeReader (ρ.letter .even) ⟨1, by norm_num⟩)
      (CFG t refs).1 l (crd (tagTr (CFG t refs).1,
        (QT).tup₀ (ρ.letter .even) (headOfW (ρ.letter .even) (block_input ρ w) i) ⟨1, h1⟩)) = 1 := qGradeReader_one
            (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
          (lineR := lineR)
    (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (swapU := swapU) (blockU := blockU)
    (lineIdx := lineIdx) (hRd := hRd) (trX := trX) (hPtA := hPtA) (hbbz := hbbz) ⟨1, by norm_num⟩ h1 _ l _ hi
  have hcup := blockCupVal_qcut (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt)
    (Fam := Fam) (lineR := lineR) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (par := par) (swapU := swapU)
    (blockU := blockU) (lineIdx := lineIdx) (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO)
    (kyL := kyL) hlix w l
  unfold blockGate
  beta_reduce
  rw [htk, ← hcodes, ite_eq_left_of_eq_true _ _ (eq_true rfl), hcup, hxs]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hr0, hr1, one_mul, one_mul]

include hinj hFc hcomm hPgA hshift hgrPt hgrL hRd hPtA hbbz hΨ in
/-- **The sector-blind matrix part of a collected block at the cut is its gate times itself** (the hypothesis `hblk`
of `qM₀TableK_block_adm` with `U` the sector-blind matrix part): where the law holds it is the matrix part at the first
tag, whose gate is one at its nonzero entries. -/
theorem block_hblk_cut (hlix : ∀ m l, lineIdx m l = (0, 0)) (w : W) (refs : TagRefs) (h : AT (.block w) refs ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ (WIB w)) (q : Path J₀ (WOB w))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.block w) refs) p = some q)
    (hBt : Btc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      Btz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      τz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _)))
    (o : WordIdx (QCQ).dim₀ (WOB w)) (i : WordIdx (QCQ).dim₀ (WIB w)) :
    blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) o i =
      κ ((GATE w t refs (p 0)) (STRf _ o) (STRf _ i) * 1) *
        blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) o i := by
  have hB := qBlockBlk_blind (hQ := hQ) (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam) (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (lineR := lineR)
    (tagTr := tagTr) (Btz := Btz) (τz := τz) (Btc := Btc) (sec := sec) (hub := hub) w refs h t p q hlaw hBt hτ
  have key : ∀ o i, blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) o i ≠ 0 →
      (GATE w t refs (p 0)) (STRf _ o) (STRf _ i) = 1 := fun o i hne => by
    rw [← hB] at hne
    exact block_gate_one (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
        (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
        (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (Pgt := Pgt) (Fam := Fam)
            (lineR := lineR)
      (tagTr := tagTr) (hgrPt := hgrPt) (hshift := hshift) (hFc := hFc) (hinj := hinj) (Btz := Btz) (τz := τz)
      (κ := κ) (par := par) (swapU := swapU) (blockU := blockU) (lineIdx := lineIdx) (hPgA := hPgA) (hcomm := hcomm)
      (hRd := hRd) (trX := trX) (hgrL := hgrL) (hPtA := hPtA) (hbbz := hbbz) hlix w t refs (p 0) o i hne
  exact eq_gate_mul_of_one (sO := fun o => STRf _ o) (sI := fun i => STRf _ i) κ _ _ key o i

include hinj hFc hcomm hPgA hshift in
/-- **The nonzero entries of the block of a collected block step their label paths as its law prescribes** at the cut:
its `A` by the transition of the first tag on both sides, its lines by their permutations (`hL`). -/
theorem block_hioQ (hL : LineDims ρ lineR PG (someL σ')) (w : W) (τ : Config d) (l c : J₀)
    (p : Path J₀ (WIB w)) (q : Path J₀ (WOB w))
    (o : WordIdx (pdim PG (someL σ')) (WOB w)) (i : WordIdx (pdim PG (someL σ')) (WIB w))
    (hne : couponBlk ρ roleOf PG σ' Pt Pgt Fam (ρ.coupon (.block w)) (cfgList τ) l c o i ≠ 0)
    (_ : p 0 = l) (_ : p (Fin.last _) = c) (_ : q 0 = l) (_ : q (Fin.last _) = c)
    (ho : LabelsFit PG (someL σ') _ q o) (hi : LabelsFit PG (someL σ') _ p i) :
    StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.block w) τ).1 (lab p) ∧
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.block w) τ).2 (lab q) := by
  rw [roleCsP_block]
  obtain ⟨-, -, -, hpi⟩ := cfgFamily_ports ρ roleOf PG (someL σ') Pt Pgt Fam (cfgList τ)
    (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c o i hne
  rw [inProj_block ρ roleOf PG σ' Pt Pgt hinj w (cfgList τ)] at hpi
  have hPs : ∀ s, InSupp (projAt (ptAt PG (someL σ') Pgt (cfgList τ)) 0 (ρ.letter .even)) s →
      (coordLabels PG (someL σ') (ρ.letter .even) s).2 = tagTr τ.1 • (coordLabels PG (someL σ') _ s).1 :=
    fun s hs => by
      have e : projAt (ptAt PG (someL σ') Pgt (cfgList τ)) 0 (ρ.letter .even) = Pt (ρ.letter .even) τ.1 := hPgA τ.1
      rw [e] at hs
      exact hshift _ τ.1 s (isSortT_even ρ) hs
  refine ⟨?_, ?_⟩
  · have Wi := wordIn_last_posOp FL (ρ.letter .even) (projAt (ptAt PG (someL σ') Pgt (cfgList τ)) 0) []
      (block_input ρ w) p i hi hpi
    obtain ⟨s, hs⟩ := wordIn_head PG (someL σ') (block_input ρ w) _ i Wi
    obtain ⟨-, hS, hsl⟩ := hs rfl
    have hst := hPs s hS
    rw [hsl] at hst
    refine ⟨fun h hh => ?_, trivial⟩
    rw [← Option.some.inj hh]
    simpa using hst
  · refine stepsOK_of_posOp_eq PG (someL σ') (block_output ρ w)
      (PosFam.single (ρ.words w).length (projAt (ptAt PG (someL σ') Pgt (cfgList τ)) 0)) _ q o (by simp)
      (fun m hm h hc => ?_) ho (block_out_supp ρ roleOf PG σ' Pt Pgt Fam hinj hFc hcomm w (cfgList τ) l c o i hne)
    rcases Nat.lt_or_ge m (ρ.words w).length with hlt | hge
    · have hc' : h = lineR ((ρ.words w)[m]'hlt) := by
        rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map,
          List.getElem?_eq_getElem hlt] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      subst hc'
      have e : ((ρ.words w).map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]).get ⟨m, hm⟩ =
          ρ.letter (CompiledLetter.ofLine ((ρ.words w)[m]'hlt)) := by
        simp [List.getElem_append_left, hlt]
      rw [e]
      intro s _
      exact line_step ρ lineR hL _ s
    · have hme : m = (ρ.words w).length := by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hm
        omega
      subst hme
      have hc' : h = tagSteps tagTr τ.1 := by
        rw [List.getElem?_append_right (by simp)] at hc
        simp at hc
        exact hc.symm
      subst hc'
      have e : ((ρ.words w).map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]).get
          ⟨(ρ.words w).length, hm⟩ = ρ.letter .even := by
        simp
      rw [e]
      intro s hs
      simp only [PosFam.single, ↓reduceIte] at hs
      have := hPs s hs
      simpa using this

include hΨ hFc hinj hcomm hPgA hshift in
/-- **The nonzero entries of the sector-blind matrix part of a collected block at the cut fit the label paths of the
law** (the hypothesis `hfit` of `qM₀TableK_block_adm`), when the dimensions of the lines are those of their steps
(`hL`). -/
theorem block_hfit_cut (hL : LineDims ρ lineR PG (someL σ')) (w : W) (refs : TagRefs) (h : AT (.block w) refs ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ (WIB w)) (q : Path J₀ (WOB w))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.block w) refs) p = some q)
    (o : WordIdx (QCQ).dim₀ (WOB w)) (i : WordIdx (QCQ).dim₀ (WIB w))
    (hne : blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) o i ≠ 0) :
    Fits₀Of (QCQ).lab₀ _ q o ∧ Fits₀Of (QCQ).lab₀ _ p i := by
  have hend := last_eq_endOfP ρ roleOf tagTr lineR hinj (.block w) rfl _ refs p q hlaw
  refine blindM_fits (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) p q (fun j i₀ hj => ?_) o i hne
  have e : (LFt t) (AT (.block w) refs) (p 0) (p (Fin.last _)) j i₀ =
      couponBlk ρ roleOf PG σ' Pt Pgt Fam (ρ.coupon (.block w)) (cfgList (CFG t refs)) (p 0)
        (endOfP ρ tagTr lineR (.block w) (CFG t refs) (p 0))
        (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ j) (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ i₀) := by
    rw [← hend]
    unfold liveFam kronFam couponBlk
    dsimp only
    rw [hΨ t _ h, cfgFamily_canon ρ roleOf PG (someL σ') Pt Pgt Fam hFc (ρ.coupon (.block w)) (List.ofFn t) refs]
  rw [e] at hj
  obtain ⟨h1, h2⟩ := plain_fitP ρ roleOf tagTr lineR PG σ' Pt Pgt Fam hinj (.block w) rfl
    (block_hioQ (hQ := hQ) (ρ := ρ) (σ' := σ') (Pt := Pt) (roleOf := roleOf) (lineR := lineR) (Pgt := Pgt)
      (Fam := Fam) (tagTr := tagTr) (hshift := hshift) (hFc := hFc) (hinj := hinj) (hPgA := hPgA)
      (hcomm := hcomm) hL w) refs t p q hlaw _ _ hj
  exact ⟨(fits_live (fullCoords PG (someL σ')) LKG _ q j).2 ((labelsFit_iff_fits PG (someL σ') _ q _).1 h1),
    (fits_live (fullCoords PG (someL σ')) LKG _ p i₀).2 ((labelsFit_iff_fits PG (someL σ') _ p _).1 h2)⟩

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
