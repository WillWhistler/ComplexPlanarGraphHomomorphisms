module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QReaderBlind
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the readers read off at the cut, type Q

See Lemma 17.27.

At the cut the nonzero entries of the sector-blind matrix part of the configured family at the reader of a sort letter
lie in the sets of matrix parts of the port of its tag between the label and its step by the tag, when the Kronecker
operators of the families of the reader are supported on the projectors of the tags (`reader_cfg_ports_cut`); their
strand lists then satisfy the condition of the reader at the transition of its reader (`readerA_pat_cut`,
`readerX_pat_cut`), the matrix part is keyed at the carrier (`readerA_hkey_cfg`, `readerX_hkey_cfg`), and the letters of
the reader are read off from the sector-blind matrix part of the family at the tags (`readerA_hread_cut`,
`readerX_hread_cut`: the hypothesis `hread` of `qM₀TableK_reader_zero` and `qM₀TableK_reader`).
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
  (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
    Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))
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

open scoped Notation.KBc Notation.CFG Notation.AT Notation.AR Notation.AR0 Notation.WR

set_option hygiene false in
local notation "SL" w:max o:max => toListS (sOf ρ) w (tupCoordsQ (sOf ρ) (QT).gr₀ (QT).tup₀ crd w o)

open scoped Notation.RV

omit [Nonempty Gq] in
/-- **Two strand lists at one transition satisfy the condition of a reader** there. -/
theorem readerCond_ofFn (g : Gq) (s : ℕ) (f f' : Fin s → Fin (qCodeN σ' P G' Blk B K)) :
    ReaderCond crd g s (List.ofFn fun j => crd (g, f j)) (List.ofFn fun j => crd (g, f' j)) :=
  ⟨by simp, by simp, fun j => ⟨by rw [getD_ofFn_crd, crdAt_ofFn], by rw [getD_ofFn_crd, crdAt_ofFn]⟩⟩

include hFr in
/-- **The nonzero entries of the sector-blind matrix part of the configured family at the reader of a sort letter lie
in the sets of matrix parts of the port of its tag** between the outer labels, when the Kronecker operators of the
families of the reader are supported on the projectors of the tags (`hRdS`). -/
theorem reader_cfg_ports_cut (x : Fin T.letters)
    (hRdS : ∀ (z : List (Fin d)) (u₀ : ℕ) (s s' : Fin (pdim PG (someL σ') x)),
      readerKron PG (someL σ') x (readerFam PG (someL σ') (Fam z) x u₀) s s' ≠ 0 →
        InSupp (Pt x (z.getD u₀ 0)) s ∧ InSupp (Pt x (z.getD u₀ 0)) s')
    (r₀ : TagRefs) (t : Fin kt → Fin d) (b c : J₀)
    (o : WordIdx (QCQ).dim₀ (WR x)) (i : WordIdx (QCQ).dim₀ ((withReaders T.signature).input
      (Fin.natAdd T.signature.coupons x)))
    (hne : blindM (CFt t) Btc TWc (AR x r₀) b c o i ≠ 0) :
    WordIn₀ (QPS 1 (fun _ => RV t r₀) (fun _ => (b, c))) _ o ∧
      WordIn₀ (QPS 1 (fun _ => RV t r₀) (fun _ => (b, c))) _ i := by
  have hwo := withReaders_output_reader T.signature x
  have hwi := withReaders_input_reader T.signature x
  refine blindM_ports (CFt t) Btc TWc (AR x r₀) b c
    (LiveSet (fullCoords PG (someL σ')) LKG (PortSet ρ PG σ' Pt 1 (fun _ => RV t r₀) (fun _ => (b, c))))
    (LiveSet (fullCoords PG (someL σ')) LKG (PortSet ρ PG σ' Pt 1 (fun _ => RV t r₀) (fun _ => (b, c))))
    (fun j i₀ hj => ?_) o i hne
  have hv : (List.ofFn t).getD r₀.1.2 0 = RV t r₀ := by simp [refConfig, refTag]
  have hj' : (kronAt PG (someL σ') (WR x) b c * Fam (List.ofFn t) (AR x (readerRefs r₀.1.2)) b c *
      (kronAt PG (someL σ') ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)) b c)ᴴ)
      (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ j) (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ i₀) ≠ 0 := by
    have e := cfgFamily_reader ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (List.ofFn t))
      (ptAt PG (someL σ') Pgt (List.ofFn t)) (Fam (List.ofFn t)) x r₀
    unfold liveFam kronFam at hj
    rw [e, hFr (List.ofFn t) (List.ofFn t) x r₀ (readerRefs r₀.1.2) rfl] at hj
    exact hj
  obtain ⟨h1, h2⟩ := wordIn_one_entry PG σ' hwi hwo _ b c _ _ hj'
    (PortSet ρ PG σ' Pt 1 (fun _ => RV t r₀) (fun _ => (b, c)))
    (fun s s' hl hl' hK => ⟨⟨Nat.one_pos, fun _ => hv ▸ (hRdS _ r₀.1.2 s s' hK).1, hl⟩,
      ⟨Nat.one_pos, fun _ => hv ▸ (hRdS _ r₀.1.2 s s' hK).2, hl'⟩⟩)
  exact ⟨(wordIn₀_liveSet_iff (fullCoords PG (someL σ')) LKG _ _ j).2 ((wordIn₀_iff_wordIn _ _ _).2 h1),
    (wordIn₀_liveSet_iff (fullCoords PG (someL σ')) LKG _ _ i₀).2 ((wordIn₀_iff_wordIn _ _ _).2 h2)⟩

include hgrPt in
/-- **The strand lists of a nonzero entry of the reader of `A` at the cut satisfy the condition of the reader at the
grade of its tag** when its matrix parts lie in the sets of the port of the tag. -/
theorem readerA_pat_cut (v : Fin d) (Ls : J₀ × J₀)
    (o : WordIdx (QCQ).dim₀ (WR (ρ.letter .even)))
    (i : WordIdx (QCQ).dim₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter .even))))
    (ho : WordIn₀ (QPS 1 (fun _ => v) (fun _ => Ls)) _ o) (hi : WordIn₀ (QPS 1 (fun _ => v) (fun _ => Ls)) _ i) :
    ReaderCond crd (tagTr v) (sOf ρ (ρ.letter .even)) (SL _ o) (SL _ i) := by
  obtain ⟨a, ha, hs⟩ := hQ.str_one ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd _ _
    (withReaders_output_reader T.signature _) o ho
  obtain ⟨a', ha', hs'⟩ := hQ.str_one ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd _ _
    (withReaders_input_reader T.signature _) i hi
  rw [hs, hs', hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt 1
      (fun _ => v) (fun _ => Ls) 0 a ha,
    hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt 1
      (fun _ => v) (fun _ => Ls) 0 a' ha']
  exact readerCond_ofFn σ' crd _ _ _ _

variable (trXL : Bool → J₀ → J₀ → Gq)
  (hgrXL : ∀ b (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), grT PG (someL σ') gr (ρ.letter (.odd b)) t =
    trXL b (coordLabels PG (someL σ') _ t).1 (coordLabels PG (someL σ') _ t).2)
  (hshiftX : ∀ b v (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), InSupp (Pt (ρ.letter (.odd b)) v) t →
    (coordLabels PG (someL σ') _ t).2 = tagTr v • (coordLabels PG (someL σ') _ t).1)

include hgrXL hshiftX in
/-- **The strand lists of a nonzero entry of the reader of a typed `X` at the cut satisfy the condition of the reader at
the transition of its frame** from the left label of the port by its tag, when its matrix parts lie in the sets of the
port of the tag. -/
theorem readerX_pat_cut (b : Bool) (v : Fin d) (Ls : J₀ × J₀)
    (o : WordIdx (QCQ).dim₀ (WR (ρ.letter (.odd b))))
    (i : WordIdx (QCQ).dim₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)))))
    (ho : WordIn₀ (QPS 1 (fun _ => v) (fun _ => Ls)) _ o) (hi : WordIn₀ (QPS 1 (fun _ => v) (fun _ => Ls)) _ i) :
    ReaderCond crd (trXL b Ls.1 (tagTr v • Ls.1)) (sOf ρ (ρ.letter (.odd b))) (SL _ o) (SL _ i) := by
  obtain ⟨a, ha, hs⟩ := hQ.str_one ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd _ _
    (withReaders_output_reader T.signature _) o ho
  obtain ⟨a', ha', hs'⟩ := hQ.str_one ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd _ _
    (withReaders_input_reader T.signature _) i hi
  rw [hs, hs', hQ.gr₀_portX ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr trXL hgrXL
      hshiftX b 1 (fun _ => v) (fun _ => Ls) 0 a ha,
    hQ.gr₀_portX ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr trXL hgrXL
      hshiftX b 1 (fun _ => v) (fun _ => Ls) 0 a' ha']
  exact readerCond_ofFn σ' crd _ _ _ _

open scoped Notation.WIR

include hPt hsec hPlz hPglz hcPz hcPgz hFr in
/-- **The sector-blind matrix part of the configured family at the reader of `A` is keyed at its carrier** when the
family of the reader carries the column units of its letter (`hF`) and its Kronecker operators are supported on the
projectors of the tags (`hRdS`). -/
theorem readerA_hkey_cfg
    (hRdS : ∀ (z : List (Fin d)) (u₀ : ℕ) (s s' : Fin (pdim PG (someL σ') (ρ.letter .even))),
      readerKron PG (someL σ') _ (readerFam PG (someL σ') (Fam z) (ρ.letter .even) u₀) s s' ≠ 0 →
        InSupp (Pt _ (z.getD u₀ 0)) s ∧ InSupp (Pt _ (z.getD u₀ 0)) s')
    (r₀ : TagRefs) (t : Fin kt → Fin d) (b c : J₀)
    (hF : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WR (ρ.letter .even)) 0 b c *
          Fam (List.ofFn t) (AR (ρ.letter .even) r₀) b c =
        Fam (List.ofFn t) (AR (ρ.letter .even) r₀) b c *
          shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WIR (ρ.letter .even)) 0 b c) :
    KeyedBy (· = readerCarrier ρ (ρ.letter .even)) (readerPos crd (sOf ρ (ρ.letter .even)))
      (fun o i => blindM (CFt t) Btc TWc (AR (ρ.letter .even) r₀) b c o i) (STR (WR (ρ.letter .even)))
      (STR (WIR (ρ.letter .even))) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := withReaders_output_reader T.signature (ρ.letter .even)
  have hwi := withReaders_input_reader T.signature (ρ.letter .even)
  have hm : 0 < (WR (ρ.letter .even)).length := by rw [hwo]; simp
  have hm' : 0 < (WIR (ρ.letter .even)).length := by rw [hwi]; simp
  have ho : ActsT ρ (WR (ρ.letter .even))[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hi : ActsT ρ (WIR (ρ.letter .even))[0] := by rw [getElem_of_eq' hwi]; exact hA
  exact hQ.readerA_keyed_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt hA _
    (by simp [readerCarrier, readerMult, letterOf_letter]) hwo hwi _
    (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf (ptAt PG (someL σ') Pt (List.ofFn t))
      (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _) (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc
      hub true true (AR (ρ.letter .even) r₀) b c 0 0 hm hm' ho hi i r r' (hF i r r'))
    1 1 (fun _ => RV t r₀) (fun _ => RV t r₀) (fun _ => (b, c)) (fun _ => (b, c))
    (fun o i h => hQ.reader_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (sec := sec) (hub := hub) (Btc := Btc) (Pgt := Pgt) (Fam := Fam) (hFr := hFr) _ hRdS
        r₀ t b c o i h)

include hPt hsec hPlz hPglz hcPz hcPgz hFr hblkX in
/-- **The sector-blind matrix part of the configured family at the reader of a typed `X` is keyed at its carrier**
when the family of the reader carries the row and column units of its letter (`hFR`, `hFC`) and its Kronecker
operators are supported on the projectors of the tags (`hRdS`). -/
theorem readerX_hkey_cfg (bb : Bool)
    (hRdS : ∀ (z : List (Fin d)) (u₀ : ℕ) (s s' : Fin (pdim PG (someL σ') (ρ.letter (.odd bb)))),
      readerKron PG (someL σ') _ (readerFam PG (someL σ') (Fam z) (ρ.letter (.odd bb)) u₀) s s' ≠ 0 →
        InSupp (Pt _ (z.getD u₀ 0)) s ∧ InSupp (Pt _ (z.getD u₀ 0)) s')
    (r₀ : TagRefs) (t : Fin kt → Fin d) (b c : J₀)
    (hFR : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG false i r r') (WR (ρ.letter (.odd bb))) 0 b c *
          Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) b c =
        Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) b c *
          shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG false i r r') (WIR (ρ.letter (.odd bb))) 0 b c)
    (hFC : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WR (ρ.letter (.odd bb))) 0 b c *
          Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) b c =
        Fam (List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) b c *
          shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') (WIR (ρ.letter (.odd bb))) 0 b c) :
    KeyedBy (· = readerCarrier ρ (ρ.letter (.odd bb))) (readerPos crd (sOf ρ (ρ.letter (.odd bb))))
      (fun o i => blindM (CFt t) Btc TWc (AR (ρ.letter (.odd bb)) r₀) b c o i) (STR (WR (ρ.letter (.odd bb))))
      (STR (WIR (ρ.letter (.odd bb)))) := by
  have hX : ActsT ρ (ρ.letter (.odd bb)) := Or.inr ⟨bb, rfl⟩
  have hwo := withReaders_output_reader T.signature (ρ.letter (.odd bb))
  have hwi := withReaders_input_reader T.signature (ρ.letter (.odd bb))
  have hm : 0 < (WR (ρ.letter (.odd bb))).length := by rw [hwo]; simp
  have hm' : 0 < (WIR (ρ.letter (.odd bb))).length := by rw [hwi]; simp
  have ho : ActsT ρ (WR (ρ.letter (.odd bb)))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hi : ActsT ρ (WIR (ρ.letter (.odd bb)))[0] := by rw [getElem_of_eq' hwi]; exact hX
  exact hQ.readerX_keyed_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt blkXv
    hblkX bb hX _
    (by rw [readerCarrier_odd ρ bb]; cases bb <;> rfl) hwo hwi _
    (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf (ptAt PG (someL σ') Pt (List.ofFn t))
      (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _) (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc
      hub false false (AR (ρ.letter (.odd bb)) r₀) b c 0 0 hm hm' ho hi i r r' (hFR i r r'))
    (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf (ptAt PG (someL σ') Pt (List.ofFn t))
      (ptAt PG (someL σ') Pgt (List.ofFn t)) (hPlz _) (hPglz _) (hcPz _) (hcPgz _) (Fam (List.ofFn t)) sec hsec Btc
      hub true true (AR (ρ.letter (.odd bb)) r₀) b c 0 0 hm hm' ho hi i r r' (hFC i r r'))
    1 1 (fun _ => RV t r₀) (fun _ => RV t r₀) (fun _ => (b, c)) (fun _ => (b, c))
    (fun o i h => hQ.reader_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (sec := sec) (hub := hub) (Btc := Btc) (Pgt := Pgt) (Fam := Fam) (hFr := hFr) _ hRdS
        r₀ t b c o i h)

variable (trX : Bool → J₀ → Fin d → Gq)

include hPt hsec hgrPt hΨ hFr hPlz hPglz hcPz hcPgz in
/-- **The letters of the reader of `A` at the cut are read off from the sector-blind matrix part of the family at the
tags** (the hypothesis `hread` of `qM₀TableK_reader_zero`, with the letters of `qKeyFrRL_reader`): its nonzero entries
lie in the sets of the port of its tag, where the condition of the reader holds and the matrix part is keyed. -/
theorem readerA_hread_cut (r₀ : TagRefs) (h : AR (ρ.letter .even) r₀ ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ (WIR (ρ.letter .even))) (q : Path J₀ (WR (ρ.letter .even)))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR (ρ.letter .even) r₀) p = some q)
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
    ReadOff κ (ReaderCond crd (keyReaderTr ρ tagTr trX (ρ.letter .even) (RV t r₀) (p 0)) (sOf ρ (ρ.letter .even)))
      (readerPos crd (sOf ρ (ρ.letter .even)))
      (fun j => (fun j' : Fin 4 => if hj : j'.val < sOf ρ (ρ.letter .even) then keyLetters κ
          (readerPos crd (sOf ρ (ρ.letter .even))) (readerCarrier ρ (ρ.letter .even))
          (fun o i => (KBc).reader (ρ.letter .even) (RV t r₀) (p 0) o i) (fun o => STRf _ o) (fun i => STRf _ i)
          ⟨j'.val, hj⟩ else 0) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
      (fun o i => blindM (LFt t) Btc TWc (AR (ρ.letter .even) r₀) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have e := blindM_LF_cfg ρ roleOf PG σ' Pt Pgt Fam LKG hΨ Btc TWc t _ h (p 0) (p (Fin.last _))
  have hg : keyReaderTr ρ tagTr trX (ρ.letter .even) (RV t r₀) (p 0) = tagTr (RV t r₀) := by
    unfold keyReaderTr
    rw [letterOf_letter]
  refine hread_reader (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Φ := PG) (σ' := σ') (Pt := Pt)
    (Pg := Pgt) (Fam := Fam) (live := LKG) (Bt := fun _ => Btc) (τOf := fun _ => TWc) (hΨ := hΨ) (hFr := hFr)
    (Btz := Btz) (τz := τz) (κ := κ) (crd := crd) (str := STRf) (swapU := swapU) (blockU := blockU)
    (lineIdx := lineIdx) (trX := trX) (ρ.letter .even) (isSortT_even ρ) r₀ h t p q hlaw hBt hτ
    (fun o i hne => ?_) ?_ (fun o i => blindM_mem_range κ hbb hcov _ _ _ o i)
  · rw [hg]
    rw [e] at hne
    obtain ⟨ho, hi⟩ := hQ.reader_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (sec := sec) (hub := hub) (Btc := Btc) (Pgt := Pgt) (Fam := Fam) (hFr := hFr) _ hRdS
        r₀ t _ _ o i hne
    exact hQ.readerA_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tagTr hgrPt
      _ _ o i ho hi
  · rw [e]
    exact hQ.readerA_hkey_cfg (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (roleOf := roleOf) (sec := sec)
      (hsec := hsec) (Btc := Btc) (hub := hub) (Pgt := Pgt) (Fam := Fam) (hPlz := hPlz) (hPglz := hPglz)
      (hcPz := hcPz) (hcPgz := hcPgz) (hFr := hFr) hRdS r₀ t _ _ hF

include hPt hsec hgrXL hshiftX hΨ hFr hPlz hPglz hcPz hcPgz hblkX in
/-- **The letters of the reader of a typed `X` at the cut are read off from the sector-blind matrix part of the family
at the tags** (the hypothesis `hread` of `qM₀TableK_reader`, with the letters of `qKeyFrRL_reader`), the transition of
its reader being the transition of the frame of `X` from the label by the tag (`htrX`). -/
theorem readerX_hread_cut (bb : Bool) (htrX : ∀ l v, trX bb l v = trXL bb l (tagTr v • l)) (r₀ : TagRefs)
    (h : AR (ρ.letter (.odd bb)) r₀ ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ (WIR (ρ.letter (.odd bb)))) (q : Path J₀ (WR (ρ.letter (.odd bb))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR (ρ.letter (.odd bb)) r₀) p =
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
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (ReaderCond crd (keyReaderTr ρ tagTr trX (ρ.letter (.odd bb)) (RV t r₀) (p 0))
        (sOf ρ (ρ.letter (.odd bb))))
      (readerPos crd (sOf ρ (ρ.letter (.odd bb))))
      (fun j => (fun j' : Fin 4 => if hj : j'.val < sOf ρ (ρ.letter (.odd bb)) then keyLetters κ
          (readerPos crd (sOf ρ (ρ.letter (.odd bb)))) (readerCarrier ρ (ρ.letter (.odd bb)))
          (fun o i => (KBc).reader (ρ.letter (.odd bb)) (RV t r₀) (p 0) o i) (fun o => STRf _ o)
          (fun i => STRf _ i) ⟨j'.val, hj⟩ else 0) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
      (fun o i => blindM (LFt t) Btc TWc (AR (ρ.letter (.odd bb)) r₀) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) := by
  have e := blindM_LF_cfg ρ roleOf PG σ' Pt Pgt Fam LKG hΨ Btc TWc t _ h (p 0) (p (Fin.last _))
  have hg : keyReaderTr ρ tagTr trX (ρ.letter (.odd bb)) (RV t r₀) (p 0) =
      trXL bb (p 0, p (Fin.last _)).1 (tagTr (RV t r₀) • (p 0, p (Fin.last _)).1) := by
    unfold keyReaderTr
    rw [letterOf_letter]
    exact htrX _ _
  refine hread_reader (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Φ := PG) (σ' := σ') (Pt := Pt)
    (Pg := Pgt) (Fam := Fam) (live := LKG) (Bt := fun _ => Btc) (τOf := fun _ => TWc) (hΨ := hΨ) (hFr := hFr)
    (Btz := Btz) (τz := τz) (κ := κ) (crd := crd) (str := STRf) (swapU := swapU) (blockU := blockU)
    (lineIdx := lineIdx) (trX := trX) (ρ.letter (.odd bb)) (isSortT_odd ρ bb) r₀ h t p q hlaw hBt hτ
    (fun o i hne => ?_) ?_ (fun o i => blindM_mem_range κ hbb hcov _ _ _ o i)
  · rw [hg]
    rw [e] at hne
    obtain ⟨ho, hi⟩ := hQ.reader_cfg_ports_cut (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
      (roleOf := roleOf) (sec := sec) (hub := hub) (Btc := Btc) (Pgt := Pgt) (Fam := Fam) (hFr := hFr) _ hRdS
        r₀ t _ _ o i hne
    exact hQ.readerX_pat_cut (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tagTr := tagTr) (trXL := trXL) (hgrXL := hgrXL)
      (hshiftX := hshiftX) bb _ _ o i ho hi
  · rw [e]
    exact hQ.readerX_hkey_cfg (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (tg := tg) (hPt := hPt) (blkXv := blkXv)
        (hblkX := hblkX) (roleOf := roleOf) (sec := sec)
      (hsec := hsec) (Btc := Btc) (hub := hub) (Pgt := Pgt) (Fam := Fam) (hPlz := hPlz) (hPglz := hPglz)
      (hcPz := hcPz) (hcPgz := hcPgz) (hFr := hFr) bb hRdS r₀ t _ _ hFR hFC

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
