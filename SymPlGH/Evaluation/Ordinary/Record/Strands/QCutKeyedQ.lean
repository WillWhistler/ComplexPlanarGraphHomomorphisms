module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutPortsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The keyed matrix parts of the roles of type Q at the cut

See Lemma 17.27.

At the cut the matrix parts carry the row and the column slots of a coherent matrix-unit gauge of type Q, which keep
the strands off their own (`slotKeeps₀_rowA`, …), fix their strands on the sets of matrix parts of the ports
(`idxStrand₀_rowA_port`, …), on which the tuples fix the matrix parts (`tupInj₀_port`). So a matrix of matrix parts of
a role carrying the units of the slots as its routing prescribes, with its nonzero entries in the sets of the ports, is
keyed with the strand lists of its matrix parts (`copy_keyed_cut`, …): the hypotheses `hkey` of the letters read off
the roles. The tuples of the lines vanish and their grades are fixed at a pair of labels (`lineTup₀_zero`,
`grLine_port`), and the descended row and column slots stay independent (`IdxShift.descend_indep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace IdxShift

variable {O M Blk : Type} {B μ : ℕ} {S S' : IdxShift O Blk B} {L : O → Prop} {e : {o // L o} ≃ M × Fin μ}
  {hL : ∀ o, L o ↔ S.live o = true} {hL' : ∀ o, L o ↔ S'.live o = true}

/-- **Slots descending to the matrix parts stay independent** when they are independent on the coordinates. -/
theorem descend_indep (hD : Descends S L e hL) (hD' : Descends S' L e hL') (β₀ : Fin μ) (h : Indep S S') :
    Indep (descend hD β₀) (descend hD' β₀) where
  live_set _ _ := rfl
  live_set' _ _ := rfl
  blk_set m r := by
    obtain ⟨t, rfl⟩ : ∃ t, (e t).1 = m := ⟨e.symm (m, β₀), by rw [Equiv.apply_symm_apply]⟩
    rw [descend_set hD' β₀ t r, descend_blk hD β₀, descend_blk hD β₀]
    exact h.blk_set t.1 r
  idx_set m r := by
    obtain ⟨t, rfl⟩ : ∃ t, (e t).1 = m := ⟨e.symm (m, β₀), by rw [Equiv.apply_symm_apply]⟩
    rw [descend_set hD' β₀ t r, descend_idx hD β₀, descend_idx hD β₀]
    exact h.idx_set t.1 r
  blk_set' m r := by
    obtain ⟨t, rfl⟩ : ∃ t, (e t).1 = m := ⟨e.symm (m, β₀), by rw [Equiv.apply_symm_apply]⟩
    rw [descend_set hD β₀ t r, descend_blk hD' β₀, descend_blk hD' β₀]
    exact h.blk_set' t.1 r
  idx_set' m r := by
    obtain ⟨t, rfl⟩ : ∃ t, (e t).1 = m := ⟨e.symm (m, β₀), by rw [Equiv.apply_symm_apply]⟩
    rw [descend_set hD β₀ t r, descend_idx hD' β₀, descend_idx hD' β₀]
    exact h.idx_set' t.1 r
  comm m r r' := by
    obtain ⟨t, rfl⟩ : ∃ t, (e t).1 = m := ⟨e.symm (m, β₀), by rw [Equiv.apply_symm_apply]⟩
    rw [descend_set hD' β₀ t r', descend_set hD β₀ _ r, descend_set hD β₀ t r, descend_set hD' β₀ _ r']
    exact congrArg (fun u => (e u).1) (Subtype.ext (h.comm t.1 r r'))

end IdxShift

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
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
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

open scoped Notation.SR_SC_etc Notation.QPS Notation.STR

set_option hygiene false in
local notation "UX" bb:max kk:max => hQ.unitConst₀_X ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX
  hdet
  bb ⟨kk, by rw [sOf_odd]; split <;> omega⟩
  (by cases b <;> simp) (by cases b <;> simp) (by cases b <;> simp [multIdx])

open scoped Notation.INDQ

include hline in
/-- **The grades are fixed on the sets of the ports of a line**: a line has one coordinate at a pair of labels. -/
theorem grLine_port (ℓ : LineLetter N) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t t' : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
    (ht : PortSet ρ PG σ' Pt len vs Ls m _ t) (ht' : PortSet ρ PG σ' Pt len vs Ls m _ t') :
    grT PG (someL σ') gr _ t = grT PG (someL σ') gr _ t' := by
  have hl := ht.2.2.trans ht'.2.2.symm
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  rw [coordLabels_totEquiv, coordLabels_totEquiv] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  rw [@Subsingleton.elim _ (hline ℓ l l') i i']

open Classical in
/-- **The index tuples of the matrix parts of a line vanish.** -/
theorem lineTup₀_zero (ℓ : LineLetter N) (t : Fin ((QC).dim₀ (ρ.letter (CompiledLetter.ofLine ℓ))))
    (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))) : (QT).tup₀ _ t j = 0 := by
  have h1 := congrFun ((QT).htup _ (((QC).sp _).symm (t, ⟨0, (QT).hμpos _⟩))) j
  have h3 : (QT).tup₀ _ t j = (finProdFinEquiv.symm ((QT).tupF _
      (liveEmb (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ') _ (((QC).sp _).symm (t, ⟨0, (QT).hμpos _⟩))) j)).1 := by
    rw [h1, Equiv.symm_apply_apply]
    exact congrArg (fun m => (QT).tup₀ _ m j)
      (congrArg Prod.fst (Equiv.apply_symm_apply ((QC).sp _) (t, ⟨0, (QT).hμpos _⟩))).symm
  have h2 := hQ.qTuples_tupF_fst ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet _
    (liveEmb K₀ LK _ (((QC).sp _).symm (t, ⟨0, (QT).hμpos _⟩))) j
  refine h3.trans (h2.trans ?_)
  exact cutM_lineTup ρ P GG σ' _ _ _ _ _ _ _ _ _ _ _ ℓ _ j

include hPt in
/-- **The matrix part of a copy at the cut is keyed at its row letter** when it carries the units of the slots as a
copy does (`hC`, `hU`, from `cfgBlind_comm`, `cfgBlind_out`) and its nonzero entries lie in the sets of the ports
(`hnz`, from `blindM_guard_ports`). -/
theorem copy_keyed_cut (h : ActsT ρ (ρ.letter .even)) {wo wi : List (Fin T.letters)}
    (hwo : wo = [ρ.letter .even, ρ.letter .even]) (hwi : wi = [ρ.letter .even])
    (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps (ActsT ρ) SC i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SC i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SC i r' r)) * M =
      posOp wo (PosFam.single 1 (letterOps (ActsT ρ) SR i r r')) * M)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (· = 0) (copyPos crd) (fun o i => M o i) (STR wo) (STR wi) :=
  copy_keyedQL (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀) (Srow := SR)
    (Scol := SC) (hμ := (QT).hμpos) (ρ.letter .even) h (sOf_even ρ) hwo hwi M hC hU _ _ hnz
    (hQ.slotKeeps₀_rowA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet h)
    (hQ.slotKeeps₀_colA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet h)
    (fun m => hQ.idxStrand₀_rowA_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt h tg hPt
      lo vo Lo m)
    (fun m => ⟨hQ.idxStrand₀_colA_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt h tg hPt
      lo vo Lo m, hQ.idxStrand₀_colA_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt h tg
      hPt li vi Li m⟩)
    (fun m => ⟨hQ.tupInj₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt _ lo vo Lo m
      (hQ.grA_port (gr := gr) (hgrA := hgrA) (Pt := Pt) (tg := tg) (hPt := hPt) (len := lo) (vs := vo) (Ls := Lo)
        (m := m)),
      hQ.tupInj₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt _ li vi Li m
      (hQ.grA_port (gr := gr) (hgrA := hgrA) (Pt := Pt) (tg := tg) (hPt := hPt) (len := li) (vs := vi) (Ls := Li)
        (m := m))⟩)

include hPt hblkX in
/-- **The matrix part of a split at the cut is keyed at the letter of its multiplicity strands.** -/
theorem split_keyed_cut (b : Bool) (hX : ActsT ρ (ρ.letter (.odd b))) (hA : ActsT ρ (ρ.letter .even))
    {wo wi : List (Fin T.letters)} (hwo : wo = [ρ.letter (.odd b), ρ.letter .even]) (hwi : wi = [ρ.letter (.odd b)])
    (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SR i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SR i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps (ActsT ρ) SC i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SC i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SC i r' r)) * M =
      posOp wo (PosFam.single 1 (letterOps (ActsT ρ) SR i r r')) * M)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (· = if b then 2 else 1) (splitPos crd) (fun o i => M o i) (STR wo) (STR wi) :=
  split_keyedQL (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀) (Srow := SR)
    (Scol := SC) (hμ := (QT).hμpos) b _ _ hX hA (sOf_odd ρ b) (sOf_even ρ) hwo hwi M hR hC hU _ _ hnz
    (KRX b hX) (KCX b hX) (KRA hA) (KCA hA) (UX b (if b then 1 else 2))
    (fun m => ⟨SRX b hX lo vo Lo m, SRX b hX li vi Li m⟩) (fun m => ⟨SCX b hX lo vo Lo m, SCX b hX li vi Li m⟩)
    (fun m => SRA hA lo vo Lo m) (fun m => SCA hA lo vo Lo m)
    (fun m => ⟨TIX b lo vo Lo m, TIX b li vi Li m⟩) (fun m => TIA lo vo Lo m)

include hPt hblkX in
/-- **The matrix part of a cup at the cut is keyed at the letter of its multiplicity strands.** -/
theorem cup_keyed_cut (b : Bool) (hX : ActsT ρ (ρ.letter (.odd b))) (hY : ActsT ρ (ρ.letter (.odd (!b))))
    (hA : ActsT ρ (ρ.letter .even)) {wo wi : List (Fin T.letters)}
    (hwo : wo = [ρ.letter (.odd b), ρ.letter (.odd (!b))]) (hwi : wi = [ρ.letter .even])
    (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SR i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SR i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps (ActsT ρ) SC i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SC i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SC i r' r)) * M =
      posOp wo (PosFam.single 1 (letterOps (ActsT ρ) SR i r r')) * M)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (· = if b then 3 else 2) (cupPos crd) (fun o i => M o i) (STR wo) (STR wi) :=
  cup_keyedQL (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀) (Srow := SR)
    (Scol := SC) (hμ := (QT).hμpos) b _ _ _ hX hY hA (sOf_odd ρ b) (sOf_odd ρ (!b)) (sOf_even ρ) hwo hwi M hR hC hU _ _
      hnz
    (KRX b hX) (KCX b hX) (KRX (!b) hY) (KCX (!b) hY) (KRA hA) (KCA hA) (UX b (if b then 1 else 2))
    (UX (!b) (if b then 2 else 1))
    (fun m => SRX b hX lo vo Lo m) (fun m => SCX b hX lo vo Lo m) (fun m => SRX (!b) hY lo vo Lo m)
    (fun m => SCX (!b) hY lo vo Lo m) (fun m => SRA hA li vi Li m) (fun m => SCA hA li vi Li m)
    (fun m => TIX b lo vo Lo m) (fun m => TIX (!b) lo vo Lo m) (fun m => TIA li vi Li m)

include hPt hblkX in
/-- **The matrix part of a cap at the cut is keyed at the letter of its multiplicity strands.** -/
theorem cap_keyed_cut (b : Bool) (hX : ActsT ρ (ρ.letter (.odd b))) (hY : ActsT ρ (ρ.letter (.odd (!b))))
    {wo wi : List (Fin T.letters)} (hwo : wo = []) (hwi : wi = [ρ.letter (.odd b), ρ.letter (.odd (!b))])
    (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hP0 : ∀ i r r', M * posOp wi (PosFam.single 1
      (letterOps (ActsT ρ) SR i r r')) =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SC i r' r)))
    (hP3 : ∀ i r r', M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SR i r r')) =
      M * posOp wi (PosFam.single 1 (letterOps (ActsT ρ) SC i r' r)))
    (li : ℕ) (vi : ℕ → Fin d) (Li : ℕ → J₀ × J₀) (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (· = if b then 1 else 2) (capPos crd) (fun o i => M o i) (STR wo) (STR wi) :=
  cap_keyedQL (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀) (Srow := SR)
    (Scol := SC) (hμ := (QT).hμpos) b _ _ hX hY (sOf_odd ρ b) (sOf_odd ρ (!b)) hwo hwi M hP0 hP3 _ hnz
    (KRX b hX) (KCX b hX) (KRX (!b) hY) (KCX (!b) hY) (UX b (if b then 1 else 2)) (UX (!b) (if b then 2 else 1))
    (fun m => SRX b hX li vi Li m) (fun m => SCX b hX li vi Li m) (fun m => SRX (!b) hY li vi Li m)
    (fun m => SCX (!b) hY li vi Li m) (fun m => TIX b li vi Li m) (fun m => TIX (!b) li vi Li m)

include hPt in
/-- **The matrix part of a reader of `A` at the cut is keyed at its carrier.** -/
theorem readerA_keyed_cut (hA : ActsT ρ (ρ.letter .even)) (c : Fin (sOf ρ (ρ.letter .even))) (hc : c.val = 0)
    {wo wi : List (Fin T.letters)} (hwo : wo = [ρ.letter .even]) (hwi : wi = [ρ.letter .even])
    (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SC i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SC i r r')))
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (· = c) (readerPos crd (sOf ρ (ρ.letter .even))) (fun o i => M o i) (STR wo) (STR wi) :=
  readerA_keyedQL (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀)
    (Scol := SC) (hμ := (QT).hμpos) _ hA (sOf_even ρ) c hc hwo hwi M hC _ _ hnz (KCA hA)
    (fun m => ⟨SCA hA lo vo Lo m, SCA hA li vi Li m⟩) (fun m => ⟨TIA lo vo Lo m, TIA li vi Li m⟩)

include hPt hblkX in
/-- **The matrix part of a reader of a typed `X` at the cut is keyed at its carrier.** -/
theorem readerX_keyed_cut (b : Bool) (hX : ActsT ρ (ρ.letter (.odd b))) (c : Fin (sOf ρ (ρ.letter (.odd b))))
    (hc : c.val = if b then 2 else 1) {wo wi : List (Fin T.letters)} (hwo : wo = [ρ.letter (.odd b)])
    (hwi : wi = [ρ.letter (.odd b)]) (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SR i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SR i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps (ActsT ρ) SC i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps (ActsT ρ) SC i r r')))
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (· = c) (readerPos crd (sOf ρ (ρ.letter (.odd b)))) (fun o i => M o i) (STR wo) (STR wi) :=
  readerX_keyedQL (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀) (Srow := SR)
    (Scol := SC) (hμ := (QT).hμpos) b _ hX (sOf_odd ρ b) c hc hwo hwi M hR hC _ _ hnz (KRX b hX) (KCX b hX)
    (UX b (if b then 1 else 2)) (fun m => ⟨SRX b hX lo vo Lo m, SRX b hX li vi Li m⟩)
    (fun m => ⟨SCX b hX lo vo Lo m, SCX b hX li vi Li m⟩) (fun m => ⟨TIX b lo vo Lo m, TIX b li vi Li m⟩)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
