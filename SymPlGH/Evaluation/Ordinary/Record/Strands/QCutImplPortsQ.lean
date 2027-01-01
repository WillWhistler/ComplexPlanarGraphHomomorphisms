module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutKeyedQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QImplKeysLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedImpl
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The keyed matrix parts of the gates through implementers at the cut, type Q

See Lemma 17.27.

The sets of matrix parts of the ports at the cut are closed under the moves of the slots of the matrix parts when the
units of the slots commute with the projectors of the tags (`qPort_slot_set`); on them the blocks of the slots are those
of the tag (`qPort_blk`: on `A` the blocks of the tag, on a typed `X` the blocks of the projector of the tag), and the
row and column strands are the indices of the slots beside the labels of the port, and on `A` the tag
(`qPort_tupX_row`, `qPort_tupX_col`, `qPort_tupA_row`, `qPort_tupA_col`). So a matrix of matrix parts of an edge, a
line exchange, a field insertion, an odd field and an odd leaf carrying the units of the slots through the
implementers of its gate, with its nonzero entries in the sets of the ports, is keyed at the keys of the implementers
with rank one off its carrier (`edge_keyed_cut_impl`, …).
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


/-! ## Representatives of the matrix parts of the ports -/

/-- **A matrix part in the set of matrix parts of the ports has a live coordinate in the set of the ports.** -/
theorem qPort_rep (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (x : Fin T.letters)
    (t₀ : Fin ((QC).dim₀ x)) (ht : QPS len vs Ls m x t₀) :
    ∃ u : {o // LK x o}, PortSet ρ PG σ' Pt len vs Ls m x u.1 ∧ (liveSplit K₀ LK (QC) x u).1 = t₀ := by
  obtain ⟨b, hb⟩ := ht
  refine ⟨liveEnum K₀ LK x (((QC).sp x).symm (t₀, b)), hb, ?_⟩
  rw [liveSplit_enum, Equiv.apply_symm_apply]

/-- **The matrix part of a live coordinate in the set of the ports lies in the set of matrix parts of the ports.** -/
theorem qPort_of_live (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (x : Fin T.letters)
    (u : {o // LK x o}) (hu : PortSet ρ PG σ' Pt len vs Ls m x u.1) :
    QPS len vs Ls m x (liveSplit K₀ LK (QC) x u).1 := by
  have e : liveEnum K₀ LK x (((QC).sp x).symm (liveSplit K₀ LK (QC) x u)) = u := by
    simp only [liveSplit, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have h2 : PortSet ρ PG σ' Pt len vs Ls m x (liveEnum K₀ LK x (((QC).sp x).symm (liveSplit K₀ LK (QC) x u))).1 := by
    rw [e]
    exact hu
  exact ⟨(liveSplit K₀ LK (QC) x u).2, h2⟩

/-- **The sets of the ports are closed under the moves of the slots at the cut** when the units of the slots commute
with the projectors of the tags. -/
theorem portSet_slot_set (bb : Bool) (x : Fin T.letters) (h : ActsT ρ x)
    (hc : ∀ i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (t : Fin (pdim PG (someL σ') x)) (r : Fin B)
    (ht : PortSet ρ PG σ' Pt len vs Ls m x t) :
    PortSet ρ PG σ' Pt len vs Ls m x ((hQ.cutSlotQ hσ bb x h).set t r) := by
  refine ⟨ht.1, fun hs => inSupp_set (hQ.cutSlotQ hσ bb x h) _ (fun i p q => ?_) (ht.2.1 hs) r, ?_⟩
  · have e := hc i p q (vs m)
    simp only [letterOps, h, ↓reduceDIte] at e
    exact e
  · cases bb
    · exact (congrArg Prod.fst (cutRow_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq
        (hQ.hinj_xq hσ) x h t r)).trans ht.2.2
    · exact (congrArg Prod.fst (cutCol_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq
        (hQ.hinj_xq hσ) x h t r)).trans ht.2.2

/-- **The sets of matrix parts of the ports are closed under the moves of the slots of the matrix parts** when the
units of the slots commute with the projectors of the tags. -/
theorem qPort_slot_set (bb : Bool) (x : Fin T.letters) (h : ActsT ρ x)
    (hc : ∀ i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (t₀ : Fin ((QC).dim₀ x)) (r : Fin B)
    (ht : QPS len vs Ls m x t₀) : QPS len vs Ls m x ((hQ.slotQ hσ hlA2 hlX2 bb x h).set t₀ r) := by
  obtain ⟨u, hu, rfl⟩ := hQ.qPort_rep (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    len vs Ls m x t₀ ht
  have hu' := hQ.portSet_slot_set (ρ := ρ) (σ' := σ') (hσ := hσ) (Pt := Pt) bb x h hc len vs Ls m u.1 r hu
  cases bb
  · have e := IdxShift.descend_set (hQ.descends_row hσ hlA2 hlX2 x h) (hQ.bit₀ hσ hlA2 hlX2 x) u r
    rw [show (hQ.slotQ hσ hlA2 hlX2 false x h).set (liveSplit K₀ LK (QC) x u).1 r = _ from e]
    exact hQ.qPort_of_live (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt) len vs Ls m x _ hu'
  · have e := IdxShift.descend_set (hQ.descends_col hσ hlA2 hlX2 x h) (hQ.bit₀ hσ hlA2 hlX2 x) u r
    rw [show (hQ.slotQ hσ hlA2 hlX2 true x h).set (liveSplit K₀ LK (QC) x u).1 r = _ from e]
    exact hQ.qPort_of_live (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt) len vs Ls m x _ hu'

/-- **The blocks of the slots of the matrix parts on the sets of matrix parts of the ports** are those of the ports. -/
theorem qPort_blk (bb : Bool) (x : Fin T.letters) (h : ActsT ρ x) (β : Blk × Blk) (len : ℕ) (vs : ℕ → Fin d)
    (Ls : ℕ → J₀ × J₀) (m : ℕ) (hβ : ∀ t, PortSet ρ PG σ' Pt len vs Ls m x t → (CoreOf x t).2.2.1 = β)
    (t₀ : Fin ((QC).dim₀ x)) (ht : QPS len vs Ls m x t₀) :
    (hQ.slotQ hσ hlA2 hlX2 bb x h).blk t₀ = cond bb β.2 β.1 := by
  obtain ⟨u, hu, rfl⟩ := hQ.qPort_rep (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    len vs Ls m x t₀ ht
  cases bb
  · exact (IdxShift.descend_blk (hQ.descends_row hσ hlA2 hlX2 x h) (hQ.bit₀ hσ hlA2 hlX2 x) u).trans
      (congrArg Prod.fst (hβ u.1 hu))
  · exact (IdxShift.descend_blk (hQ.descends_col hσ hlA2 hlX2 x h) (hQ.bit₀ hσ hlA2 hlX2 x) u).trans
      (congrArg Prod.snd (hβ u.1 hu))

include hPt in
/-- **The blocks of `A` on the sets of the ports are the blocks of the tag of the port.** -/
theorem portSet_blk_A (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t : Fin (pdim PG (someL σ') (ρ.letter .even))) (ht : PortSet ρ PG σ' Pt len vs Ls m _ t) :
    (CoreOf _ t).2.2.1 = blkOf (tg (vs m)) := by
  have e := hPt _ _ (ht.2.1 (isSortT_even ρ))
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  unfold coreT at e ⊢
  rw [Equiv.symm_apply_apply] at e ⊢
  simp only [mergeAX_A, Option.map_some, Option.some.injEq] at e ⊢
  rw [e]

include hPt in
/-- **The tag of the tuples of `A` on the sets of the ports is the tag of the port.** -/
theorem portSet_famA (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t : Fin (pdim PG (someL σ') (ρ.letter .even))) (ht : PortSet ρ PG σ' Pt len vs Ls m _ t) :
    (coreT P GG σ' (Gy := fun _ => G') (cutFam ρ σ' famA fun _ _ _ _ => g₀)
      (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
      (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) _ t).2.1 = tg (vs m) := by
  have e := hPt _ _ (ht.2.1 (isSortT_even ρ))
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  unfold coreT at e ⊢
  rw [Equiv.symm_apply_apply] at e ⊢
  simp only [mergeAX_A, Option.map_some, Option.some.injEq] at e
  simp only [cutFam_A]
  exact e

/-- **The index tuple of a matrix part of the ports is the tuple of a live coordinate of the port.** -/
theorem qPort_tup (x : Fin T.letters) (u : {o // LK x o}) (j : Fin (sOf ρ x)) :
    (QT).tup₀ x (liveSplit K₀ LK (QC) x u).1 j = TupQ x u.1 j :=
  (congrFun ((QT).tupF_fst_live x u) j).symm.trans
    (hQ.qTuples_tupF_fst ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet x u.1 j)

include hσ in
/-- **The blocks of the tuples of a typed `X` are the blocks of its core.** -/
theorem tupBlk_X (b : Bool) (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))) :
    (coreT P GG σ' (Gy := fun _ => G') (cutFam ρ σ' famA fun _ _ _ _ => g₀)
      (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
      (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) _ t).2.2.1 = (CoreOf _ t).2.2.1 := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  unfold coreT
  rw [Equiv.symm_apply_apply]
  simp only [mergeAX_X ρ σ' _ _ _ hσ]

include hblkX in
/-- **The row strand of a typed `X` on the sets of matrix parts of the ports** is the index of the row slot beside
the left label and the row block of the port. -/
theorem qPort_tupX_row (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d)
    (Ls : ℕ → J₀ × J₀) (m : ℕ) (t₀ : Fin ((QC).dim₀ (ρ.letter (.odd b)))) (ht : QPS len vs Ls m _ t₀) :
    (QT).tup₀ _ t₀ ⟨0, by rw [sOf_odd]; norm_num⟩ =
      qEncE σ' P G' Blk B K ((Ls m).1, (blkXv b (vs m)).1, (SR _ h).idx t₀) := by
  obtain ⟨u, hu, rfl⟩ := hQ.qPort_rep (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    len vs Ls m _ t₀ ht
  rw [hQ.qPort_tup (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) _ u,
    tupT_cutX_row ρ P GG σ' (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K)
      (mergeAX ρ σ' rowA rowX 0) (mergeAX ρ σ' colA colX 0)
      (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
      (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest)
      (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K) (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b u.1 _ rfl]
  have e := IdxShift.descend_idx (hQ.descends_row hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) u
  rw [show (SR _ h).idx (liveSplit K₀ LK (QC) _ u).1 = _ from e]
  have hb := (hQ.tupBlk_X (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) b u.1).trans (hblkX b (vs
    m) u.1 (hu.2.1 (isSortT_odd ρ b)))
  rw [congrArg Prod.fst hb]
  exact congrArg (fun l => qEncE σ' P G' Blk B K (l, _, _)) (congrArg Prod.fst hu.2.2)

include hblkX in
/-- **The column strand of a typed `X` on the sets of matrix parts of the ports** is the index of the column slot
beside the right label and the column block of the port. -/
theorem qPort_tupX_col (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d)
    (Ls : ℕ → J₀ × J₀) (m : ℕ) (t₀ : Fin ((QC).dim₀ (ρ.letter (.odd b)))) (ht : QPS len vs Ls m _ t₀) :
    (QT).tup₀ _ t₀ ⟨3, by rw [sOf_odd]; norm_num⟩ =
      qEncE σ' P G' Blk B K ((Ls m).2, (blkXv b (vs m)).2, (SC _ h).idx t₀) := by
  obtain ⟨u, hu, rfl⟩ := hQ.qPort_rep (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    len vs Ls m _ t₀ ht
  rw [hQ.qPort_tup (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
      (hgrX := hgrX) (hdet := hdet) _ u,
    tupT_cutX_col ρ P GG σ' (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K)
      (mergeAX ρ σ' rowA rowX 0) (mergeAX ρ σ' colA colX 0)
      (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
      (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest)
      (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K) (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b u.1 _ rfl]
  have e := IdxShift.descend_idx (hQ.descends_col hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) u
  rw [show (SC _ h).idx (liveSplit K₀ LK (QC) _ u).1 = _ from e]
  have hb := (hQ.tupBlk_X (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) b u.1).trans (hblkX b (vs
    m) u.1 (hu.2.1 (isSortT_odd ρ b)))
  rw [congrArg Prod.snd hb]
  exact congrArg (fun l => qEncE σ' P G' Blk B K (l, _, _)) (congrArg Prod.snd hu.2.2)

include hPt in
/-- **The first strand of `A` on the sets of matrix parts of the ports** is the index of the row slot beside the left
label and the tag of the port. -/
theorem qPort_tupA_row (h : ActsT ρ (ρ.letter .even)) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t₀ : Fin ((QC).dim₀ (ρ.letter .even))) (ht : QPS len vs Ls m _ t₀) :
    (QT).tup₀ _ t₀ ⟨0, by rw [sOf_even]; norm_num⟩ =
      qEncA σ' P G' Blk B K (ρ.letter .even) ((Ls m).1, tg (vs m), (SR _ h).idx t₀) := by
  obtain ⟨u, hu, rfl⟩ := hQ.qPort_rep (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    len vs Ls m _ t₀ ht
  rw [hQ.qPort_tup (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA) (hgrX := hgrX)
      (hdet := hdet) _ u,
    tupT_cutA_zero ρ P GG σ' (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K)
      (mergeAX ρ σ' rowA rowX 0) (mergeAX ρ σ' colA colX 0)
      (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
      (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest)
      (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K) (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) u.1 _ rfl,
    hQ.portSet_famA (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (Pt := Pt) (tg := tg) (hPt := hPt)
      len vs Ls m u.1 hu]
  have e := IdxShift.descend_idx (hQ.descends_row hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) u
  rw [show (SR _ h).idx (liveSplit K₀ LK (QC) _ u).1 = _ from e]
  exact congrArg (fun l => qEncA σ' P G' Blk B K (ρ.letter .even) (l, _, _)) (congrArg Prod.fst hu.2.2)

include hPt in
/-- **The second strand of `A` on the sets of matrix parts of the ports** is the index of the column slot beside the
right label and the partner of the tag of the port. -/
theorem qPort_tupA_col (h : ActsT ρ (ρ.letter .even)) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t₀ : Fin ((QC).dim₀ (ρ.letter .even))) (ht : QPS len vs Ls m _ t₀) :
    (QT).tup₀ _ t₀ ⟨1, by rw [sOf_even]; norm_num⟩ =
      qEncA σ' P G' Blk B K (ρ.letter .even) ((Ls m).2, ιg (tg (vs m)), (SC _ h).idx t₀) := by
  obtain ⟨u, hu, rfl⟩ := hQ.qPort_rep (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt)
    len vs Ls m _ t₀ ht
  rw [hQ.qPort_tup (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
      (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA) (hgrX := hgrX)
      (hdet := hdet) _ u,
    tupT_cutA_one ρ P GG σ' (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K)
      (mergeAX ρ σ' rowA rowX 0) (mergeAX ρ σ' colA colX 0)
      (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
      (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest)
      (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K) (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) u.1 _
      (by norm_num),
    hQ.portSet_famA (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (Pt := Pt) (tg := tg) (hPt := hPt)
      len vs Ls m u.1 hu, cutIota_A]
  have e := IdxShift.descend_idx (hQ.descends_col hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) u
  rw [show (SC _ h).idx (liveSplit K₀ LK (QC) _ u).1 = _ from e]
  exact congrArg (fun l => qEncA σ' P G' Blk B K (ρ.letter .even) (l, _, _)) (congrArg Prod.snd hu.2.2)

/-- The type Q encoding at a label and block is injective in the index. -/
theorem qEncE_label_injective (l : J₀) (k : Blk) :
    Function.Injective fun r : Fin B => qEncE σ' P G' Blk B K (l, k, r) :=
  fun _ _ h => (Prod.mk.inj (Prod.mk.inj ((qEncE σ' P G' Blk B K).injective h)).2).2

/-- The type Q encoding at a label and grade is injective in the index. -/
theorem qEncA_label_injective (l : J₀) (g : G') :
    Function.Injective fun r : Fin B => qEncA σ' P G' Blk B K (ρ.letter .even) (l, g, r) :=
  fun _ _ h => (Prod.mk.inj (Prod.mk.inj ((qEncA σ' P G' Blk B K (ρ.letter .even)).injective h)).2).2

/-! ## The keyed matrix parts of the gates through implementers at the cut -/

set_option hygiene false in
local notation "QSET" bb:max h:max l:max v:max L:max m:max =>
  fun t r ht => hQ.qPort_slot_set (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt) bb _ h
    (hcPt bb _) l v L m t r ht

set_option hygiene false in
local notation "QBX" bb:max b:max h:max l:max v:max L:max m:max =>
  fun t ht => hQ.qPort_blk (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt) bb _ h
    (blkXv b (v m)) l v L m (fun t' ht' => hblkX b (v m) t' (ht'.2.1 (isSortT_odd ρ b))) t ht

set_option hygiene false in
local notation "QBA" bb:max h:max l:max v:max L:max m:max =>
  fun t ht => hQ.qPort_blk (ρ := ρ) (σ' := σ') (hσ := hσ) (hlA2 := hlA2) (hlX2 := hlX2) (Pt := Pt) bb _ h
    (blkOf (tg (v m))) l v L m (fun t' ht' => hQ.portSet_blk_A (ρ := ρ) (σ' := σ') (Pt := Pt) (tg := tg) (hPt := hPt)
      l v L m t' ht') t ht

set_option hygiene false in
local notation "TXR" b:max h:max l:max v:max L:max m:max =>
  fun t ht => hQ.qPort_tupX_row (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
    (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
    (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (blkXv := blkXv) (hblkX := hblkX) b h l v L m t ht

set_option hygiene false in
local notation "TXC" b:max h:max l:max v:max L:max m:max =>
  fun t ht => hQ.qPort_tupX_col (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
    (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
    (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (blkXv := blkXv) (hblkX := hblkX) b h l v L m t ht

set_option hygiene false in
local notation "TAR" h:max l:max v:max L:max m:max =>
  fun t ht => hQ.qPort_tupA_row (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
    (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
    (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (tg := tg) (hPt := hPt) h l v L m t ht

set_option hygiene false in
local notation "TAC" h:max l:max v:max L:max m:max =>
  fun t ht => hQ.qPort_tupA_col (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ) (hlA2 := hlA2)
    (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline) (hgrA := hgrA)
    (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (tg := tg) (hPt := hPt) h l v L m t ht

set_option hygiene false in
local notation "EI" l:max k:max => qEncE_label_injective σ' l k

set_option hygiene false in
local notation "AI" l:max g:max => qEncA_label_injective ρ σ' l g

include hPt hblkX in
/-- **The matrix part of an edge at the cut through its two implementers is keyed at the reversal pairs and its
carrier, with rank one off the carrier**, when it carries the units of the column slot of the input to the images
under `JΨ` of the units of the row slot of the output (`hW`), the units of the row slot of the input to the images
under `JΦ` of those of the column slot of the output (`hV`), the units of the slots commute with the projectors of the
tags (`hcPt`), the coordinates of a typed `X` in the support of the projector of a tag have the blocks of the tag
(`hblkX`) and its nonzero entries lie in the sets of the ports (`hnz`). -/
theorem edge_keyed_cut_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (b : Bool) (JΨ JΦ : UnitImpl Blk B) (hX : ActsT ρ (ρ.letter (.odd b))) {wo wi : List (Fin T.letters)}
    (hwo : wo = [ρ.letter (.odd b)]) (hwi : wi = [ρ.letter (.odd b)]) (ho0 : 0 < wo.length) (hi0 : 0 < wi.length)
    (hao : ActsT ρ wo[0]) (hai : ActsT ρ wi[0]) (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hW : ∀ i p q, JΨ.conj (fun j r s => (wordShift (ActsT ρ) SR wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SC wi 0 hi0 hai).op i p q)
    (hV : ∀ i p q, JΦ.conj (fun j r s => (wordShift (ActsT ρ) SC wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SR wi 0 hi0 hai).op i p q)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (cutEdgeKeys b) (edgePos crd) (fun o i => M o i) (STR wo) (STR wi) ∧
      KeysSep (cutEdgeKeys b) (if b then 2 else 1) (edgePos crd) (fun o i => M o i) (STR wo) (STR wi) := by
  subst hwo hwi
  exact edge_keyedQLW (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀)
    (Srow := SR) (Scol := SC) (hμ := (QT).hμpos) b JΨ JΦ _ hX (sOf_odd ρ b) rfl rfl ho0 hi0 hao hai M INDQ hW hV _ _
    hnz (QSET false hX lo vo Lo 0) (QSET true hX lo vo Lo 0) (blkXv b (vo 0)).1 (blkXv b (vo 0)).2
    (fun t ht => ⟨(QBX false b hX lo vo Lo 0) t ht, (QBX true b hX lo vo Lo 0) t ht⟩)
    (KRX b hX) (KCX b hX) (UX b (if b then 1 else 2)) (fun m => ⟨SRX b hX lo vo Lo m, SRX b hX li vi Li m⟩)
    (fun m => ⟨SCX b hX lo vo Lo m, SCX b hX li vi Li m⟩) (fun m => ⟨TIX b lo vo Lo m, TIX b li vi Li m⟩)
    (fun r => qEncE σ' P G' Blk B K ((Lo 0).1, (blkXv b (vo 0)).1, r)) (fun r => qEncE σ' P G' Blk B K ((Li 0).2,
      (blkXv b (vi 0)).2, r))
    (fun r => qEncE σ' P G' Blk B K ((Lo 0).2, (blkXv b (vo 0)).2, r)) (fun r => qEncE σ' P G' Blk B K ((Li 0).1,
      (blkXv b (vi 0)).1, r))
    (EI (Lo 0).1 (blkXv b (vo 0)).1) (EI (Li 0).2 (blkXv b (vi 0)).2) (EI (Lo 0).2 (blkXv b (vo 0)).2) (EI (Li 0).1
      (blkXv b (vi 0)).1)
    (TXR b hX lo vo Lo 0) (TXC b hX lo vo Lo 0) (TXC b hX li vi Li 0) (TXR b hX li vi Li 0)

include hPt hblkX in
/-- **The matrix part of a line exchange at the cut through its two implementers is keyed at the row and the column
of its typed `X` and its carrier, with rank one off the carrier**, under the hypotheses of `edge_keyed_cut_impl` for
the row and the column slots of the `X` (`hW`, `hV`). -/
theorem exch_keyed_cut_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (b : Bool) (ℓ : LineLetter N) (JL JR : UnitImpl Blk B) (hX : ActsT ρ (ρ.letter (.odd b)))
    {wo wi : List (Fin T.letters)} (hwo : wo = [ρ.letter (.odd b), ρ.letter (CompiledLetter.ofLine ℓ)])
    (hwi : wi = [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter (.odd b)]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : ActsT ρ wo[0]) (hai : ActsT ρ wi[1]) (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift (ActsT ρ) SR wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SR wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift (ActsT ρ) SC wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SC wi 1 hi1 hai).op i p q)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (cutExchKeys ℓ b) (exchPos crd) (fun o i => M o i) (STR wo) (STR wi) ∧
      KeysSep (cutExchKeys ℓ b) (if b then 2 else 1) (exchPos crd) (fun o i => M o i) (STR wo) (STR wi) := by
  subst hwo hwi
  exact exch_keyedQLW (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀)
    (Srow := SR) (Scol := SC) (hμ := (QT).hμpos) b JL JR _ _ hX (sOf_odd ρ b) (sOf_ofLine ρ ℓ)
    (hQ.lineTup₀_zero ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet ℓ) rfl rfl ho0 hi1 hao hai
    M INDQ hW hV _ _ hnz (QSET false hX lo vo Lo 0) (QSET true hX lo vo Lo 0) (blkXv b (vo 0)).1 (blkXv b (vo 0)).2
    (fun t ht => ⟨(QBX false b hX lo vo Lo 0) t ht, (QBX true b hX lo vo Lo 0) t ht⟩)
    (KRX b hX) (KCX b hX) (UX b (if b then 1 else 2)) (fun m => ⟨SRX b hX lo vo Lo m, SRX b hX li vi Li m⟩)
    (fun m => ⟨SCX b hX lo vo Lo m, SCX b hX li vi Li m⟩) (fun m => ⟨TIX b lo vo Lo m, TIX b li vi Li m⟩)
    (fun m => ⟨TIZ ℓ lo vo Lo m, TIZ ℓ li vi Li m⟩)
    (fun r => qEncE σ' P G' Blk B K ((Lo 0).1, (blkXv b (vo 0)).1, r)) (fun r => qEncE σ' P G' Blk B K ((Li 1).1,
      (blkXv b (vi 1)).1, r))
    (fun r => qEncE σ' P G' Blk B K ((Lo 0).2, (blkXv b (vo 0)).2, r)) (fun r => qEncE σ' P G' Blk B K ((Li 1).2,
      (blkXv b (vi 1)).2, r))
    (EI (Lo 0).1 (blkXv b (vo 0)).1) (EI (Li 1).1 (blkXv b (vi 1)).1) (EI (Lo 0).2 (blkXv b (vo 0)).2) (EI (Li 1).2
      (blkXv b (vi 1)).2)
    (TXR b hX lo vo Lo 0) (TXC b hX lo vo Lo 0) (TXR b hX li vi Li 1) (TXC b hX li vi Li 1)

include hPt in
/-- **The matrix part of the insertion of an even field at the cut through its two implementers is keyed at the row
and the column of its `A` and the line, with rank one off the line**, under the hypotheses of `edge_keyed_cut_impl`
for the row and the column slots of the `A` (`hW`, `hV`). -/
theorem evenField_keyed_cut_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (ℓ : LineLetter N) (JL JR : UnitImpl Blk B) (hA : ActsT ρ (ρ.letter .even)) {wo wi : List (Fin T.letters)}
    (hwo : wo = [ρ.letter .even]) (hwi : wi = [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter .even])
    (ho0 : 0 < wo.length) (hi1 : 1 < wi.length) (hao : ActsT ρ wo[0]) (hai : ActsT ρ wi[1])
    (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift (ActsT ρ) SR wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SR wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift (ActsT ρ) SC wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SC wi 1 hi1 hai).op i p q)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (fun j => j = 1 ∨ j = 0 ∨ j = 2) (evenFieldPos crd) (fun o i => M o i) (STR wo) (STR wi) ∧
      KeysSep (fun j => j = 1 ∨ j = 0 ∨ j = 2) 0 (evenFieldPos crd) (fun o i => M o i) (STR wo) (STR wi) := by
  subst hwo hwi
  exact evenField_keyedQLW (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀)
    (Srow := SR) (Scol := SC) (hμ := (QT).hμpos) JL JR _ _ hA (sOf_ofLine ρ ℓ) (sOf_even ρ)
    (hQ.lineTup₀_zero ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet ℓ) rfl rfl ho0 hi1 hao hai
    M INDQ hW hV _ _ hnz (QSET false hA lo vo Lo 0) (QSET true hA lo vo Lo 0)
    (blkOf (tg (vo 0))).1 (blkOf (tg (vo 0))).2
    (fun t ht => ⟨(QBA false hA lo vo Lo 0) t ht, (QBA true hA lo vo Lo 0) t ht⟩)
    (KRA hA) (KCA hA) (fun m => ⟨SRA hA lo vo Lo m, SRA hA li vi Li m⟩)
    (fun m => ⟨SCA hA lo vo Lo m, SCA hA li vi Li m⟩) (fun m => ⟨TIA lo vo Lo m, TIA li vi Li m⟩)
    (fun m => TIZ ℓ li vi Li m)
    (fun r => qEncA σ' P G' Blk B K (ρ.letter .even) ((Lo 0).1, tg (vo 0), r))
    (fun r => qEncA σ' P G' Blk B K (ρ.letter .even) ((Li 1).1, tg (vi 1), r))
    (fun r => qEncA σ' P G' Blk B K (ρ.letter .even) ((Lo 0).2, ιg (tg (vo 0)), r))
    (fun r => qEncA σ' P G' Blk B K (ρ.letter .even) ((Li 1).2, ιg (tg (vi 1)), r))
    (AI (Lo 0).1 (tg (vo 0))) (AI (Li 1).1 (tg (vi 1))) (AI (Lo 0).2 (ιg (tg (vo 0)))) (AI (Li 1).2 (ιg (tg (vi 1))))
    (TAR hA lo vo Lo 0) (TAC hA lo vo Lo 0) (TAR hA li vi Li 1) (TAC hA li vi Li 1)

include hPt hblkX in
/-- **The matrix part of the insertion of an odd field at the cut through its two implementers is keyed at the row
and the column of its `X` against those of the `A` after the line and at the multiplicity strand of the `X`, with
rank one off the carrier**, under the hypotheses of `edge_keyed_cut_impl` (`hW`, `hV`). -/
theorem oddField_keyed_cut_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (ℓ : LineLetter N) (b : Bool) (JL JR : UnitImpl Blk B) (hA : ActsT ρ (ρ.letter .even))
    (hX : ActsT ρ (ρ.letter (.odd b))) {wo wi : List (Fin T.letters)} (hwo : wo = [ρ.letter (.odd b)])
    (hwi : wi = [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter .even]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : ActsT ρ wo[0]) (hai : ActsT ρ wi[1]) (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift (ActsT ρ) SR wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SR wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift (ActsT ρ) SC wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift (ActsT ρ) SC wi 1 hi1 hai).op i p q)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS lo vo Lo) wo o ∧ WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (fun j => j = 1 ∨ j = 3 ∨ j = 2) (oddFieldPos crd) (fun o i => M o i) (STR wo) (STR wi) ∧
      KeysSep (fun j => j = 1 ∨ j = 3 ∨ j = 2) 3 (oddFieldPos crd) (fun o i => M o i) (STR wo) (STR wi) := by
  subst hwo hwi
  exact oddField_keyedQLW (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀)
    (Srow := SR) (Scol := SC) (hμ := (QT).hμpos) JL JR _ _ _ hA hX (sOf_ofLine ρ ℓ) (sOf_even ρ) (sOf_odd ρ b)
    (hQ.lineTup₀_zero ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet ℓ) rfl rfl ho0 hi1 hao hai
    M INDQ hW hV _ _ hnz (QSET false hX lo vo Lo 0) (QSET true hX lo vo Lo 0) (blkXv b (vo 0)).1 (blkXv b (vo 0)).2
    (fun t ht => ⟨(QBX false b hX lo vo Lo 0) t ht, (QBX true b hX lo vo Lo 0) t ht⟩)
    (KRX b hX) (KCX b hX) (KRA hA) (KCA hA) (fun m => SRX b hX lo vo Lo m) (fun m => SCX b hX lo vo Lo m)
    (fun m => SRA hA li vi Li m) (fun m => SCA hA li vi Li m) (fun m => TIX b lo vo Lo m) (fun m => TIA li vi Li m)
    (fun m => TIZ ℓ li vi Li m)
    (fun r => qEncE σ' P G' Blk B K ((Lo 0).1, (blkXv b (vo 0)).1, r))
    (fun r => qEncA σ' P G' Blk B K (ρ.letter .even) ((Li 1).1, tg (vi 1), r))
    (fun r => qEncE σ' P G' Blk B K ((Lo 0).2, (blkXv b (vo 0)).2, r))
    (fun r => qEncA σ' P G' Blk B K (ρ.letter .even) ((Li 1).2, ιg (tg (vi 1)), r))
    (EI (Lo 0).1 (blkXv b (vo 0)).1) (AI (Li 1).1 (tg (vi 1))) (EI (Lo 0).2 (blkXv b (vo 0)).2) (AI (Li 1).2 (ιg (tg
      (vi 1))))
    (TXR b hX lo vo Lo 0) (TXC b hX lo vo Lo 0) (TAR hA li vi Li 1) (TAC hA li vi Li 1)

include hPt hblkX in
/-- **The matrix part of an odd leaf at the cut through its implementer is keyed at its multiplicity strand and at the
letter pairing the column and the row of its typed `X`, with rank one at that letter**, when after it the units of
the row slot of the `X` through `J` act as those of the column slot with exchanged indices (`hW`). -/
theorem oddLeaf_keyed_cut_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (ℓ : LineLetter N) (b : Bool) (J : UnitImpl Blk B) (hX : ActsT ρ (ρ.letter (.odd b)))
    {wo wi : List (Fin T.letters)} (hwo : wo = []) (hwi : wi = [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter (.odd b)])
    (hi1 : 1 < wi.length) (hai : ActsT ρ wi[1]) (M : Matrix (WordIdx (QC).dim₀ wo) (WordIdx (QC).dim₀ wi) ℂ)
    (hW : ∀ i p q, M * J.conj (fun j r s => (wordShift (ActsT ρ) SR wi 1 hi1 hai).op j r s) i p q =
      M * (wordShift (ActsT ρ) SC wi 1 hi1 hai).op i q p)
    (li : ℕ) (vi : ℕ → Fin d) (Li : ℕ → J₀ × J₀) (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ (QPS li vi Li) wi i) :
    KeyedBy (fun j => j = 1 ∨ j = 2) (oddLeafPos crd) (fun o i => M o i) (STR wo) (STR wi) ∧
      KeysSep (fun j => j = 1 ∨ j = 2) 1 (oddLeafPos crd) (fun o i => M o i) (STR wo) (STR wi) := by
  subst hwo hwi
  exact oddLeaf_keyedQLW (sp := liveDeadSplit K₀ LK (QC)) (crd := crd) (gr₀ := (QT).gr₀) (tup₀ := (QT).tup₀)
    (Srow := SR) (Scol := SC) (hμ := (QT).hμpos) J _ _ hX (sOf_ofLine ρ ℓ) (sOf_odd ρ b)
    (hQ.lineTup₀_zero ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet ℓ) rfl rfl hi1 hai
    M INDQ hW _ hnz (QSET false hX li vi Li 1) (blkXv b (vi 1)).1 (QBX false b hX li vi Li 1)
    (KRX b hX) (KCX b hX) (fun m => SRX b hX li vi Li m) (fun m => SCX b hX li vi Li m)
    (fun m => TIX b li vi Li m) (fun m => TIZ ℓ li vi Li m)
    (fun r => qEncE σ' P G' Blk B K ((Li 1).2, (blkXv b (vi 1)).2, r)) (fun r => qEncE σ' P G' Blk B K ((Li 1).1,
      (blkXv b (vi 1)).1, r))
    (EI (Li 1).2 (blkXv b (vi 1)).2) (EI (Li 1).1 (blkXv b (vi 1)).1) (TXR b hX li vi Li 1) (TXC b hX li vi Li 1)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
