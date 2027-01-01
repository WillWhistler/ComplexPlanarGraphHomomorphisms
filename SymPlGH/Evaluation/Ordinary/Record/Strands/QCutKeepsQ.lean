module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutSlotsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLiveUnitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The slots of the matrix parts keep the strands of type Q

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q the row slot of a coordinate keeps its core and its column index, the column
slot its core and its row index, and both its liveness. So on the coordinates of the letters the row slot keeps every
strand of type Q off the row strand and the column slot every strand off the column strand (`keepsF_rowA`,
`keepsF_colA`, `keepsF_rowX`, `keepsF_colX`). The slots of the matrix parts are the descended slots and the index tuple
of a live coordinate is that of its matrix part (`qTuples_tupF_fst`), so the slots of the matrix parts keep the strands
of the matrix parts off their own (`slotKeeps₀_rowA`, `slotKeeps₀_colA`, `slotKeeps₀_rowX`, `slotKeeps₀_colX`); a slot
fixes its strand on a set of matrix parts whose live coordinates have a fixed label on its side, and on `A` a fixed tag
(`idxStrand₀_rowA`, `idxStrand₀_colA`, `idxStrand₀_rowX`, `idxStrand₀_colX`; the strands of `A` read off the labels,
the tag and an index: `qTup_A_zero_of`, `qTup_A_one_of`), and the unit strand of a typed `X` is constant on its matrix
parts (`unitConst₀_X`).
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

/-! ## The strands of `A` read off the labels, the tag and an index -/

/-- **The second strand of a coordinate of `A` is a function of its right label, its tag and its column index.** -/
theorem qTup_A_one_of (t t' : Fin (pdim PG (someL σ') (ρ.letter .even))) (hl : (CoreOf _ t).1.2 = (CoreOf _ t').1.2)
    (hf : Option.map Prod.fst (CoreOf _ t).2.1 = Option.map Prod.fst (CoreOf _ t').2.1)
    (hcol : ColOf _ t = ColOf _ t') (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val ≠ 0) :
    TupQ _ t j = TupQ _ t' j := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT at hl hf
  unfold colT at hcol
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl hf hcol
  simp only [mergeAX_A, Option.map_some, Option.some.injEq] at hl hf hcol
  subst hl
  rw [tupT_tot, tupT_tot, cutTupM_even_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l' i j hj,
    cutTupM_even_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a l' i' j hj]
  simp only [cutFam_A, cutIota_A, mergeAX_A, hf, hcol]

/-- **The first strand of a coordinate of `A` is a function of its left label, its tag and its row index.** -/
theorem qTup_A_zero_of (t t' : Fin (pdim PG (someL σ') (ρ.letter .even))) (hl : (CoreOf _ t).1.1 = (CoreOf _ t').1.1)
    (hf : Option.map Prod.fst (CoreOf _ t).2.1 = Option.map Prod.fst (CoreOf _ t').2.1)
    (hrow : RowOf _ t = RowOf _ t') (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val = 0) :
    TupQ _ t j = TupQ _ t' j := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT at hl hf
  unfold rowT at hrow
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl hf hrow
  simp only [mergeAX_A, Option.map_some, Option.some.injEq] at hl hf hrow
  subst hl
  rw [tupT_tot, tupT_tot, cutTupM_even_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l' i j hj,
    cutTupM_even_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l a' i' j hj]
  simp only [cutFam_A, mergeAX_A, hf, hrow]

omit [NeZero N] in
/-- The strand letter has two strands. -/
theorem strand_A_cases (j : Fin (sOf ρ (ρ.letter .even))) : j.val = 0 ∨ j.val = 1 := by
  have h1 : j.val < sOf ρ (ρ.letter .even) := j.isLt
  have h2 : sOf ρ (ρ.letter .even) = 2 := sOf_even ρ
  omega

/-! ## The slots of the coordinates keep the strands off their own -/

variable (hσ : Function.Injective σ')

/-- **The row slot of `A` keeps its second strand.** -/
theorem keepsF_rowA (h : ActsT ρ (ρ.letter .even)) (t : Fin (pdim PG (someL σ') (ρ.letter .even))) (r : Fin B)
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val ≠ 0) : TupQ _ ((CRow _ h).set t r) j = TupQ _ t j :=
  hQ.qTup_A_one ρ σ' g₀ m₀ rest _ _
    (cutRow_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t r)
    (cutRow_col_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t r) j hj

/-- **The column slot of `A` keeps its first strand.** -/
theorem keepsF_colA (h : ActsT ρ (ρ.letter .even)) (t : Fin (pdim PG (someL σ') (ρ.letter .even))) (q : Fin B)
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val ≠ 1) : TupQ _ ((CCol _ h).set t q) j = TupQ _ t j := by
  have hc := cutCol_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t q
  exact hQ.qTup_A_zero ρ σ' g₀ m₀ rest _ _ (congrArg (fun c => c.1.1) hc) (congrArg (fun c => c.2.1) hc)
    (cutCol_row_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t q) j
    ((strand_A_cases ρ j).resolve_right hj)

/-- **The row slot of a typed `X` keeps its multiplicity, unit and column strands.** -/
theorem keepsF_rowX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b))))
    (r : Fin B) (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val ≠ 0) :
    TupQ _ ((CRow _ h).set t r) j = TupQ _ t j := by
  have hc := cutRow_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t r
  by_cases h3 : j.val = 3
  · exact hQ.qTup_X_col ρ σ' g₀ m₀ rest hσ b _ _ (congrArg (fun c => c.1.2) hc) (congrArg (fun c => c.2.2.1.2) hc)
      (cutRow_col_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t r) j h3
  by_cases hm : j.val = multIdx b
  · exact hQ.qTup_X_mult ρ σ' g₀ m₀ rest hσ b _ _ hc ((CRow _ h).live_set t r) j hm
  rw [hQ.qTup_X_unit ρ σ' g₀ m₀ rest b _ j hj h3 hm, hQ.qTup_X_unit ρ σ' g₀ m₀ rest b _ j hj h3 hm]

/-- **The column slot of a typed `X` keeps its row, multiplicity and unit strands.** -/
theorem keepsF_colX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b))))
    (q : Fin B) (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val ≠ 3) :
    TupQ _ ((CCol _ h).set t q) j = TupQ _ t j := by
  have hc := cutCol_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t q
  by_cases h0 : j.val = 0
  · exact hQ.qTup_X_row ρ σ' g₀ m₀ rest hσ b _ _ (congrArg (fun c => c.1.1) hc) (congrArg (fun c => c.2.2.1.1) hc)
      (cutCol_row_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h t q) j h0
  by_cases hm : j.val = multIdx b
  · exact hQ.qTup_X_mult ρ σ' g₀ m₀ rest hσ b _ _ hc ((CCol _ h).live_set t q) j hm
  rw [hQ.qTup_X_unit ρ σ' g₀ m₀ rest b _ j h0 hj hm, hQ.qTup_X_unit ρ σ' g₀ m₀ rest b _ j h0 hj hm]

/-! ## The slots of the matrix parts -/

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

open Classical in
/-- **The index tuple of type Q of a coordinate without its bit** is the tuple of `cutTupM` with the code `multQ`. -/
theorem qTuples_tupF_fst (x : Fin T.letters) (o : Fin (pdim PG (someL σ') x)) (j : Fin (sOf ρ x)) :
    (finProdFinEquiv.symm ((QT).tupF x o j)).1 = TupQ x o j := by
  unfold qTuples
  exact congrArg Prod.fst (Equiv.symm_apply_apply _ _)

open Classical in
/-- **The row slot of the matrix parts of `A` keeps their second strand.** -/
theorem slotKeeps₀_rowA (h : ActsT ρ (ρ.letter .even)) :
    SlotKeeps₀ (QT).tup₀ (ρ.letter .even) (hQ.slotQ hσ hlA2 hlX2 false _ h) ⟨0, by rw [sOf_even]; norm_num⟩ :=
  descend_slotKeeps₀ (hQ.descends_row hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ fun t r j' hj => by
      simp only [qTuples_tupF_fst]
      exact hQ.keepsF_rowA ρ σ' g₀ m₀ rest hσ h t.1 r j' fun h0 => hj (Fin.ext h0)

open Classical in
/-- **The column slot of the matrix parts of `A` keeps their first strand.** -/
theorem slotKeeps₀_colA (h : ActsT ρ (ρ.letter .even)) :
    SlotKeeps₀ (QT).tup₀ (ρ.letter .even) (hQ.slotQ hσ hlA2 hlX2 true _ h) ⟨1, by rw [sOf_even]; norm_num⟩ :=
  descend_slotKeeps₀ (hQ.descends_col hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ fun t r j' hj => by
      simp only [qTuples_tupF_fst]
      exact hQ.keepsF_colA ρ σ' g₀ m₀ rest hσ h t.1 r j' fun h0 => hj (Fin.ext h0)

open Classical in
/-- **The row slot of the matrix parts of a typed `X` keeps their strands off the row strand.** -/
theorem slotKeeps₀_rowX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) :
    SlotKeeps₀ (QT).tup₀ (ρ.letter (.odd b)) (hQ.slotQ hσ hlA2 hlX2 false _ h) ⟨0, by rw [sOf_odd]; norm_num⟩ :=
  descend_slotKeeps₀ (hQ.descends_row hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ fun t r j' hj => by
      simp only [qTuples_tupF_fst]
      exact hQ.keepsF_rowX ρ σ' g₀ m₀ rest hσ b h t.1 r j' fun h0 => hj (Fin.ext h0)

open Classical in
/-- **The column slot of the matrix parts of a typed `X` keeps their strands off the column strand.** -/
theorem slotKeeps₀_colX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) :
    SlotKeeps₀ (QT).tup₀ (ρ.letter (.odd b)) (hQ.slotQ hσ hlA2 hlX2 true _ h) ⟨3, by rw [sOf_odd]; norm_num⟩ :=
  descend_slotKeeps₀ (hQ.descends_col hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ fun t r j' hj => by
      simp only [qTuples_tupF_fst]
      exact hQ.keepsF_colX ρ σ' g₀ m₀ rest hσ b h t.1 r j' fun h0 => hj (Fin.ext h0)

open Classical in
/-- **The row slot fixes the first strand of `A`** on matrix parts whose live coordinates have a fixed left label and
tag. -/
theorem idxStrand₀_rowA (h : ActsT ρ (ρ.letter .even)) (Q₀ : Fin ((QC).dim₀ (ρ.letter .even)) → Prop) (l₀ : J₀)
    (g : Option G') (hQ₀ : ∀ t : {o // LK _ o}, Q₀ (liveSplit K₀ LK (QC) _ t).1 →
      (CoreOf _ t.1).1.1 = l₀ ∧ Option.map Prod.fst (CoreOf _ t.1).2.1 = g) :
    IdxStrand₀ (QT).tup₀ (ρ.letter .even) (hQ.slotQ hσ hlA2 hlX2 false _ h) ⟨0, by rw [sOf_even]; norm_num⟩ Q₀ :=
  descend_idxStrand₀ (hQ.descends_row hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ Q₀ fun t t' ht ht' hi => by
      simp only [qTuples_tupF_fst]
      exact hQ.qTup_A_zero_of ρ σ' g₀ m₀ rest t.1 t'.1 ((hQ₀ t ht).1.trans (hQ₀ t' ht').1.symm)
        ((hQ₀ t ht).2.trans (hQ₀ t' ht').2.symm) hi _ rfl

open Classical in
/-- **The column slot fixes the second strand of `A`** on matrix parts whose live coordinates have a fixed right label
and tag. -/
theorem idxStrand₀_colA (h : ActsT ρ (ρ.letter .even)) (Q₀ : Fin ((QC).dim₀ (ρ.letter .even)) → Prop) (l₁ : J₀)
    (g : Option G') (hQ₀ : ∀ t : {o // LK _ o}, Q₀ (liveSplit K₀ LK (QC) _ t).1 →
      (CoreOf _ t.1).1.2 = l₁ ∧ Option.map Prod.fst (CoreOf _ t.1).2.1 = g) :
    IdxStrand₀ (QT).tup₀ (ρ.letter .even) (hQ.slotQ hσ hlA2 hlX2 true _ h) ⟨1, by rw [sOf_even]; norm_num⟩ Q₀ :=
  descend_idxStrand₀ (hQ.descends_col hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ Q₀ fun t t' ht ht' hi => by
      simp only [qTuples_tupF_fst]
      exact hQ.qTup_A_one_of ρ σ' g₀ m₀ rest t.1 t'.1 ((hQ₀ t ht).1.trans (hQ₀ t' ht').1.symm)
        ((hQ₀ t ht).2.trans (hQ₀ t' ht').2.symm) hi _ one_ne_zero

open Classical in
/-- **The row slot fixes the row strand of a typed `X`** on matrix parts whose live coordinates have a fixed left
label and row block. -/
theorem idxStrand₀_rowX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b)))
    (Q₀ : Fin ((QC).dim₀ (ρ.letter (.odd b))) → Prop) (l₀ : J₀) (k₀ : Blk)
    (hQ₀ : ∀ t : {o // LK _ o}, Q₀ (liveSplit K₀ LK (QC) _ t).1 →
      (CoreOf _ t.1).1.1 = l₀ ∧ (CoreOf _ t.1).2.2.1.1 = k₀) :
    IdxStrand₀ (QT).tup₀ (ρ.letter (.odd b)) (hQ.slotQ hσ hlA2 hlX2 false _ h) ⟨0, by rw [sOf_odd]; norm_num⟩ Q₀ :=
  descend_idxStrand₀ (hQ.descends_row hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ Q₀ fun t t' ht ht' hi => by
      simp only [qTuples_tupF_fst]
      exact hQ.qTup_X_row ρ σ' g₀ m₀ rest hσ b t.1 t'.1 ((hQ₀ t ht).1.trans (hQ₀ t' ht').1.symm)
        ((hQ₀ t ht).2.trans (hQ₀ t' ht').2.symm) hi _ rfl

open Classical in
/-- **The column slot fixes the column strand of a typed `X`** on matrix parts whose live coordinates have a fixed
right label and column block. -/
theorem idxStrand₀_colX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b)))
    (Q₀ : Fin ((QC).dim₀ (ρ.letter (.odd b))) → Prop) (l₁ : J₀) (k₁ : Blk)
    (hQ₀ : ∀ t : {o // LK _ o}, Q₀ (liveSplit K₀ LK (QC) _ t).1 →
      (CoreOf _ t.1).1.2 = l₁ ∧ (CoreOf _ t.1).2.2.1.2 = k₁) :
    IdxStrand₀ (QT).tup₀ (ρ.letter (.odd b)) (hQ.slotQ hσ hlA2 hlX2 true _ h) ⟨3, by rw [sOf_odd]; norm_num⟩ Q₀ :=
  descend_idxStrand₀ (hQ.descends_col hσ hlA2 hlX2 _ h) (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) _ Q₀ fun t t' ht ht' hi => by
      simp only [qTuples_tupF_fst]
      exact hQ.qTup_X_col ρ σ' g₀ m₀ rest hσ b t.1 t'.1 ((hQ₀ t ht).1.trans (hQ₀ t' ht').1.symm)
        ((hQ₀ t ht).2.trans (hQ₀ t' ht').2.symm) hi _ rfl

open Classical in
/-- **The unit strand of a typed `X` is constant on its matrix parts.** -/
theorem unitConst₀_X (b : Bool) (j : Fin (sOf ρ (ρ.letter (.odd b)))) (h0 : j.val ≠ 0) (h3 : j.val ≠ 3)
    (hm : j.val ≠ multIdx b) : UnitConst₀ (QT).tup₀ (ρ.letter (.odd b)) j :=
  descend_unitConst₀ (hQ.bit₀ hσ hlA2 hlX2 _) (TupF _) ((QT).tup₀ _)
    (fun t => (QT).tupF_fst_live _ t) j fun t t' => by
      simp only [qTuples_tupF_fst]
      rw [hQ.qTup_X_unit ρ σ' g₀ m₀ rest b _ j h0 h3 hm, hQ.qTup_X_unit ρ σ' g₀ m₀ rest b _ j h0 h3 hm]

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
