module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutKeepsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindSupp
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The strands of type Q on the sets of the ports of the matrix parts

See Lemma 17.27.

A live coordinate and its partner have one matrix part, and the partner keeps the labels, the tag on `A` and the grade.
So every function of the coordinates kept by the partners is a function of the matrix parts of the live coordinates
(`CutGaugeQ.split_eq_of`), and a live coordinate whose matrix part lies in the set of matrix parts of a set of
coordinates shares its matrix part with a coordinate of the set (`CutGaugeQ.liftSet_rep`). On the sets of matrix parts
of the sets of the ports (`QPortSet`) the live coordinates therefore carry the labels of the port and, on `A`, the tag
of the port (`CutGaugeQ.port_labels`, `port_tagA`), so the slots fix their strands there (`idxStrand₀_rowA_port`,
`idxStrand₀_colA_port`, `idxStrand₀_rowX_port`, `idxStrand₀_colX_port`) and the tuples fix the matrix parts
(`tupInj₀_port`; the grades fixed on the ports: `grA_port`, `grX_port`, from the tags of the projectors in the gauge,
`hPt_gaugePt_A`): the hypotheses `hbR`, `hbC`, `hinjQ` of the keyed matrix parts of the roles.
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

/-- **The sets of matrix parts of the sets of the ports**: the matrix parts of the live coordinates in the sets of the
ports. -/
abbrev QPortSet (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) : ℕ → ∀ x : Fin T.letters, Fin ((QC).dim₀ x) → Prop :=
  LiftSet₀ (QC).sp (LiveSet K₀ LK (PortSet ρ PG σ' Pt len vs Ls))

/-- **A function of the coordinates kept by the partners is a function of the matrix parts** of the live
coordinates. -/
theorem split_eq_of {α : Type} (x : Fin T.letters) (f : Fin (pdim P.fibre (someL σ') x) → α)
    (hf : qK (ρ := ρ) (σ' := σ') x → ∀ t : {o // LK x o}, f (hQ.togK hlA2 hlX2 hσ x t).1 = f t.1)
    (t t' : {o // LK x o}) (h : (liveSplit K₀ LK (QC) x t).1 = (liveSplit K₀ LK (QC) x t').1) : f t.1 = f t'.1 := by
  have e : ∀ u, liveSplit K₀ LK (QC) x u =
      ((Fintype.equivFin _) (togLetterSplit K₀ LK (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
        (fun x t => bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1)
        (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t) x u).1,
        (togLetterSplit K₀ LK (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
        (fun x t => bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1)
        (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t) x u).2) :=
    fun u => liveSplit_ofTog K₀ LK (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
      (fun x t => bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1)
      (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
      (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) x u
  rw [e, e] at h
  rcases (togLetterSplit_fst_eq_iff K₀ LK (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
      (fun x t => bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1)
      (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t) x t t').1
      ((Fintype.equivFin _).injective h) with rfl | ⟨hq, rfl⟩
  · rfl
  · exact hf hq t'

/-- **A live coordinate whose matrix part lies in the set of matrix parts of a set shares its matrix part with a
coordinate of the set.** -/
theorem liftSet_rep (Q : ℕ → ∀ x : Fin T.letters, Fin ((K₀).dim x) → Prop) (m : ℕ) (x : Fin T.letters)
    (t : {o // LK x o}) (h : LiftSet₀ (QC).sp (LiveSet K₀ LK Q) m x (liveSplit K₀ LK (QC) x t).1) :
    ∃ t' : {o // LK x o}, Q m x t'.1 ∧ (liveSplit K₀ LK (QC) x t').1 = (liveSplit K₀ LK (QC) x t).1 := by
  obtain ⟨b, hb⟩ := h
  refine ⟨liveEnum K₀ LK x (((QC).sp x).symm ((liveSplit K₀ LK (QC) x t).1, b)), hb, ?_⟩
  rw [liveSplit_enum, Equiv.apply_symm_apply]

/-- **The partner of a live coordinate keeps its labels.** -/
theorem labels_togK (x : Fin T.letters) (t : {o // LK x o}) :
    (CoreOf x (hQ.togK hlA2 hlX2 hσ x t).1).1 = (CoreOf x t.1).1 :=
  hQ.lab_togK hlA2 hlX2 hσ x t

/-- **The partner of a live coordinate of `A` keeps its tag.** -/
theorem tagA_togK (t : {o // LK (ρ.letter .even) o}) :
    Option.map Prod.fst (CoreOf _ (hQ.togK hlA2 hlX2 hσ _ t).1).2.1 = Option.map Prod.fst (CoreOf _ t.1).2.1 := by
  show Option.map Prod.fst (FamQ _ _ _ ((totEquiv P.fibre (someL σ') _).symm (hQ.togK hlA2 hlX2 hσ _ t).1).2) =
    Option.map Prod.fst (FamQ _ _ _ ((totEquiv P.fibre (someL σ') _).symm t.1).2)
  rw [hQ.decK_togK hlA2 hlX2 hσ]
  simp only [togT, togY, mergeEnd_A, mergeAX_A, Option.map_some]
  rw [(hQ.togA_spec hlA2 _ _ _).1]

/-- **The partner of a live coordinate of a typed `X` keeps its blocks.** -/
theorem blkX_togK (b : Bool) (t : {o // LK (ρ.letter (.odd b)) o}) :
    (CoreOf _ (hQ.togK hlA2 hlX2 hσ _ t).1).2.2.1 = (CoreOf _ t.1).2.2.1 := by
  have hc := t.2
  show BlkQ _ _ _ ((totEquiv P.fibre (someL σ') _).symm (hQ.togK hlA2 hlX2 hσ _ t).1).2 =
    BlkQ _ _ _ ((totEquiv P.fibre (someL σ') _).symm t.1).2
  rw [hQ.decK_togK hlA2 hlX2 hσ]
  simp only [LiveK, decK, liveY, togT, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ] at hc ⊢
  exact (hQ.togX_spec hlX2 b _ _ _ hc).2.1

/-- **The live coordinates of a matrix part in the set of the ports carry the labels of the port.** -/
theorem port_labels (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (x : Fin T.letters) (t : {o // LK x o})
    (h : hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m x (liveSplit K₀ LK (QC) x t).1) : (CoreOf x t.1).1 = Ls m := by
  obtain ⟨t', hp, hs⟩ := hQ.liftSet_rep ρ σ' hσ hlA2 hlX2 _ m x t h
  rw [← hQ.split_eq_of ρ σ' hσ hlA2 hlX2 x (fun o => (CoreOf x o).1) (fun _ u => hQ.labels_togK ρ σ' hσ hlA2 hlX2 x u)
    t' t hs]
  exact hp.2.2

/-- **The live coordinates of `A` of a matrix part in the set of the ports carry the tag of the port** when the
projectors of the tags on `A` hold the coordinates of the tag. -/
theorem port_tagA (tg : Fin d → G')
    (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (t : {o // LK (ρ.letter .even) o})
    (h : hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _ (liveSplit K₀ LK (QC) _ t).1) :
    Option.map Prod.fst (CoreOf _ t.1).2.1 = some (tg (vs m)) := by
  obtain ⟨t', hp, hs⟩ := hQ.liftSet_rep ρ σ' hσ hlA2 hlX2 _ m _ t h
  rw [← hQ.split_eq_of ρ σ' hσ hlA2 hlX2 _ (fun o => Option.map Prod.fst (CoreOf _ o).2.1)
    (fun _ u => hQ.tagA_togK ρ σ' hσ hlA2 hlX2 u) t' t hs]
  exact hPt _ _ (hp.2.1 (isSortT_even ρ))

/-- **The live coordinates of a typed `X` of a matrix part in the set of the ports lie in the blocks of the port**
when the projectors of the tags on the typed `X` hold the coordinates of the blocks of the tag. -/
theorem port_blkX (blkXv : Bool → Fin d → Blk × Blk)
    (hblkX : ∀ b v t, InSupp (Pt (ρ.letter (.odd b)) v) t → (CoreOf _ t).2.2.1 = blkXv b v) (b : Bool)
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (t : {o // LK (ρ.letter (.odd b)) o})
    (h : hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _ (liveSplit K₀ LK (QC) _ t).1) :
    (CoreOf _ t.1).2.2.1 = blkXv b (vs m) := by
  obtain ⟨t', hp, hs⟩ := hQ.liftSet_rep ρ σ' hσ hlA2 hlX2 _ m _ t h
  rw [← hQ.split_eq_of ρ σ' hσ hlA2 hlX2 _ (fun o => (CoreOf _ o).2.2.1)
    (fun _ u => hQ.blkX_togK ρ σ' hσ hlA2 hlX2 b u) t' t hs]
  exact hblkX _ _ _ (hp.2.1 (isSortT_odd ρ b))

open Classical in
/-- **The row slot fixes the first strand of `A` on the sets of matrix parts of the ports.** -/
theorem idxStrand₀_rowA_port (h : ActsT ρ (ρ.letter .even)) (tg : Fin d → G')
    (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand₀ (QT).tup₀ (ρ.letter .even) (hQ.slotQ hσ hlA2 hlX2 false _ h) ⟨0, by rw [sOf_even]; norm_num⟩
      (hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _) :=
  hQ.idxStrand₀_rowA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet h _ (Ls m).1
    (some (tg (vs m))) fun t ht =>
      ⟨congrArg Prod.fst (hQ.port_labels ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _ t ht),
        hQ.port_tagA ρ σ' hσ hlA2 hlX2 Pt tg hPt len vs Ls m t ht⟩

open Classical in
/-- **The column slot fixes the second strand of `A` on the sets of matrix parts of the ports.** -/
theorem idxStrand₀_colA_port (h : ActsT ρ (ρ.letter .even)) (tg : Fin d → G')
    (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand₀ (QT).tup₀ (ρ.letter .even) (hQ.slotQ hσ hlA2 hlX2 true _ h) ⟨1, by rw [sOf_even]; norm_num⟩
      (hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _) :=
  hQ.idxStrand₀_colA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet h _ (Ls m).2
    (some (tg (vs m))) fun t ht =>
      ⟨congrArg Prod.snd (hQ.port_labels ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _ t ht),
        hQ.port_tagA ρ σ' hσ hlA2 hlX2 Pt tg hPt len vs Ls m t ht⟩

open Classical in
/-- **The row slot fixes the row strand of a typed `X` on the sets of matrix parts of the ports.** -/
theorem idxStrand₀_rowX_port (blkXv : Bool → Fin d → Blk × Blk)
    (hblkX : ∀ b v t, InSupp (Pt (ρ.letter (.odd b)) v) t → (CoreOf _ t).2.2.1 = blkXv b v) (b : Bool)
    (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand₀ (QT).tup₀ (ρ.letter (.odd b)) (hQ.slotQ hσ hlA2 hlX2 false _ h) ⟨0, by rw [sOf_odd]; norm_num⟩
      (hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _) :=
  hQ.idxStrand₀_rowX ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet b h _ (Ls m).1
    (blkXv b (vs m)).1 fun t ht => ⟨congrArg Prod.fst (hQ.port_labels ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _ t ht),
      congrArg Prod.fst (hQ.port_blkX ρ σ' hσ hlA2 hlX2 Pt blkXv hblkX b len vs Ls m t ht)⟩

open Classical in
/-- **The column slot fixes the column strand of a typed `X` on the sets of matrix parts of the ports.** -/
theorem idxStrand₀_colX_port (blkXv : Bool → Fin d → Blk × Blk)
    (hblkX : ∀ b v t, InSupp (Pt (ρ.letter (.odd b)) v) t → (CoreOf _ t).2.2.1 = blkXv b v) (b : Bool)
    (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand₀ (QT).tup₀ (ρ.letter (.odd b)) (hQ.slotQ hσ hlA2 hlX2 true _ h) ⟨3, by rw [sOf_odd]; norm_num⟩
      (hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _) :=
  hQ.idxStrand₀_colX ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet b h _ (Ls m).2
    (blkXv b (vs m)).2 fun t ht => ⟨congrArg Prod.snd (hQ.port_labels ρ σ' hσ hlA2 hlX2 Pt len vs Ls m _ t ht),
      congrArg Prod.snd (hQ.port_blkX ρ σ' hσ hlA2 hlX2 Pt blkXv hblkX b len vs Ls m t ht)⟩

/-- **The tuples fix the matrix parts on the sets of the ports** when the grades are fixed on the sets of the
ports. -/
theorem tupInj₀_port (x : Fin T.letters) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (hg : ∀ t t', PortSet ρ PG σ' Pt len vs Ls m x t → PortSet ρ PG σ' Pt len vs Ls m x t' →
      grT PG (someL σ') gr x t = grT PG (someL σ') gr x t') :
    TupInj₀ (QT).tup₀ x (hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m x) := by
  have hrep : ∀ i, hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt len vs Ls m x i → ∃ s : Fin ((liveCoords K₀ LK).dim x),
      PortSet ρ PG σ' Pt len vs Ls m x (liveEmb K₀ LK x s) ∧ ((QC).sp x s).1 = i := fun i ⟨b, hb⟩ =>
    ⟨((QC).sp x).symm (i, b), hb, by rw [Equiv.apply_symm_apply]⟩
  refine QTuplesF.tupInj₀_of_fixed (QT) x _ (fun i i' hi hi' => ?_) (fun i i' hi hi' => ?_)
  · obtain ⟨s, hs, rfl⟩ := hrep i hi
    obtain ⟨s', hs', rfl⟩ := hrep i' hi'
    exact ((QC).hlab x s).symm.trans (hs.2.2.trans (hs'.2.2.symm.trans ((QC).hlab x s')))
  · obtain ⟨s, hs, rfl⟩ := hrep i hi
    obtain ⟨s', hs', rfl⟩ := hrep i' hi'
    exact ((QT).hgr x s).symm.trans ((hg _ _ hs hs').trans ((QT).hgr x s'))

include hgrA in
/-- **The grades are fixed on the sets of the ports of `A`** when the projectors of the tags on `A` hold the
coordinates of the tag. -/
theorem grA_port (tg : Fin d → G')
    (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (t t' : Fin (pdim PG (someL σ') (ρ.letter .even)))
    (ht : PortSet ρ PG σ' Pt len vs Ls m _ t) (ht' : PortSet ρ PG σ' Pt len vs Ls m _ t') :
    grT PG (someL σ') gr _ t = grT PG (someL σ') gr _ t' := by
  have e := (hPt _ _ (ht.2.1 (isSortT_even ρ))).trans (hPt _ _ (ht'.2.1 (isSortT_even ρ))).symm
  have hl := ht.2.2.trans ht'.2.2.symm
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  rw [coordLabels_totEquiv, coordLabels_totEquiv] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  unfold coreT at e
  unfold grT
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [mergeAX_A, Option.map_some, Option.some.injEq] at e
  exact hgrA l l' i i' e

include hgrX in
/-- **The grades are fixed on the sets of the ports of a typed `X`.** -/
theorem grX_port (b : Bool) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t t' : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))) (ht : PortSet ρ PG σ' Pt len vs Ls m _ t)
    (ht' : PortSet ρ PG σ' Pt len vs Ls m _ t') :
    grT PG (someL σ') gr _ t = grT PG (someL σ') gr _ t' := by
  have hl := ht.2.2.trans ht'.2.2.symm
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  rw [coordLabels_totEquiv, coordLabels_totEquiv] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  unfold grT
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hgrX b l l' i i'

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
