module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutPatQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The conditions of the strand lists of the guarded roles at the cut, type Q: the odd letters and the lines

See Lemma 17.27.

A matrix part of a typed `X` in the set of the ports at a tag has the transition of its frame from the left label of
the port by the tag (`gr₀_portX`), when the grades of `X` are the transitions of the frames between the labels
(`hgrXL`) and the projectors of `X` step the labels by the tags (`hshiftX`); a matrix part of a line has the unit
grade (`gr₀_line`, from `hgrL`). The strand lists of the tuples of one or two matrix parts are the lists of their
strands at their grades (`str_one`, `str_two`), so the strand lists of the nonzero entries of the guarded roles satisfy
their conditions at the transitions of the slots (`split_pat_cut`, `cup_pat_cut`, `cap_pat_cut`, `edge_pat_cut`,
`exch_pat_cut`, `evenField_pat_cut`, `oddField_pat_cut`, `oddLeaf_pat_cut`).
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

variable {sd : ℕ} [NeZero sd] (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (tagTr : Fin d → Gq)
  (hgrPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → grT PG (someL σ') gr (ρ.letter .even) t = tagTr v)

open scoped Notation.QPS Notation.STR_2


variable [MulAction Gq J₀] (trXL : Bool → J₀ → J₀ → Gq)
  (hgrXL : ∀ b (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), grT PG (someL σ') gr (ρ.letter (.odd b)) t =
    trXL b (coordLabels PG (someL σ') _ t).1 (coordLabels PG (someL σ') _ t).2)
  (hshiftX : ∀ b v (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))), InSupp (Pt (ρ.letter (.odd b)) v) t →
    (coordLabels PG (someL σ') _ t).2 = tagTr v • (coordLabels PG (someL σ') _ t).1)
  (hgrL : ∀ (ℓ : LineLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))),
    grT PG (someL σ') gr (ρ.letter (CompiledLetter.ofLine ℓ)) t = 1)

set_option hygiene false in
local notation "OF" x:max a:max => List.ofFn fun j => crd ((QT).gr₀ x a, (QT).tup₀ x a j)

include hgrXL hshiftX in
/-- **A matrix part of a typed `X` in the set of the ports at a tag has the transition of its frame** from the left
label of the port by the tag. -/
theorem gr₀_portX (b : Bool) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (i : Fin ((QC).dim₀ (ρ.letter (.odd b)))) (hi : QPS len vs Ls m _ i) :
    (QT).gr₀ _ i = trXL b (Ls m).1 (tagTr (vs m) • (Ls m).1) := by
  obtain ⟨c, hc⟩ := hi
  have e := (QT).hgr _ (((QC).sp _).symm (i, c))
  have e' : (QT).gr₀ _ i = (QT).gr₀ _ (((QC).sp _) (((QC).sp _).symm (i, c))).1 :=
    congrArg (fun m => (QT).gr₀ _ m) (congrArg Prod.fst (Equiv.apply_symm_apply ((QC).sp _) (i, c))).symm
  refine e'.trans (e.symm.trans ((hgrXL b _).trans ?_))
  refine (congrArg (trXL b _) (hshiftX b _ _ (hc.2.1 (isSortT_odd ρ b)))).trans ?_
  exact congrArg (fun q : J₀ × J₀ => trXL b q.1 (tagTr (vs m) • q.1)) hc.2.2

include hgrL in
/-- **A matrix part of a line has the unit grade.** -/
theorem gr₀_line (ℓ : LineLetter N) (i : Fin ((QC).dim₀ (ρ.letter (CompiledLetter.ofLine ℓ)))) :
    (QT).gr₀ _ i = 1 := by
  have e := (QT).hgr _ (((QC).sp _).symm (i, ⟨0, (QT).hμpos _⟩))
  have e' : (QT).gr₀ _ i = (QT).gr₀ _ (((QC).sp _) (((QC).sp _).symm (i, ⟨0, (QT).hμpos _⟩))).1 :=
    congrArg (fun m => (QT).gr₀ _ m)
      (congrArg Prod.fst (Equiv.apply_symm_apply ((QC).sp _) (i, ⟨0, (QT).hμpos _⟩))).symm
  exact e'.trans (e.symm.trans (hgrL ℓ _))

/-- **The strand list of a tuple of one matrix part** is the list of its strands at its grade. -/
theorem str_one (Q : ℕ → ∀ x : Fin T.letters, Fin ((QC).dim₀ x) → Prop) (w : List (Fin T.letters)) {x : Fin T.letters}
    (hw : w = [x]) (o : WordIdx (QC).dim₀ w) (ho : WordIn₀ Q w o) :
    ∃ a, Q 0 x a ∧ STR w o = OF x a := by
  subst hw
  refine ⟨o.1, ho.1, ?_⟩
  show digits (sOf ρ) _ (trCoord crd ((QT).gr₀ _ o.1) ((QT).tup₀ _ o.1)) ++ [] = _
  unfold digits trCoord
  rw [Equiv.symm_apply_apply, List.append_nil]

/-- **The strand list of a tuple of two matrix parts** is the list of their strands at their grades. -/
theorem str_two (Q : ℕ → ∀ x : Fin T.letters, Fin ((QC).dim₀ x) → Prop) (w : List (Fin T.letters))
    {x y : Fin T.letters} (hw : w = [x, y]) (o : WordIdx (QC).dim₀ w) (ho : WordIn₀ Q w o) :
    ∃ a b, Q 0 x a ∧ Q 1 y b ∧ STR w o = OF x a ++ OF y b := by
  subst hw
  refine ⟨o.1, o.2.1, ho.1, ho.2.1, ?_⟩
  show digits (sOf ρ) _ (trCoord crd ((QT).gr₀ _ o.1) ((QT).tup₀ _ o.1)) ++
    (digits (sOf ρ) _ (trCoord crd ((QT).gr₀ _ o.2.1) ((QT).tup₀ _ o.2.1)) ++ []) = _
  unfold digits trCoord
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, List.append_nil]

/-- The strand list of the empty tuple is empty. -/
theorem str_nil (w : List (Fin T.letters)) (hw : w = []) (o : WordIdx (QC).dim₀ w) : STR w o = [] := by
  subst hw
  rfl

set_option hygiene false in
local notation "GA" => hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt

set_option hygiene false in
local notation "GX" => hQ.gr₀_portX ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr trXL
  hgrXL hshiftX

set_option hygiene false in
local notation "GL" => hQ.gr₀_line ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet hgrL

open scoped Notation.S1 Notation.S2

set_option hygiene false in
local notation "WO" k:max => (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))

set_option hygiene false in
local notation "WI" k:max => (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a split at the cut satisfy the condition of the split** at the transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem split_pat_cut (b : Bool) (l : J₀) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hvo0 : vo 0 = v₁) (hLo0 : (Lo 0).1 = l) (hvo1 : vo 1 = v₂) (hvi0 : vi 0 = v) (hLi0 : (Li 0).1 = l)
    (o : WordIdx (QC).dim₀ (WO (.split b))) (i : WordIdx (QC).dim₀ (WI (.split b)))
    (ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    SplitCond crd (trXL b l (tagTr v • l), trXL b l (tagTr v₁ • l), tagTr v₂) (STR _ o) (STR _ i) := by
  obtain ⟨a, c, ha, hc, h⟩ := S2 _ _ (split_output ρ b) o ho
  obtain ⟨e, he, h'⟩ := S1 _ _ (split_input ρ b) i hi
  rw [GX b lo vo Lo 0 a ha, GA lo vo Lo 1 c hc, hvo0, hLo0, hvo1, ofFn_of_eq_four (sOf_odd ρ b),
    ofFn_of_eq_two (sOf_even ρ)] at h
  rw [GX b li vi Li 0 e he, hvi0, hLi0, ofFn_of_eq_four (sOf_odd ρ b)] at h'
  refine ⟨?_, ?_⟩
  · rw [h]; simp [crdAt, crdIdx_crd]
  · rw [h']; simp [crdAt, crdIdx_crd]

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a cup at the cut satisfy the condition of the cup** at the transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem cup_pat_cut (b : Bool) (l : J₀) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hvo0 : vo 0 = v₁) (hLo0 : (Lo 0).1 = l) (hvo1 : vo 1 = v₂) (hLo1 : (Lo 1).1 = tagTr v₁ • l) (hvi0 : vi 0 = v)
    (o : WordIdx (QC).dim₀ (WO (.cup b))) (i : WordIdx (QC).dim₀ (WI (.cup b)))
    (ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    CupCond crd (tagTr v, trXL b l (tagTr v₁ • l), trXL (!b) (tagTr v₁ • l) (tagTr v₂ • tagTr v₁ • l)) (STR _ o) (STR _
      i) := by
  obtain ⟨a, c, ha, hc, h⟩ := S2 _ _ (cup_output ρ b) o ho
  obtain ⟨e, he, h'⟩ := S1 _ _ (cup_input ρ b) i hi
  rw [GX b lo vo Lo 0 a ha, GX (!b) lo vo Lo 1 c hc, hvo0, hLo0, hvo1, hLo1, ofFn_of_eq_four (sOf_odd ρ b),
    ofFn_of_eq_four (sOf_odd ρ (!b))] at h
  rw [GA li vi Li 0 e he, hvi0, ofFn_of_eq_two (sOf_even ρ)] at h'
  refine ⟨?_, ?_⟩
  · rw [h]; simp [crdAt, crdIdx_crd]
  · rw [h']; simp [crdAt, crdIdx_crd]

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a cap at the cut satisfy the condition of the cap** at the transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem cap_pat_cut (b : Bool) (l : J₀) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hvi0 : vi 0 = v) (hLi0 : (Li 0).1 = l) (hvi1 : vi 1 = v₁) (hLi1 : (Li 1).1 = tagTr v • l)
    (o : WordIdx (QC).dim₀ (WO (.cap b))) (i : WordIdx (QC).dim₀ (WI (.cap b)))
    (_ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    CapCond crd (trXL b l (tagTr v • l), trXL (!b) (tagTr v • l) (tagTr v₁ • tagTr v • l), tagTr v₂) (STR _ o) (STR _ i)
      := by
  have h := hQ.str_nil ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd _ (cap_output ρ b) o
  obtain ⟨e, e', he, he', h'⟩ := S2 _ _ (cap_input ρ b) i hi
  rw [GX b li vi Li 0 e he, GX (!b) li vi Li 1 e' he', hvi0, hLi0, hvi1, hLi1, ofFn_of_eq_four (sOf_odd ρ b),
    ofFn_of_eq_four (sOf_odd ρ (!b))] at h'
  refine ⟨h, ?_⟩
  rw [h']; simp [crdAt, crdIdx_crd]

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a edge at the cut satisfy the condition of the edge** at the transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem edge_pat_cut (b : Bool) (l : J₀) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hvo0 : vo 0 = v₁) (hLo0 : (Lo 0).1 = l) (hvi0 : vi 0 = v) (hLi0 : (Li 0).1 = l)
    (o : WordIdx (QC).dim₀ (WO (.edge b))) (i : WordIdx (QC).dim₀ (WI (.edge b)))
    (ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    EdgeCond crd (trXL b l (tagTr v • l), trXL b l (tagTr v₁ • l), tagTr v₂) (STR _ o) (STR _ i) := by
  obtain ⟨a, ha, h⟩ := S1 _ _ (edge_output ρ b) o ho
  obtain ⟨e, he, h'⟩ := S1 _ _ (edge_input ρ b) i hi
  rw [GX b lo vo Lo 0 a ha, hvo0, hLo0, ofFn_of_eq_four (sOf_odd ρ b)] at h
  rw [GX b li vi Li 0 e he, hvi0, hLi0, ofFn_of_eq_four (sOf_odd ρ b)] at h'
  refine ⟨?_, ?_⟩
  · rw [h]; simp [crdAt, crdIdx_crd]
  · rw [h']; simp [crdAt, crdIdx_crd]

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a exch at the cut satisfy the condition of the exch** at the transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem exch_pat_cut (ℓ : LineLetter N) (b : Bool) (l : J₀) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ
  → J₀ × J₀)
    (lineR : LineLetter N → Equiv.Perm J₀) (hvo0 : vo 0 = v₁) (hLo0 : (Lo 0).1 = l) (hvi1 : vi 1 = v) (hLi1 : (Li 1).1 =
      lineR ℓ • l)
    (o : WordIdx (QC).dim₀ (WO (.exch ℓ b))) (i : WordIdx (QC).dim₀ (WI (.exch ℓ b)))
    (ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    ExchCond crd (trXL b (lineR ℓ • l) (tagTr v • lineR ℓ • l), trXL b l (tagTr v₁ • l), tagTr v₂) 1 (STR _ o) (STR _ i)
      := by
  obtain ⟨a, c, ha, -, h⟩ := S2 _ _ (exch_output ρ ℓ b) o ho
  obtain ⟨e, e', -, he', h'⟩ := S2 _ _ (exch_input ρ ℓ b) i hi
  rw [GX b lo vo Lo 0 a ha, GL ℓ c, hvo0, hLo0, ofFn_of_eq_four (sOf_odd ρ b), ofFn_of_eq_two (sOf_ofLine ρ ℓ)] at h
  rw [GL ℓ e, GX b li vi Li 1 e' he', hvi1, hLi1, ofFn_of_eq_two (sOf_ofLine ρ ℓ), ofFn_of_eq_four (sOf_odd ρ b)] at h'
  refine ⟨?_, ?_⟩
  · rw [h]; simp [crdAt, crdIdx_crd]
  · rw [h']; simp [crdAt, crdIdx_crd]

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a evenField at the cut satisfy the condition of the evenField** at the
  transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem evenField_pat_cut (r₀ : Fin N) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hvo0 : vo 0 = v₁) (hvi1 : vi 1 = v)
    (o : WordIdx (QC).dim₀ (WO (.evenField r₀))) (i : WordIdx (QC).dim₀ (WI (.evenField r₀)))
    (ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1 (STR _ o) (STR _ i) := by
  obtain ⟨a, ha, h⟩ := S1 _ _ (evenField_output ρ r₀) o ho
  obtain ⟨e, e', -, he', h'⟩ := S2 _ _ (evenField_input ρ r₀) i hi
  rw [GA lo vo Lo 0 a ha, hvo0, ofFn_of_eq_two (sOf_even ρ)] at h
  rw [GL (r₀, false) e, GA li vi Li 1 e' he', hvi1, ofFn_of_eq_two (sOf_ofLine ρ (r₀, false)),
    ofFn_of_eq_two (sOf_even ρ)] at h'
  refine ⟨?_, ?_⟩
  · rw [h]; simp [crdAt, crdIdx_crd]
  · rw [h']; simp [crdAt, crdIdx_crd]

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a oddField at the cut satisfy the condition of the oddField** at the
  transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem oddField_pat_cut (r₀ : Fin N) (b : Bool) (l : J₀) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ →
  J₀ × J₀)
    (hvo0 : vo 0 = v₁) (hLo0 : (Lo 0).1 = l) (hvi1 : vi 1 = v)
    (o : WordIdx (QC).dim₀ (WO (.oddField r₀ b))) (i : WordIdx (QC).dim₀ (WI (.oddField r₀ b)))
    (ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    OddFieldCond crd (tagTr v, trXL b l (tagTr v₁ • l), tagTr v₂) 1 (STR _ o) (STR _ i) := by
  obtain ⟨a, ha, h⟩ := S1 _ _ (oddField_output ρ r₀ b) o ho
  obtain ⟨e, e', -, he', h'⟩ := S2 _ _ (oddField_input ρ r₀ b) i hi
  rw [GX b lo vo Lo 0 a ha, hvo0, hLo0, ofFn_of_eq_four (sOf_odd ρ b)] at h
  rw [GL (r₀, !b) e, GA li vi Li 1 e' he', hvi1, ofFn_of_eq_two (sOf_ofLine ρ (r₀, !b)),
    ofFn_of_eq_two (sOf_even ρ)] at h'
  refine ⟨?_, ?_⟩
  · rw [h]; simp [crdAt, crdIdx_crd]
  · rw [h']; simp [crdAt, crdIdx_crd]

include hgrPt hgrXL hshiftX hgrL in
/-- **The strand lists of a nonzero entry of a oddLeaf at the cut satisfy the condition of the oddLeaf** at the
  transitions
of its slots, when its matrix parts lie in the sets of the ports at the tags of the configuration. -/
theorem oddLeaf_pat_cut (r₀ : Fin N) (b : Bool) (l : J₀) (v v₁ v₂ : Fin d) (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ →
  J₀ × J₀)
    (lineR : LineLetter N → Equiv.Perm J₀) (hvi1 : vi 1 = v) (hLi1 : (Li 1).1 = lineR (r₀, b) • l)
    (o : WordIdx (QC).dim₀ (WO (.oddLeaf r₀ b))) (i : WordIdx (QC).dim₀ (WI (.oddLeaf r₀ b)))
    (_ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    OddLeafCond crd (trXL b (lineR (r₀, b) • l) (tagTr v • lineR (r₀, b) • l), tagTr v₁, tagTr v₂) 1 (STR _ o) (STR _ i)
      := by
  have h := hQ.str_nil ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd _ (oddLeaf_output ρ r₀
    b) o
  obtain ⟨e, e', -, he', h'⟩ := S2 _ _ (oddLeaf_input ρ r₀ b) i hi
  rw [GL (r₀, b) e, GX b li vi Li 1 e' he', hvi1, hLi1, ofFn_of_eq_two (sOf_ofLine ρ (r₀, b)),
    ofFn_of_eq_four (sOf_odd ρ b)] at h'
  refine ⟨h, ?_⟩
  rw [h']; simp [crdAt, crdIdx_crd]

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
