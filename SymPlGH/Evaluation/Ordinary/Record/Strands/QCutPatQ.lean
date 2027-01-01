module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutPortsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The conditions of the strand lists of the guarded roles at the cut, type Q

See Lemma 17.27.

A matrix part in the set of the ports at a tag has the grade of the tag (`gr₀_port`), when the coordinates of `A` on the
projector of a tag have its grade (`hgrPt`). So the strand lists of the matrix parts of a nonzero entry of a guarded
role sit at the grades of the tags of its ports (`copy_strands_out`, `copy_strands_in`), and they satisfy the condition
of the role when the grades satisfy its law (`copy_pat_cut`): the hypotheses `hpat` of the letters read off the roles.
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

include hgrPt in
/-- **A matrix part of `A` in the set of the ports at a tag has the grade of the tag.** -/
theorem gr₀_port (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (i : Fin ((QC).dim₀ (ρ.letter .even)))
    (hi : QPS len vs Ls m _ i) : (QT).gr₀ _ i = tagTr (vs m) := by
  obtain ⟨b, hb⟩ := hi
  have e := (QT).hgr _ (((QC).sp _).symm (i, b))
  have e' : (QT).gr₀ _ i = (QT).gr₀ _ (((QC).sp _) (((QC).sp _).symm (i, b))).1 :=
    congrArg (fun m => (QT).gr₀ _ m) (congrArg Prod.fst (Equiv.apply_symm_apply ((QC).sp _) (i, b))).symm
  exact e'.trans (e.symm.trans (hgrPt _ _ (hb.2.1 (isSortT_even ρ))))

include hgrPt in
/-- **The strand list of a tuple of two matrix parts of `A` in the sets of the ports** sits at the grades of the tags
of the ports. -/
theorem copy_strands_out (w : List (Fin T.letters)) (hw : w = [ρ.letter .even, ρ.letter .even])
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (o : WordIdx (QC).dim₀ w) (ho : WordIn₀ (QPS len vs Ls) w o) :
    ∃ a b c e : Fin (qCodeN σ' P G' Blk B K), STR w o =
      [crd (tagTr (vs 0), a), crd (tagTr (vs 0), b), crd (tagTr (vs 1), c), crd (tagTr (vs 1), e)] := by
  subst hw
  obtain ⟨h0, h1, -⟩ := ho
  have hs : STR _ o = digits (sOf ρ) _ (trCoord crd ((QT).gr₀ _ o.1) ((QT).tup₀ _ o.1)) ++
      (digits (sOf ρ) _ (trCoord crd ((QT).gr₀ _ o.2.1) ((QT).tup₀ _ o.2.1)) ++ []) := rfl
  rw [hs,
    hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt len vs Ls 0 _ h0,
    hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt len vs Ls 1 _ h1]
  unfold digits trCoord
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ofFn_of_eq_two (sOf_even ρ), ofFn_of_eq_two (sOf_even ρ)]
  exact ⟨_, _, _, _, rfl⟩

include hgrPt in
/-- **The strand list of a matrix part of `A` in the set of the ports** sits at the grade of the tag of the port. -/
theorem copy_strands_in (w : List (Fin T.letters)) (hw : w = [ρ.letter .even])
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (o : WordIdx (QC).dim₀ w) (ho : WordIn₀ (QPS len vs Ls) w o) :
    ∃ a b : Fin (qCodeN σ' P G' Blk B K), STR w o = [crd (tagTr (vs 0), a), crd (tagTr (vs 0), b)] := by
  subst hw
  obtain ⟨h0, -⟩ := ho
  have hs : STR _ o = digits (sOf ρ) _ (trCoord crd ((QT).gr₀ _ o.1) ((QT).tup₀ _ o.1)) ++ [] := rfl
  rw [hs,
    hQ.gr₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt tagTr hgrPt len vs Ls 0 _ h0]
  unfold digits trCoord
  rw [Equiv.symm_apply_apply, ofFn_of_eq_two (sOf_even ρ)]
  exact ⟨_, _, rfl⟩

include hgrPt in
/-- **The strand lists of a nonzero entry of a copy at the cut satisfy the condition of the copy** when its matrix
parts lie in the sets of the ports at the tags of the configuration and the grades satisfy the law of the copy. -/
theorem copy_pat_cut (v v₁ v₂ : Fin d) (hgl : tagTr v = tagTr v₂ * tagTr v₁)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀) (hvo0 : vo 0 = v₁) (hvo1 : vo 1 = v₂) (hvi0 : vi 0 = v)
    (o : WordIdx (QC).dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (i : WordIdx (QC).dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
    (ho : WordIn₀ (QPS lo vo Lo) _ o) (hi : WordIn₀ (QPS li vi Li) _ i) :
    CopyCond crd (tagTr v, tagTr v₁, tagTr v₂) (STR _ o) (STR _ i) := by
  obtain ⟨a, b, c, e, h⟩ := hQ.copy_strands_out ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet
    Pt crd tagTr hgrPt _ (copy_output ρ _ rfl) lo vo Lo o ho
  obtain ⟨a', b', h'⟩ := hQ.copy_strands_in ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet
    Pt crd tagTr hgrPt _ (copy_input ρ _ rfl) li vi Li i hi
  refine ⟨hgl, ?_, ?_⟩
  · rw [h, hvo0, hvo1]
    simp [crdAt, crdIdx_crd]
  · rw [h', hvi0]
    simp [crdAt, crdIdx_crd]

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
