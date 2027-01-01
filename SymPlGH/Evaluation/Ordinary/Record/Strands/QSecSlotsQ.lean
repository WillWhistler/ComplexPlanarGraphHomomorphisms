module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLiveUnitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeGens
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sector of a matrix part of type Q is kept by the moves of the slots

See Lemma 17.27.

The sector of a multiplicity number of the cut is read off the multiplicity entry of the core of a coordinate
(`secOfMultQ`, `secOfMultQ_castSucc`). The sector of the matrix part of a live coordinate of the typed `X` or its dual
is that of the core of the coordinate (`qSecQ_liveSplit`). The moves of the row and column slots keep the core, so the
sector of a matrix part is kept by the moves of the descended slots (`qSecQ_slotQ_set`: the hypothesis `hsec` of the
tables of the guarded roles at the cut).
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

/-- **The sector of a multiplicity entry of a core**: the sector of a multiplicity number, zero at the last entry. -/
def secOfMultQ {K : ℕ} (Mq : QMultCoords K) (k : Fin (K + 1)) : Fin 2 :=
  if h : (k : ℕ) < K then Mq.sec ⟨k, h⟩ else 0

/-- The sector of the earlier multiplicity index `k.castSucc` is `Mq.sec k`. -/
theorem secOfMultQ_castSucc {K : ℕ} (Mq : QMultCoords K) (k : Fin K) : secOfMultQ Mq k.castSucc = Mq.sec k := by
  unfold secOfMultQ
  exact dite_eq_left k.isLt

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ} [NeZero B]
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

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ Notation.GQ
  Notation.GG_2_strands Notation.PΦ_strands Notation.CRow Notation.CCol SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC
  Notation.K₀ Notation.LK Notation.CoreQ

namespace CutGaugeQ

open Classical

variable (hQ : GQ) (hσ : Function.Injective σ') (hlA2 : ∀ l m, lA l m * lA l m = 1)
  (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
include hQ hσ

/-- **The sector of the matrix part of a live coordinate of the typed `X` or its dual** is the sector of the
multiplicity entry of its core. -/
theorem qSecQ_liveSplit (b : Bool) (t : {o // LiveK (P := P) (liveX := liveX) (ρ.letter (.odd b)) o}) :
    hQ.qSecQ ρ σ' hlA2 hlX2 hσ (ρ.letter (.odd b)) (liveSplit K₀ LK (QC) _ t).1 =
      secOfMultQ Mq (CoreQ (ρ.letter (.odd b)) t.1).2.2.2 := by
  obtain ⟨⟨p, c⟩, hu⟩ := (totEquiv P.fibre (someL σ') (ρ.letter (.odd b))).surjective t.1
  have hl := t.2
  rw [← hu, hQ.liveK_tot] at hl
  simp only [mergeAX_X ρ σ' _ _ _ hσ] at hl
  have hs := hQ.qSecQ_sp hlA2 hlX2 hσ b ((liveEnum K₀ LK _).symm t) p c
    ((congrArg Subtype.val (Equiv.apply_symm_apply _ t)).trans hu.symm) hl
  refine hs.trans ?_
  rw [← hu, hQ.coreQ_tot]
  simp only [mergeAX_X ρ σ' _ _ _ hσ]
  exact (secOfMultQ_castSucc Mq _).symm

/-- **A slot keeping the cores keeps the sectors of the matrix parts** of its descent. -/
theorem qSecQ_descend_set (b : Bool) (S : IdxShift (Fin (pdim P.fibre (someL σ') (ρ.letter (.odd b)))) Blk B)
    (hL : ∀ o, LiveK (P := P) (liveX := liveX) (ρ.letter (.odd b)) o ↔ S.live o = true)
    (hD : IdxShift.Descends S (LK (ρ.letter (.odd b))) (liveSplit K₀ LK (QC) (ρ.letter (.odd b))) hL)
    (hS : ∀ o r, CoreQ (ρ.letter (.odd b)) (S.set o r) = CoreQ (ρ.letter (.odd b)) o)
    (β₀ : Fin ((QC).μx (ρ.letter (.odd b)))) (m : Fin ((QC).dim₀ (ρ.letter (.odd b)))) (r : Fin B) :
    hQ.qSecQ ρ σ' hlA2 hlX2 hσ (ρ.letter (.odd b)) ((IdxShift.descend hD β₀).set m r) =
      hQ.qSecQ ρ σ' hlA2 hlX2 hσ (ρ.letter (.odd b)) m := by
  have hκ : ∀ (t : {o // LiveK (P := P) (liveX := liveX) (ρ.letter (.odd b)) o}) (r : Fin B),
      secOfMultQ Mq (CoreQ (ρ.letter (.odd b)) (IdxShift.setL S _ hL t r).1).2.2.2 =
        secOfMultQ Mq (CoreQ (ρ.letter (.odd b)) t.1).2.2.2 := fun t r =>
    congrArg (fun c => secOfMultQ Mq c.2.2.2) (hS t.1 r)
  have hk := IdxShift.descend_keeps hD β₀ (fun t => secOfMultQ Mq (CoreQ (ρ.letter (.odd b)) t.1).2.2.2) hκ m r
  have e1 := hQ.qSecQ_liveSplit hσ hlA2 hlX2 b
    ((liveSplit K₀ LK (QC) (ρ.letter (.odd b))).symm ((IdxShift.descend hD β₀).set m r, β₀))
  have e2 := hQ.qSecQ_liveSplit hσ hlA2 hlX2 b ((liveSplit K₀ LK (QC) (ρ.letter (.odd b))).symm (m, β₀))
  rw [Equiv.apply_symm_apply] at e1 e2
  exact e1.trans (hk.trans e2.symm)

/-- **The sector of a matrix part of type Q is kept by the moves of the slots** (the hypothesis `hsec` of the tables
of the guarded roles at the cut). -/
theorem qSecQ_slotQ_set (b : Bool) (x : Fin T.letters) (h : ActsT ρ x) (m : Fin ((QC).dim₀ x)) (r : Fin B) :
    hQ.qSecQ ρ σ' hlA2 hlX2 hσ x ((hQ.slotQ hσ hlA2 hlX2 b x h).set m r) = hQ.qSecQ ρ σ' hlA2 hlX2 hσ x m := by
  by_cases hX : QIsX ρ x
  · obtain ⟨o, rfl⟩ := hX
    cases b
    · exact hQ.qSecQ_descend_set hσ hlA2 hlX2 o _ (fun _ => Iff.rfl) (hQ.descends_row hσ hlA2 hlX2 _ h)
        (cutRow_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h)
        (hQ.bit₀ hσ hlA2 hlX2 _) m r
    · exact hQ.qSecQ_descend_set hσ hlA2 hlX2 o _ (fun _ => Iff.rfl) (hQ.descends_col hσ hlA2 hlX2 _ h)
        (cutCol_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) _ h)
        (hQ.bit₀ hσ hlA2 hlX2 _) m r
  · exact (hQ.qSecQ_eq_zero ρ σ' hlA2 hlX2 hσ x _ hX).trans (hQ.qSecQ_eq_zero ρ σ' hlA2 hlX2 hσ x m hX).symm

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
