module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutKeepsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The units of the slots at the cut commute with the projectors of the tags, type Q

See Lemma 17.27.

The units of the slots of a coordinate move only within the coordinates of its core. So they commute with the diagonal
projectors of the tags and the grade projectors in the gauge whenever the tag of a coordinate is a function of its
core, and on a typed `X` with its projectors when they commute with them (`cutSlotQ_comm_gaugePt`,
`cutSlotQ_comm_gaugePg`): the hypotheses `hcP`, `hcPg` of the unit laws of a configured family (`krW_comm_live_cfg`).
The tags of the gauge at the cut are functions of the cores (`hfam_cutFam`).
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

open scoped Notation.GG_2_strands Notation.PG Notation.QTup Notation.TupQ Notation.CRow Notation.CCol

variable (hσ : Function.Injective σ')

/-- **The units of the slots keep every function of the cores.** -/
theorem cutSlotQ_core_set (b : Bool) (x : Fin T.letters) (h : ActsT ρ x) (t : Fin (pdim PG (someL σ') x)) (r : Fin B) :
    coreT P GG σ' FamQ BlkQ MultQ x ((hQ.cutSlotQ hσ b x h).set t r) = coreT P GG σ' FamQ BlkQ MultQ x t := by
  cases b
  · exact cutRow_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) x h t r
  · exact cutCol_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) x h t r

variable {Gq : Type} {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] {d : ℕ}
  (famG : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y) (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (ptX : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (hfam : ∀ x (_ : ActsT ρ x) (t t' : Fin (pdim PG (someL σ') x)),
    coreT P GG σ' FamQ BlkQ MultQ x t = coreT P GG σ' FamQ BlkQ MultQ x t' →
      famT P GG σ' famG x t = famT P GG σ' famG x t')

include hfam in
/-- The units of the slots keep the tags of the coordinates. -/
theorem famT_cutSlotQ_set (b : Bool) (x : Fin T.letters) (h : ActsT ρ x) (t : Fin (pdim PG (someL σ') x))
    (r : Fin B) : famT P GG σ' famG x ((hQ.cutSlotQ hσ b x h).set t r) = famT P GG σ' famG x t :=
  hfam x h _ _ (hQ.cutSlotQ_core_set ρ σ' hσ b x h t r)

include hfam in
open Classical in
/-- **The units of the slots commute with the projectors of the tags in the gauge** when the tags are functions of the
cores and the units commute with the projectors of a typed `X`. -/
theorem cutSlotQ_comm_gaugePt (b : Bool) (i : Blk) (r s : Fin B)
    (hX : ∀ o v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s (ρ.letter (.odd o)) * ptX (ρ.letter (.odd o)) v =
      ptX (ρ.letter (.odd o)) v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s (ρ.letter (.odd o)))
    (x : Fin T.letters) (v : Fin d) :
    letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * gaugePt ρ P GG σ' famG tagIx ptX x v =
      gaugePt ρ P GG σ' famG tagIx ptX x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x := by
  by_cases hx : ∃ o, ρ.letter (.odd o) = x
  · obtain ⟨o, rfl⟩ := hx
    rw [gaugePt_odd]
    exact hX o v
  · push Not at hx
    rw [gaugePt_of_ne ρ P GG σ' famG tagIx ptX hx v]
    by_cases h : ActsT ρ x
    · rw [letterOps_acts ρ P GG σ' _ i r s x h]
      exact IdxShift.op_comm_diagonal _ (fun t => famT P GG σ' famG x t)
        (hQ.famT_cutSlotQ_set ρ σ' hσ famG hfam b x h)
        (fun g => if IsSortT ρ x then (if g = tagIx x v then 1 else 0) else 1) i r s
    · rw [letterOps_not_acts ρ P GG σ' _ i r s x h, Matrix.one_mul, Matrix.mul_one]

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
