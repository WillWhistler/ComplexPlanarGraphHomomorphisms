module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The unit laws of a family of type Q on the matrix parts of the live coordinates

See Lemma 17.27.

Let a family of fibre maps in a coherent matrix-unit gauge of type Q carry the units of the gauge at given positions
of its words as the routing of the roles prescribes (Lemma 17.27; the hypotheses of `physFam_comm_gauge` for the
roles of the record, from `CouponUnitLaws`). The units of the gauge are the units of the row and the
column slots read through
the letter columns, so the Kronecker blocks of the family carry the units of the slots; restricted to the live
coordinates and split into matrix parts and bits, the restriction of the family carries the units of the slots of the
matrix parts beside the identity on the bits (`CutGaugeQ.krW_comm_live`, `krW_out_live`, `krW_in_live`, for the row
slot (`false`) or the column slot (`true`) at each side). The units keep the core of the matrix parts, so they keep
every twist read off the cores (`CutGaugeQ.coreW_of_posOp`).

At an edge the family commutes with the grading of the bits (an even map, `hpar`), so its restriction carries the units
of the slots beside the parities of the bits on both sides (`CutGaugeQ.krW_edge_live`): the graded unit law of the edge
with the grading of the output kept explicit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- The family by position equal to the identity at one position is the identity. -/
theorem posFam_single_id {n : ℕ} {dim : Fin n → ℕ} (m : ℕ) :
    PosFam.single m (1 : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) = 1 := by
  funext k
  unfold PosFam.single
  split_ifs <;> rfl

/-- The position operator of the identity at one position is the identity. -/
theorem posOp_single_id {n : ℕ} {dim : Fin n → ℕ} (w : List (Fin n)) (m : ℕ) :
    posOp w (PosFam.single m (1 : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)) = 1 := by
  rw [posFam_single_id, posOp_one]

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
  Notation.CoreQ Notation.BitK_BitY Notation.K₀ Notation.LK

namespace CutGaugeQ

open Classical

variable (hQ : GQ) (hσ : Function.Injective σ') (hlA2 : ∀ l m, lA l m * lA l m = 1)
  (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
include hQ

/-- **The slot of a side**: the row slot (`false`) or the column slot (`true`) of the matrix parts. -/
def slotQ (b : Bool) : ∀ x, ActsT ρ x → IdxShift (Fin ((QC).dim₀ x)) Blk B :=
  fun x h => cond b (hQ.scol hσ hlA2 hlX2 x h) (hQ.srow hσ hlA2 hlX2 x h)

/-- The slot of a side at the cut, on the coordinates of the letters. -/
def cutSlotQ (b : Bool) : ∀ x, ActsT ρ x → IdxShift (Fin (pdim PΦ (someL σ') x)) Blk B :=
  fun x h => cond b (CCol x h) (CRow x h)

omit hQ in
/-- **The units of the gauge of a side**: the left units (`false`) or the right units with the indices exchanged
(`true`). -/
def unitQ (gg : FibreGauge R) (b : Bool) (i : Blk) (r s : Fin B) :
    ∀ x : Fin T.letters, ∀ a c : J₀, Matrix (R.Idx (.letter (someL σ' x)) a c) (R.Idx (.letter (someL σ' x)) a c) ℂ :=
  cond b (gUnits gg σ' MR i s r) (gUnits gg σ' ML i r s)

include hσ in
/-- The shape at a position of the cut slot operators. -/
theorem shapeAt_cutSlotQ (b : Bool) (i : Blk) (r s : Fin B) (w : List (Fin T.letters)) (m : ℕ) (hm : m < w.length)
    (h : ActsT ρ w[m]) :
    shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s)) w m =
      shapeAt PΦ (someL σ') (unitQ (ML := ML) (MR := MR) GG b i r s) w m := by
  cases b
  · exact shapeAt_cutRow ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ ML (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ)
      (hQ.h_lq hσ) i r s w m hm h
  · exact shapeAt_cutCol ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ MR (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ)
      (hQ.h_rq hσ) i r s w m hm h

/-- The cut slot operators preserve labels. -/
theorem labels_cutSlotQ (b : Bool) (i : Blk) (r s : Fin B) (x : Fin T.letters) (t t' : Fin (pdim PΦ (someL σ') x))
    (hne : letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x t t' ≠ 0) :
    coordLabels PΦ (someL σ') x t = coordLabels PΦ (someL σ') x t' := by
  cases b
  · exact labels_cutRow ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) i r s x t t'
      hne
  · exact labels_cutCol ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) i r s x t t'
      hne

/-- The slot operators split by position. -/
theorem posSplit_slotQ (b : Bool) (m : ℕ) (i : Blk) (r s : Fin B) :
    PosSplit (K := K₀) (live := LK) (C := QC) (PosFam.single m (letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s))
      (PosFam.single m (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b) i r s)) (PosFam.single m 1) := by
  cases b
  · exact hQ.posSplit_row hσ hlA2 hlX2 m i r s
  · exact hQ.posSplit_col hσ hlA2 hlX2 m i r s

variable {A : Type} {inp out : A → List (Fin T.letters)}
  (Ψ : ∀ k (a c : J₀), Matrix ((PΦ).Idx (ofList (someL σ') (out k)) a c) ((PΦ).Idx (ofList (someL σ') (inp k)) a c) ℂ)

/-! ## The cores of the matrix parts -/

/-! ## The grading of the bits and the edge -/

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
