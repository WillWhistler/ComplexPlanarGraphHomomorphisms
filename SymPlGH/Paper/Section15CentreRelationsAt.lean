module

public import SymPlGH.Paper.Section15CentreTowerCorner
public import SymPlGH.Paper.Section15CentreWireEqual
public import SymPlGH.Paper.Section15CentreWire
public import SymPlGH.Paper.Section15CentreRefPasses

/-!
# The relations of the numbered centre at a centre wire (Lemma 15.17(b))

The equality elements of the tower give the equality fields of `CentreWireRelations`, which is then determined by
the relations of the marks and the two trace laws (`CentreWireRelations.ofMarks`); with the image of the corner of
the fine cut they give the fields of `CentreCornerRelations` other than its trace law
(`CentreCornerRelations.ofTrace`). At the
centre wire of a component the fine corner passes the centre's passage through the fine reference
(`FineCut.zRef_passes`), so only the trace law remains (`FineCut.centreCornerRelations`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

/-- **The relations of the numbered centre at the tower from the relations of the marks**: the equality fields
are those of the tower (`FineCentreWire.towerEqual_comm`, `_idem`, `_adj`, `_symm`, `_tri`). -/
def CentreWireRelations.ofMarks
    (q_comm : ∀ i j, towerMark W i * towerMark W j = towerMark W j * towerMark W i)
    (eq_comm : ∀ i j k, towerEqual W i j * towerMark W k = towerMark W k * towerEqual W i j)
    (q_idem : ∀ i, towerMark W i * towerMark W i = towerMark W i)
    (q_adj : ∀ i, (towerMark W i)ᴴ = towerMark W i)
    (q_mul : ∀ i j, i ≠ j → towerMark W i * towerMark W j = towerEqual W i j * towerMark W i)
    (trace_e : ∀ i k : Fin W.z, i < k → ∀ y ∈ Algebra.adjoin ℂ {x | ∃ a b : Fin W.z, a < k ∧ b < k ∧ x = towerEqual W a b},
      (towerEqual W i k * y).trace = (W.z : ℂ)⁻¹ * y.trace)
    (trace_q : ∀ i, ∀ y ∈ Algebra.adjoin ℂ {x | ∃ a b : Fin W.z, x = towerEqual W a b},
      (towerMark W i * y).trace = (W.z : ℂ)⁻¹ * y.trace) :
    CentreWireRelations W where
  eL := towerEqual W
  qL := towerMark W
  e_comm := FineCentreWire.towerEqual_comm W
  q_comm := q_comm
  eq_comm := eq_comm
  e_idem := FineCentreWire.towerEqual_idem W
  e_adj := FineCentreWire.towerEqual_adj W
  e_symm := FineCentreWire.towerEqual_symm W
  e_tri := FineCentreWire.towerEqual_tri W
  q_idem := q_idem
  q_adj := q_adj
  q_mul := q_mul
  trace_e := trace_e
  trace_q := trace_q
  eL_eq _ _ := rfl
  qL_eq _ := rfl

/-- **The relations of the corner at the tower from its trace law**, when the fine corner passes the centre's
passage through the fine reference. -/
theorem CentreCornerRelations.ofTrace (href : PassesCarrier (fineRefMul c) c.R.unitCol W.ref (c.V * c.Vᴴ))
    (htrace : ∀ y ∈ Algebra.adjoin ℂ {x | ∃ a b, x = towerEqual W a b},
      ((chainCorner W ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) * y).trace =
        ((chainCorner W).trace / (Fintype.card W.centreRef.X : ℂ)) * y.trace) :
    CentreCornerRelations W where
  equal_central i j T hT := FineCentreWire.equalElt_central W i j T hT
  equal_pass i j p := FineCentreWire.equalElt_pass W i j p
  chainCorner_passing := _root_.SymPlGH.Paper.Section15.chainCorner_passing W href
  chainCorner_trace := htrace

/-- **The relations of the corner at the centre wire of a component**, from the trace law. -/
theorem FineCut.centreCornerRelations
    (htrace : ∀ y ∈ Algebra.adjoin ℂ {x | ∃ a b, x = towerEqual (FineCut.centreWire c) a b},
      ((chainCorner (FineCut.centreWire c) ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y
        (FineCut.centreWire c).host.Y ℂ)) * y).trace =
        ((chainCorner (FineCut.centreWire c)).trace / (Fintype.card (FineCut.centreWire c).centreRef.X : ℂ)) *
          y.trace) :
    CentreCornerRelations (FineCut.centreWire c) :=
  CentreCornerRelations.ofTrace (FineCut.centreWire c) (FineCut.zRef_passes c) htrace

end SymPlGH.Paper.Section15
