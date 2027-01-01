module

public import SymPlGH.Evaluation.Odd.Fine.ReaderMerge
public import SymPlGH.Evaluation.Odd.Fine.FineCopy
public import SymPlGH.Even.Direct.Even.EvenRouteFrameProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader of a fine strand as a palette member (Section 15)

See Section 15.

The reader of the atoms of a maximal fine code on its strand, `(x, y) ↦ (P_x)_(y', y)`, is a member at the
atom chart beside the strand chart, up to the atom length (`readerMat_port_mem`): the atom chart entered
into the pair beside the strand, then the second strand of the pair capped with the strand.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Even.Record
open scoped Kronecker
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- The contraction of the second strand of a pair with a strand. -/
def pairContract (Y : Type) [DecidableEq Y] : Matrix Y ((Y × Y) × Y) ℂ :=
  Matrix.of fun y' q => if q.1.1 = y' ∧ q.1.2 = q.2 then 1 else 0

namespace FineCodeData

variable (d : FineCodeData X CR CL)


/-- The pair contraction lies in the current code map bank. -/
theorem pairContract_mem (b : Bool) :
    pairContract (FineProbeLabel S T b) ∈ X.palette.currentCodeMapBank
      (Fin.append (neutralChannelWord (d.F.shore b)) (fun _ : Fin 1 => d.F.shore b)) (fun _ : Fin 1 => d.F.shore b)
      (Fin.append (0 : Fin 2 → X.palette.PortCurrent) 0) 0
      (orderedProductChart (orderedProductChart (d.F.chart b) (d.F.chart b)) (d.F.chart b)) (d.F.chart b) := by
  have cap := X.adjoint_closed (d.strandCup_mem b)
  have h1 := X.palette.currentCodeMapBank_parallel (d.F.wire b) cap
  have h1' : ((1 : Matrix (FineProbeLabel S T b) (FineProbeLabel S T b) ℂ) ⊗ₖ
        (coordinateCupColumn : Matrix (FineProbeLabel S T b × FineProbeLabel S T b) Unit ℂ)ᴴ) ∈
      X.palette.currentCodeMapBank
        (Fin.append (fun _ : Fin 1 => d.F.shore b)
          (Fin.append (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b)))
        (Fin.append (fun _ : Fin 1 => d.F.shore b) Fin.elim0)
        (Fin.append (0 : Fin 1 → X.palette.PortCurrent) (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0))
        (Fin.append (0 : Fin 1 → X.palette.PortCurrent) Fin.elim0)
        (orderedProductChart (d.F.chart b) (orderedProductChart (d.F.chart b) (d.F.chart b)))
        (orderedProductChart (d.F.chart b) emptyPacketChart) := by
    rw [zeroAppend_currents 1 1]
    exact h1
  have h2 := X.palette.currentCodeMapBank_assocInputLeft h1'
  have hU := bank_emptyInputRight (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → X.palette.PortCurrent)
    (d.F.wire b)
  have h3 := X.palette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.F.isometry b) (emptyChart_iso (q := q)) <;> rfl) h2 hU
  rw [zeroAppend_currents 1 1] at h3
  convert h3 using 1
  ext y' ⟨⟨y1, y2⟩, y⟩
  simp [pairContract, Matrix.kroneckerMap_apply, coordinateCupColumn, Matrix.one_apply,
    Matrix.conjTranspose_apply, Equiv.prodAssoc]
  by_cases h1 : y1 = y'
  · subst h1
    by_cases h2 : y2 = y <;> simp [h2]
  · have h1' : ¬y' = y1 := fun h => h1 h.symm
    by_cases h2 : y2 = y <;> simp [h1, h1', h2]

/-- **The reader of the atoms on the strand is a member at the atom chart beside the strand chart**, up to the
atom length. -/
theorem readerMat_port_mem (b : Bool) :
    codeReaderMat (d.strandReader b) ∈ X.palette.ScaledMem
      (Fin.append (neutralChannelWord (d.F.shore b)) (fun _ : Fin 1 => d.F.shore b)) (fun _ : Fin 1 => d.F.shore b)
      (Fin.append (0 : Fin 2 → X.palette.PortCurrent) 0) 0
      (orderedProductChart (orderedProductChart (d.F.chart b) (d.F.chart b) * d.B b) (d.F.chart b))
      (d.F.chart b) := by
  have h1 := X.palette.currentCodeMapBank_parallel (d.code_enter b) (d.F.wire b)
  have h2 := X.palette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.pairChart_iso b) (d.F.isometry b)) h1 (d.pairContract_mem b)
  set α := (d.D b).atomColumnLength (d.root b)
  have αLive : α ≠ 0 := (d.D b).atomColumnLength_ne_zero (d.root b)
  have e : pairContract (FineProbeLabel S T b) * (d.B b ⊗ₖ (1 : Matrix (FineProbeLabel S T b) (FineProbeLabel S T b) ℂ)) =
      α⁻¹ • codeReaderMat (d.strandReader b) := by
    ext y' ⟨x, y⟩
    simp only [pairContract, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Matrix.one_apply, codeReaderMat, Matrix.smul_apply, smul_eq_mul, B, SplitExpectationModel.uniformAtomChart,
      SplitExpectationModel.atomColumnMatrix, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    rfl
  rw [e] at h2
  exact ⟨α⁻¹, inv_ne_zero αLive, h2⟩

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
