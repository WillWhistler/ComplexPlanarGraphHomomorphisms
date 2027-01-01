module

public import SymPlGH.Paper.Section15CentreHostSelf
public import SymPlGH.Paper.Section15NumberingTriangle

/-!
# The relations of the numbered centre at the centre wire of a component (Lemma 13.19, Lemma 15.17(b))

* `CentreTowerData.stageRelations`: the equality elements satisfy the relations of a list of entries at every stage;
* `FineCut.centreWireRelations`: **the relations of the numbered centre at the centre wire of a component**, with
  the marks, the partial traces and the triangle;
* `CentreTowerData.HostEmbedding.summand_balanced`, `FineCut.summand_balanced`: the summand columns commute with
  the elements of the stage beside the unit of the host in the algebra of the marks, so they are natural for the
  right action of the reference through the host passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace CentreTowerData

variable (D : CentreTowerData)

/-- **The equality elements satisfy the relations of a list of entries at every stage.** -/
theorem stageRelations (n : ℕ) : StageRelations D (D.stage n) where
  comm := D.equal_comm n
  idem := D.equal_idem n
  adj := D.equal_adj n
  tri := D.equal_triangle n
  symm i j := by rw [D.equal_symm n i j]

variable {D}

namespace HostEmbedding

variable (φ : D.HostEmbedding)
include φ

/-- **The summand columns commute with the elements of the stage beside the unit of the host** in the algebra of
the marks: `q_i (t ⊗ v) = (t ⊗ v) q_i`. -/
theorem summand_balanced (n : ℕ) (i : Fin n) (t : Matrix (D.stage n).X Unit ℂ) :
    SymPlGH.Evaluation.Odd.Fine.frobRight (D.stage n).markMul (columnTensor t (D.ℓ₀ D.host).v) *
        (D.stage n).summand i =
      frobeniusLeftAction (D.stage n).markMul (columnTensor t (D.ℓ₀ D.host).v) * (D.stage n).summand i := by
  rw [SymPlGH.Evaluation.Odd.Fine.frobRight_eq_rightAction, rightAction_mul_eq, ← φ.Ψ_extK, φ.summand_eq n i,
    leftAction_transport (φ.markMul_transport n), leftAction_transport (φ.markMul_transport n)]
  congr 1
  rw [← φ.wire_eq i, D.equal_central (n + 1) i.castSucc (Fin.last n), rightAction_mul_eq]

end HostEmbedding

end CentreTowerData

namespace FineCut

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The relations of the numbered centre at the centre wire of a component** (Lemma 13.19,
Lemma 15.17(b)). -/
def centreWireRelations : CentreWireRelations (FineCut.centreWire c) :=
  centreWireRelationsOf c ((FineCut.centreWire c).towerData.stageRelations (FineCut.centreWire c).z)
    ((FineCut.centreWire c).towerData.stageRelations ((FineCut.centreWire c).z + 1))

/-- **The summand columns are natural for the right action of the centre-refined reference** on its opening by the
host. -/
theorem summand_balanced : ∀ i, ∀ T ∈ regularAlg (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.laws,
    (show Matrix ((FineCut.centreWire c).centreRef.X × (FineCut.centreWire c).host.Y)
        ((FineCut.centreWire c).centreRef.X × (FineCut.centreWire c).host.Y) ℂ from
      openedRight (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.η
        ((FineCut.centreWire c).centreRef.c none) T) * (FineCut.centreWire c).summandCol i =
      (T ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
        (FineCut.centreWire c).summandCol i := by
  intro i T hT
  have e1 : openedRight (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.η
      ((FineCut.centreWire c).centreRef.c none) T =
      frobRight (FineCut.centreWire c).centreRef.markMul
        (columnTensor (T * (FineCut.centreWire c).centreRef.η) (FineCut.centreWire c).host.v) := by
    rw [openedRight_eq_rightActM ((FineCut.centreWire c).centreRef.cu none)
      ((FineCut.centreWire c).centreRef.cu' none) (((FineCut.centreWire c).centreRef.letter none).passMul_apply) T]
    exact (((FineCut.centreWire c).centreRef.letter none).opened_frobRight_columnTensor
      (T * (FineCut.centreWire c).centreRef.η)).symm
  have e2 := ((FineCut.centreWire c).centreRef.letter none).opened_leftAction_columnTensor
    (T * (FineCut.centreWire c).centreRef.η)
  rw [PassedAlgebra.leftAction_of_mem hT] at e2
  have K := (centreHostEmbeddingOf c).summand_balanced (FineCut.centreWire c).z i
    (T * (FineCut.centreWire c).centreRef.η)
  dsimp only
  erw [e1, K, e2]
  rfl

end FineCut

end SymPlGH.Paper.Section15
