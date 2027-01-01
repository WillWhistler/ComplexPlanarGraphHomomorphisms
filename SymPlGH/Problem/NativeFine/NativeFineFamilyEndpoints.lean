module

public import SymPlGH.Problem.Masked.MaskedFineBraidFamily
public import SymPlGH.Core.Matrix.MatrixBlockCentreGram
public import Mathlib.LinearAlgebra.Matrix.Vec
public import SymPlGH.Problem.Masked.MaskedFineProductCompression
public import SymPlGH.Core.ProjectionProductChart
public import SymPlGH.Problem.FineHostPassageNaturality
public import SymPlGH.Problem.Marked.MarkedFineVacuumCut
public import SymPlGH.Problem.Placed.PlacedFineUniformPair

/-!
# The host square and vacuum on the chosen fine family

Both conclusions use the original fine class charts and
the middle crossing of the host product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S T : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => emb (P.block a b))

/-- The two actual uniform input pairs use the very fine charts
on which the family passages and expectations are defined. -/
theorem paid_uniformFineStates (A : MaskedHadamardClassNumbering H S)
    (B : MaskedHadamardClassNumbering Hᵀ T) (F : NativeNeutralProbeFamily R (FineProbeLabel S T))
    (shore : F.shore = id)
    (sameL : F.chart false = physicalPinChart (leftColourEmbedding q q) * A.fineInclusion)
    (sameR : F.chart true = physicalPinChart (controlEmbedding q q) * B.fineInclusion (P := P.transpose)) :
    ∀ i, let host := neutralChannelWord (F.shore i)
      let J := orderedProductChart (F.chart i) (F.chart i)
      (Matrix.of (fun _ _ => 1) : Matrix (FineProbeLabel S T i × FineProbeLabel S T i) Unit ℂ) ∈
        R.currentCodeMapBank Fin.elim0 host 0 0 emptyPacketChart J := by
  intro i
  cases i
  · have raw := F.wire false
    rw [shore,sameL] at raw
    dsimp only
    rw [shore,sameL]
    let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inl,Sum.inl_injective⟩
    have typed : ∀ i, shoreSide (colour i) = false := fun _ => rfl
    have complete : ∀ x, shoreSide x = false → x ∈ Set.range colour := by
      rintro (x|x) h
      · exact ⟨x,rfl⟩
      · cases h
    exact PlacedFineClassProjection.paid_uniformFinePair A colour typed complete raw
  · have raw := F.wire true
    rw [shore,sameR] at raw
    dsimp only
    rw [shore,sameR]
    let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inr,Sum.inr_injective⟩
    have typed : ∀ i, shoreSide (colour i) = true := fun _ => rfl
    have complete : ∀ x, shoreSide x = true → x ∈ Set.range colour := by
      rintro (x|x) h
      · cases h
      · exact ⟨x,rfl⟩
    exact PlacedFineClassProjection.paid_uniformFinePair B colour typed complete raw

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
