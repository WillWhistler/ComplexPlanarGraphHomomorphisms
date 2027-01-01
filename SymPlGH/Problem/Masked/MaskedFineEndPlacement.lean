module

public import SymPlGH.Problem.Masked.MaskedFineEndInclusion
public import SymPlGH.Problem.Marked.MarkedFineSourceStar
public import SymPlGH.Problem.CurrentCodeMapBank

/-!
# Place the fine code in the original charged endomorphism word

The signed star has one exposed neutral input. The original
paid fine projector and both charged mask wires restrict its
exact table, with the class factor retained.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding leftColourEmbedding_complete controlEmbedding controlEmbedding_complete)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)
local notation "cur[" x "]" => (fun _ : Fin 1 => (x : R.PortCurrent))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)

variable {C : MaskedHadamardClassNumbering
  (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S}

private theorem sourceStar_fullTable (M : MarkedMirrorPlacement R) (p : R.PortCurrent) (grade : p.2 = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b))) :
    let H : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun x y => emb (P.block x y)
    (markedFineSourceStar M p grade).table.map emb =
      orderedProductChart K K * MaskedDoubleHadamardForm.sourceStarMatrix H * Lᴴ := by
  intro H
  let left := leftColourEmbedding q q
  let right := controlEmbedding q q
  let G := markedFineSourceStar M p grade
  let T := MaskedDoubleHadamardForm.sourceStarMatrix H
  have raw : (G.table.submatrix (returnAppendPins right right) left).map emb = emb 1 • T := by
    ext ⟨a,b⟩ x
    change emb (G.table (Fin.append (fun _ : Fin 1 => Sum.inr a) (fun _ : Fin 1 => Sum.inr b))
      (fun _ => Sum.inl x)) = emb 1 * (H x a * star (H x b))
    rw [show G = markedFineSourceStar M p grade from rfl, markedFineSourceStar_table, map_mul, edge,
      map_one, one_mul]
    rfl
  have full := G.table_map_numberedSupport left (returnAppendPins right right)
    leftColourEmbedding_complete (returnAppendPins_complete right right controlEmbedding_complete
      controlEmbedding_complete) emb T 1 raw
  simpa only [physicalPinChart_returnAppendPins, map_one, one_smul, left, right, T, G] using full

namespace PlacedFineClassProjection

/-- The fine endomorphism inclusion is paid up to its explicit
class-size factor on the same original two signed mask wires. -/
theorem paid_scaledFineSourceEndInclusion (Q : PlacedFineClassProjection R C)
    (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard (Matrix.of fun a b : Fin q => emb (P.block a b)))
    (M : MarkedMirrorPlacement R) (p : R.PortCurrent) (grade : p.2 = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (wire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs cur[p] cur[p]
      (K * C.referenceMaskInclusion) (K * C.referenceMaskInclusion))
    (dualWire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs cur[-p] cur[-p]
      (K * C.referenceMaskInclusion) (K * C.referenceMaskInclusion)) :
    let JL := L * C.fineInclusion
    let JR := K * C.referenceMaskInclusion
    MaskedDoubleHadamardForm.referenceSourceEndScale C • F.referenceSourceEndInclusion ∈
      R.currentCodeMapBank ls (Fin.append rs rs) cur[0] (Fin.append cur[p] cur[-p])
        JL (orderedProductChart JR JR) := by
  intro JL JR
  let E := C.referenceMaskInclusion
  let T := MaskedDoubleHadamardForm.sourceStarMatrix (Matrix.of fun a b : Fin q => emb (P.block a b))
  have enter : C.fineInclusion ∈ R.currentCodeMapBank ls ls cur[0] cur[0] JL L :=
    ⟨Q.rectangular, Q.scalar⁻¹, inv_ne_zero Q.scalarLive,
      by rw [Q.rectangular_table, show JL = L * C.fineInclusion from rfl, Matrix.mul_assoc]⟩
  let G := markedFineSourceStar M p grade
  have raw : T ∈ R.currentCodeMapBank ls (Fin.append rs rs) cur[0] (Fin.append cur[p] cur[-p])
      L (orderedProductChart K K) :=
    ⟨G, 1, one_ne_zero, by simpa only [map_one, one_smul, G, T] using sourceStar_fullTable M p grade edge⟩
  have cut (d : R.PortCurrent) (w : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs cur[d] cur[d] JR JR) :
      Eᴴ ∈ R.currentCodeMapBank rs rs cur[d] cur[d] K JR := by
    obtain ⟨W,s,live,read⟩ := w
    refine ⟨W,s,live,?_⟩
    rw [read, Matrix.mul_one, show JR = K * E from rfl, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have first := R.currentCodeMapBank_series (by convert physicalPinChart_isometry (leftColourEmbedding q q)) enter raw
  have last := R.currentCodeMapBank_series (by convert orderedProductChart_isometry K K kIso kIso) first
    (R.currentCodeMapBank_parallel (cut p wire) (cut (-p) dualWire))
  rw [← Matrix.conjTranspose_kronecker] at last
  exact F.sourceStarMatrix_compress hadamard ▸ last

end PlacedFineClassProjection
end SymPlGH.TwoSorted
