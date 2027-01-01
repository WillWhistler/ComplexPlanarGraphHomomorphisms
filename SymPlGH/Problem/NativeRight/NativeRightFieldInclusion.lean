module

public import SymPlGH.Problem.NativeField.NativeFieldDecoderFactor
public import SymPlGH.Core.BalancedCarrierMultiplication
public import SymPlGH.Problem.Native.NativeLeftPowerGram

/-!
# Read the actual right field in its occupied chart

Summing the old reader over one left colour recovers the original
field. The class representative equation therefore gives the
occupied vector of the unchanged marked point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition Matrix
open scoped Matrix Classical BigOperators

variable {q period mass : ℕ} {P : Presentation q q}
  (conj : P.field.K →+* P.field.K) (f : Fin q → P.field.K) (a b : Fin period)
  (chart : FieldReaderClassChart conj (rightRequestedRows conj f a b) mass)
  [Fintype (FieldReaderClass (rightRequestedRows conj f a b))]

local notation "read" => P.field.complexEmbedding
local notation "rows" => rightRequestedRows conj f a b
local notation "X" => FieldReaderClass rows

/-- The original marked state's coefficients at the fixed original
class representatives, with the positive chart length restored. -/
def rightFieldOccupiedVector : X → ℂ :=
  fun c => balancedCopyScale chart.width * read (f (fieldReaderRepresentative rows c))

omit [Fintype (FieldReaderClass rows)] in
private theorem fieldReader_sumAt
    (compatible : ∀ z, read (conj z) = star (read z))
    (hadamardA : (leftPowerSourceMatrix read a.val).IsHadamard)
    (hadamardB : (leftPowerSourceMatrix read b.val).IsHadamard)
    (j x : Fin q) :
    (∑ z : Fin q, read (rows j (x,z))) = read (f j) := by
  let _ : Nonempty (Fin q) := ⟨j⟩
  let A : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun i k => P.block i k ^ a.val
  let B : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun i k => P.block i k ^ b.val
  have aRead : A.map read = leftPowerSourceMatrix read a.val := rfl
  have bRead : B.map read = leftPowerSourceMatrix read b.val := rfl
  simp_rw [show ∀ z, read (rows j (x,z)) =
      fieldCurrent (starRingEnd ℂ) (A.map read) (B.map read) (read ∘ f) j x z from
    fun z => fieldCurrent_embed read conj compatible A B f j x z]
  exact fieldCurrent_rowSum _ _ _ (bRead ▸ hadamardB) (aRead ▸ hadamardA) j x

/-- The occupied chart sends its original marked point to the
original field vector, including all zero entries. -/
theorem fieldClassInclusion_mulVec_rightField
    (compatible : ∀ z, read (conj z) = star (read z))
    (hadamardA : (leftPowerSourceMatrix read a.val).IsHadamard)
    (hadamardB : (leftPowerSourceMatrix read b.val).IsHadamard) :
    fieldClassInclusion chart read *ᵥ rightFieldOccupiedVector conj f a b chart = read ∘ f := by
  funext j
  let c := fieldReaderClass rows j
  let h := fieldReaderRepresentative rows c
  let s := balancedCopyScale chart.width
  let ph := read (fieldReaderPhase conj rows mass j)
  have fieldRatio : read (f j) = ph * read (f h) := by
    calc
      _ = ∑ z, read (rows j (j,z)) := (fieldReader_sumAt conj f a b compatible hadamardA hadamardB j j).symm
      _ = ∑ z, ph * read (rows h (j,z)) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [chart.row j (j,z),map_mul]
      _ = _ := by rw [← Finset.mul_sum,fieldReader_sumAt conj f a b compatible hadamardA hadamardB h j]
  change (∑ k : X, fieldClassInclusion chart read j k *
    rightFieldOccupiedVector conj f a b chart k) = read (f j)
  simp only [fieldClassInclusion,classDecoder,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,rightFieldOccupiedVector]
  rw [fieldRatio]
  change (s⁻¹ * ph) * (s * read (f h)) = ph * read (f h)
  rw [show (s⁻¹ * ph) * (s * read (f h)) = (s⁻¹*s) * (ph * read (f h)) by ring,
    inv_mul_cancel₀ (balancedCopyScale_ne_zero _ chart.width_pos),one_mul]

end SymPlGH.TwoSorted.FieldReaderCycle
