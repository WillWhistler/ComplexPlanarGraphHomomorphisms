module

public import SymPlGH.Problem.Field.FieldCurrentCopiedColumn
public import SymPlGH.Problem.Field.FieldChannelAnchors
public import SymPlGH.Problem.Field.FieldReaderRangeIsometry
public import SymPlGH.Core.ProbeHalfBraidRangeChart

/-!
# The copied colour in the occupied field class

The original column and the chosen class representative differ by
the recorded field phase. Compressing the literal source blocks
therefore retains the copied column in the normalized chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {mass : ℕ}
  (conj : P.field.K →+* P.field.K) (A B : Matrix (Fin q) (Fin q) P.field.K)
  (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "rows" => fieldCurrentHost conj A B f
local notation "X" => FieldReaderClass rows
local notation "V" => fieldRangeInclusion embed rows mass

/-- A normalized class basis vector is the original field reader
column with its phase and positive field-mass root. -/
theorem fieldRangeInclusion_classColumn
    (chart : FieldReaderClassChart conj rows mass) [Fintype X]
    (compatible : ∀ z, embed (conj z) = star (embed z)) (y : Fin q) :
    let v (a : X) : ℂ := if a = fieldReaderClass rows y then 1 else 0
    let root : ℂ := (Real.sqrt (mass : ℝ) : ℂ)
    let phase := embed (fieldReaderPhase conj rows mass y)
    let G := (fieldCurrent (starRingEnd ℂ) (A.map embed) (B.map embed) (embed ∘ f) y).map (starRingEnd ℂ)
    V *ᵥ v = (root⁻¹ * phase) • entries G := by
  intro v root phase G
  have unit : phase * star phase = 1 := by
    have h := congrArg embed (chart.unit y)
    simp only [map_mul,compatible,map_one] at h
    exact h
  funext ⟨x,z⟩
  let c := fieldReaderClass rows y
  have comp : G x z = star (embed (rows y (x,z))) := by
    change star (fieldCurrent (starRingEnd ℂ) (A.map embed) (B.map embed) (embed ∘ f) y x z) =
      star (embed (fieldCurrent conj A B f y x z))
    rw [fieldCurrent_embed embed conj compatible]
  have chosen : (V *ᵥ v) (x,z) = V (x,z) c := by
    change (∑ i, V (x,z) i * if i = c then 1 else 0) = _
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [chosen]
  change root⁻¹ * star (embed (rows (fieldReaderRepresentative rows c) (x,z))) = (root⁻¹ * phase) * G x z
  rw [comp, chart.row y (x,z), map_mul, star_mul]
  calc
    _ = root⁻¹ * (phase * star phase) * star (embed (rows (fieldReaderRepresentative rows c) (x,z))) := by
      rw [unit,mul_one]
    _ = _ := by
      change _ = (root⁻¹ * phase) * (star (embed (rows (fieldReaderRepresentative rows c) (x,z))) * star phase)
      ring

/-- The compressed right passage fixes precisely the copied
probe colour on its corresponding original field class vector. -/
theorem fieldRangeRightPassage_copiedColumn
    (chart : FieldReaderClassChart conj rows mass) [Fintype X]
    (compatible : ∀ z, embed (conj z) = star (embed z)) (order : 0 < q) (positive : 0 < mass)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard) (y j : Fin q) :
    let T := mixedProbePassage (checkerboardSourceCrossing (A.map embed))
      (checkerboardSourceCrossing (B.map embed))
    let v (a : X) : ℂ := if a = fieldReaderClass rows y then 1 else 0
    passageBlock (restrictProbePassage V T) j y *ᵥ v = if j = y then v else 0 := by
  intro T v
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  have basis := fieldRangeInclusion_classColumn conj A B f chart compatible y
  have copy := fieldCurrent_conjugate_copiedColumn_vector hA hB (embed ∘ f) y j
  have raw : passageBlock T j y *ᵥ (V *ᵥ v) = if j = y then (V *ᵥ v) else 0 := by
    rw [basis,Matrix.mulVec_smul,copy]
    split_ifs <;> simp only [smul_zero]
  calc
    _ = Vᴴ *ᵥ (passageBlock T j y *ᵥ (V *ᵥ v)) := by
      rw [restrictProbePassage_block,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    _ = _ := by
      rw [raw]
      split_ifs
      · rw [Matrix.mulVec_mulVec,fieldRangeInclusion_isometry chart embed positive compatible,Matrix.one_mulVec]
      · simp only [Matrix.mulVec_zero]

end SymPlGH.TwoSorted.FieldReaderCycle
