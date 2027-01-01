module

public import SymPlGH.Problem.Field.FieldRangeCopiedColumn

/-!
# The original mixed passage through a one-class field

When all original field columns belong to one class, the copied
column itself spans the selected range at each probe colour.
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

/-- The actual copied field column makes the entire one-class
range invariant under each individual mixed probe block. -/
theorem fieldRange_keeps_of_oneClass
    (chart : FieldReaderClassChart conj rows mass) [Fintype X] [Subsingleton X]
    (compatible : ∀ z, embed (conj z) = star (embed z)) (order : 0 < q)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard) :
    let D := mixedProbePassage (checkerboardSourceCrossing (A.map embed)) (checkerboardSourceCrossing (B.map embed))
    ∀ j i (v : X → ℂ), ∃ w, passageBlock D j i *ᵥ (V *ᵥ v) = V *ᵥ w := by
  intro D j i v
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  let a := fieldReaderClass rows i
  let e (b : X) : ℂ := if b = a then 1 else 0
  let t := (Real.sqrt (mass : ℝ) : ℂ)⁻¹ * embed (fieldReaderPhase conj rows mass i)
  let F := (fieldCurrent (starRingEnd ℂ) (A.map embed) (B.map embed) (embed ∘ f) i).map (starRingEnd ℂ)
  have expand : v = v a • e := by
    funext b
    rw [Subsingleton.elim b a]
    simp only [e,Pi.smul_apply,smul_eq_mul,ite_true,mul_one]
  have col : V *ᵥ e = t • entries F := fieldRangeInclusion_classColumn conj A B f chart compatible i
  have physical : V *ᵥ v = (v a * t) • entries F := by
    nth_rw 1 [expand]
    rw [Matrix.mulVec_smul,col,smul_smul]
  have copied : passageBlock D j i *ᵥ entries F = if j = i then entries F else 0 :=
    fieldCurrent_conjugate_copiedColumn_vector hA hB (embed ∘ f) i j
  refine ⟨if j = i then v else 0,?_⟩
  first | rw [physical,Matrix.mulVec_smul,copied] | (rw [physical]; dsimp only; rw [Matrix.mulVec_smul, copied])
  split_ifs
  · rw [physical]
  · simp only [smul_zero,Matrix.mulVec_zero]

end SymPlGH.TwoSorted.FieldReaderCycle
