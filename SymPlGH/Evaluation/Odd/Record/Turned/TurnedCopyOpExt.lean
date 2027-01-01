module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpLand
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpProj
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaderCopy

/-!
# The left turned actions of the cut units, extended by the identity of `dᵛ`, on the range of a cut reader
(Lemma 15.17)

Lemma 15.17.

The range of the cut reader of a selected piece is a copy on the pair word `[d, dᵛ]`, where the left turned action of
a cut unit acts through its value `T` on `d` extended by the identity of `dᵛ` (`leftExtOp`). The extension is
multiplicative, additive and unital (`leftExtOp_mul`, `leftExtOp_sum`, `leftExtOp_one`), so the block laws of the
values pass to the extensions: on a copy lying over their sum, or under one block, the extended values are idempotent,
pairwise orthogonal and complete (`RecordDatum.RecordVacua.turnedSideR_extLaws`,
`RecordDatum.RecordVacua.turnedSideR_extLaws_proj`, `RecordDatum.RecordVacua.turnedSideR_extScalarLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section LeftExt

variable {Λ Y Z : Type} [Fintype Λ] [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- **The extension by the identity is multiplicative.** -/
theorem leftExtOp_mul (T T' : Matrix (Λ × Y) (Λ × Y) ℂ) :
    leftExtOp Z T * leftExtOp Z T' = leftExtOp Z (T * T') := by
  ext ⟨l, y, z⟩ ⟨l', y', z'⟩
  simp only [leftExtOp, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp

/-- **The extension by the identity is additive.** -/
theorem leftExtOp_sum {ι : Type} [Fintype ι] (T : ι → Matrix (Λ × Y) (Λ × Y) ℂ) :
    leftExtOp Z (∑ k, T k) = ∑ k, leftExtOp Z (T k) := by
  ext p q
  simp only [leftExtOp, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The extension of zero is zero. -/
theorem leftExtOp_zero : leftExtOp Z (0 : Matrix (Λ × Y) (Λ × Y) ℂ) = 0 := by
  ext p q
  simp [leftExtOp]

/-- **Values composing as the blocks have extensions composing as the blocks**, with the extended sum. -/
theorem extLaws_of_mat {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → Matrix (Λ × Y) (Λ × Y) ℂ)
    (hM : ∀ i k, M k * M i = if i = k then M i else 0) :
    ∀ i k, leftExtOp Z (M k) * leftExtOp Z (M i) = if i = k then leftExtOp Z (M i) else 0 := by
  intro i k
  rw [leftExtOp_mul, hM]
  split_ifs
  · rfl
  · exact leftExtOp_zero

end LeftExt

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The value at the unit of a finite sum of opened maps is the sum of the values. -/
theorem unitValC_finsum {ι : Type} [Fintype ι] {u v : List (Fin R.letters)} (f : ι → R.OMap u v) :
    R.unitValC laws (∑ i, f i) = ∑ i, R.unitValC laws (f i) := by
  ext p q
  simp only [unitValC, atUnit, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum, map_sum]
  exact Finset.sum_comm

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The extended left turned actions beside the cut units on a copy under one block** (Lemma 15.17): if
the actions of the cut units through `ξ G` compose as the blocks and the extended value at `k₀` fixes the copy, every
extended value acts on it as `[k = k₀]`, and they are idempotent, pairwise orthogonal and complete there. -/
theorem turnedSideR_extScalarLaws (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) [Fintype (X.ι v)]
    [DecidableEq (X.ι v)] (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : ∀ k, R.OBimod laws (X.Q v k))
    (hblk : ∀ i k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) ≫
        copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      if i = k then copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) else 0)
    {m : Type} (V : Matrix (R.Reg × (WordIdx R.letterDim [d] × WordIdx R.letterDim [R.dual d])) m ℂ) (k₀ : X.ι v)
    (hV : leftExtOp (WordIdx R.letterDim [R.dual d])
      (R.unitValC laws (stateActO laws (ocomp laws (X.Q v k₀) (X.unit v)) (X.turnedSideR B ξ v k₀ hH))) * V = V) :
    let M := fun k => leftExtOp (WordIdx R.letterDim [R.dual d])
      (R.unitValC laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)))
    (∀ k, M k * V = (if k = k₀ then (1 : ℂ) else 0) • V) ∧ (∀ k, M k * (M k * V) = M k * V) ∧
      (∀ i k, i ≠ k → M i * (M k * V) = 0) ∧ ∑ k, M k * V = V := by
  intro M
  have hA : ∀ k, R.OBimod laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) :=
    fun k => obimod_stateActO (obimod_ocomp (hq k) hu) (obimod_turnedSideR hB ξ v k hH)
  have hw := fun k => wordRd_stateActO_turnedSideR hX hB ξ v k hH hu (hq k)
  have hL := matLaws_of_blocks (laws := laws)
    (fun k => stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) hA
    (fun i k => by rw [hw i, hw k, hblk])
  exact scalarLaws_of_land M (extLaws_of_mat _ hL) V k₀ hV

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
