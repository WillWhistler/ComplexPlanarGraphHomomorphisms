module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergePoints
public import SymPlGH.Core.RawMergesNewWirePoint

/-!
# The adjoints of the raw merges carry the points of the first pair to the slots of its position (Lemma 15.17)

Lemma 15.17 (the copies of the old frame at the position pairs), Lemma 13.19.

* `rawAdjoinedMergeOn_adjoint_mulVec_first`: **the adjoint of the raw merge of `p + 1` pairs carries the point `t` at
  the first slot of the first pair to the point `t` at the slot of sort `false` of its position pair, and the point at
  the second slot to the slot of sort `true`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "RM" => rawPairMerges (n := O.n) F.fR F.fR_square F.fR_braid

/-- **The adjoint of the raw merge carries the points of the first pair to the slots of its position pair.** -/
theorem rawAdjoinedMergeOn_adjoint_mulVec_first (p : ℕ) (c : Fin (p + 1) → PositionPair F O) (t : F.Pt) :
    (rawAdjoinedMergeOn F O (p + 1) c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O (p + 1)) ⟨O.n + 2, by omega⟩ t =
      tupSlotPoint F O.sort (pairSlots F O (c 0)).1 t ∧
    (rawAdjoinedMergeOn F O (p + 1) c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O (p + 1)) ⟨O.n + 3, by omega⟩ t =
      tupSlotPoint F O.sort (pairSlots F O (c 0)).2 t := by
  have hsec := (rawPairMerges_exchangeCopy F O (p + 1) c).sector
  have hsec' : F.sortProjection O.sort * (RM (p + 1) fun j => pairSlots F O (c j))ᴴ =
      (RM (p + 1) fun j => pairSlots F O (c j))ᴴ * F.sortProjection (adjoinedSort F O (p + 1)) := by
    have h := congrArg conjTranspose hsec
    have hP : ∀ {N : ℕ} (s : Fin N → Bool), (F.sortProjection s)ᴴ = F.sortProjection s := by
      intro N s
      rw [← F.sectorMat_range, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_mul, conjTranspose_mul, hP, hP] at h
    exact h
  have hM : (F.sectorMat O.sort)ᴴ * ((RM (p + 1) fun j => pairSlots F O (c j))ᴴ *
      F.sectorMat (adjoinedSort F O (p + 1))) * (F.sectorMat (adjoinedSort F O (p + 1)))ᴴ =
      (F.sectorMat O.sort)ᴴ * (RM (p + 1) fun j => pairSlots F O (c j))ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, F.sectorMat_range, ← hsec', ← Matrix.mul_assoc,
      sectorMat_adjoint_mul_sortProjection]
  have hw := rawPairMerges_adjoint_mulVec_first (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_flip p
    (fun j => pairSlots F O (c j)) t
  unfold rawAdjoinedMergeOn
  constructor
  · rw [tupSlotPoint_eq_sector, tupSlotPoint_eq_sector, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]
    erw [hw.1]
  · rw [tupSlotPoint_eq_sector, tupSlotPoint_eq_sector, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]
    erw [hw.2]

end SymPlGH.Evaluation.Odd
