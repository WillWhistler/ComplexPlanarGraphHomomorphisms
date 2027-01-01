module

public import SymPlGH.Core.Physical.PhysicalCableUnit
public import SymPlGH.Core.Physical.PhysicalRegularSlotPassage
public import SymPlGH.Core.Physical.PhysicalRegularSlotCopies

/-!
# Multiplication with the final live slot

Padding all other slots in the second block with units reduces the
grouped cable merge to COPY on the final slot. Its adjoint is the
physical COPY inclusion of that slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "H₁" => (Fin 1 → C)
local notation "J" => horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1)) (1 : Matrix H₁ H₁ ℂ)
local notation "e" => (Fin.appendEquiv (n + 2) (n + 2) : H × H ≃ W)
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ (Fin (n + 3) → C))
local notation "f" => groupedCableFirstAndLastEmbedding (n + 1)

omit [Fintype C] [DecidableEq C] in
private theorem append_comp_firstAndLast (a b : H) :
    Fin.append a b ∘ f = Fin.append a (fun _ : Fin 1 => b (Fin.last (n + 1))) := by
  funext j
  refine Fin.addCases (m := q) (n := 1) (fun i => ?_) (fun i => ?_) j
  · rw [Function.comp_apply, groupedCableFirstAndLastEmbedding, appendPadEmbedding_left,
      Fin.append_left, Fin.append_left]
    rfl
  · rw [Function.comp_apply, groupedCableFirstAndLastEmbedding, appendPadEmbedding_right,
      Fin.append_right, Fin.append_right]
    rfl

omit [Fintype C] in
private theorem copyUnitPad_firstAndLast :
    (copyUnitPad (C := C) f).submatrix e v = (1 : Matrix H H ℂ) ⊗ₖ J := by
  ext y x
  obtain ⟨a, b⟩ := y
  obtain ⟨x, z⟩ := x
  change copyUnitPad f (Fin.append a b) (Fin.append x z) = (1 : Matrix H H ℂ) a x * J b z
  have test : Fin.append a b ∘ f = Fin.append x z ↔
      a = x ∧ (fun _ : Fin 1 => b (Fin.last (n + 1))) = z := by
    rw [append_comp_firstAndLast]
    change (Fin.appendEquiv q 1) (a, fun _ => b (Fin.last (n + 1))) =
      (Fin.appendEquiv q 1) (x, z) ↔ _
    simp
  rw [copyUnitPad_apply, test]
  let z₀ : Fin 0 → C := Fin.elim0
  have read : z = Fin.append z₀ z := by
    funext i
    have same : i = Fin.natAdd 0 i := Fin.ext (by change i.val = 0 + i.val; omega)
    calc
      _ = Fin.append z₀ z (Fin.natAdd 0 i) := (Fin.append_right z₀ z i).symm
      _ = _ := congrArg (Fin.append z₀ z) same.symm
  obtain ⟨⟨b₀, b₁⟩, rfl⟩ := (Fin.appendEquiv (n + 1) 1).surjective b
  have last : Fin.last (n + 1) = Fin.natAdd (n + 1) (0 : Fin 1) := Fin.ext rfl
  have constant : (fun _ : Fin 1 => (Fin.appendEquiv (n + 1) 1) (b₀, b₁) (Fin.last (n + 1))) = b₁ := by
    funext j
    have j0 : j = 0 := Subsingleton.elim _ _
    change Fin.append b₀ b₁ (Fin.last (n + 1)) = b₁ j
    rw [last, Fin.append_right, j0]
  rw [constant]
  have entry : J ((Fin.appendEquiv (n + 1) 1) (b₀, b₁)) z = (1 : Matrix H₁ H₁ ℂ) b₁ z := by
    change J (Fin.append b₀ b₁) z = _
    calc
      _ = J (Fin.append b₀ b₁) (Fin.append z₀ z) := congrArg (J (Fin.append b₀ b₁)) read
      _ = _ := by
        rw [horizontalCableMatrix_append_apply, cableUnitMatrix, Matrix.of_apply, one_mul]
  rw [entry, Matrix.one_apply, Matrix.one_apply]
  by_cases p : a = x <;> by_cases r : b₁ = z <;> simp [p, r]

omit [Fintype C] [DecidableEq C] in
private theorem copiedRow_comp_firstAndLast (x : H) :
    Core.interleavedCableCopyRow q x ∘ (Function.Embedding.trans f (Core.cableCopyOutputShuffle q).toEmbedding) =
      appendLastCopy x := by
  change (Core.interleavedCableCopyRow q x ∘ Core.cableCopyOutputShuffle q) ∘ f = appendLastCopy x
  rw [Core.interleavedCableCopyRow_comp_shuffle, append_comp_firstAndLast]
  funext j
  refine Fin.addCases (m := q) (n := 1) (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, appendLastCopy, show i.castAdd 1 = i.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  · have last : Fin.natAdd q i = Fin.last q := Fin.ext (by change q + i.val = q; have := i.isLt; omega)
    rw [Fin.append_right, appendLastCopy, last, Fin.snoc_last]

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (flip : SatisfiesCopyUnitFlip R)

local notation "ρ" => physicalExchangeRepresentation R square braid
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "σ" => Core.cableCopyOutputShuffle (n + 2)
local notation "T" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)

include flip self in
/-- Inserting the final live slot and merging the two numerical
cables is the adjoint of the final-slot COPY. -/
theorem physicalCableCopy_lastSlotMerge :
    Dᴴ * ((1 : Matrix H H ℂ) ⊗ₖ J) = (Tᴴ).submatrix id v := by
  have pad := copyUnitPad_firstAndLast (C := C) (n := n)
  rw [← pad]
  change ((groupedPhysicalCableCopy R square braid).submatrix e id)ᴴ *
    (copyUnitPad f).submatrix e v = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  let L : Matrix H W ℂ := (interleavedCableCopy q)ᴴ
  let A : Matrix W W ℂ := ρ σ
  let B : Matrix W (Fin (n + 3) → C) ℂ := copyUnitPad f
  let P : Matrix W (Fin (n + 3) → C) ℂ := copyUnitPad (Function.Embedding.trans f (Equiv.toEmbedding σ))
  have slide : A * B = P :=
    physicalCableUngrouping_firstAndLastPad R square braid flip (n + 1)
  have merge : (groupedPhysicalCableCopy (n := n) R square braid)ᴴ * B = Tᴴ := calc
    _ = (L * A) * B := congrArg (fun M : Matrix H W ℂ => M * B)
      (groupedPhysicalCableCopy_adjoint R square braid self)
    _ = L * (A * B) := Matrix.mul_assoc L A B
    _ = L * P := congrArg (fun M : Matrix W (Fin (n + 3) → C) ℂ => L * M) slide
    _ = _ := by
      ext x y
      dsimp only [L, P]
      rw [interleavedCableCopy_adjoint_mul_apply, copyUnitPad_apply, copiedRow_comp_firstAndLast]
      rw [Matrix.conjTranspose_apply, copyLastWireMatrix]
      by_cases h : appendLastCopy x = y <;> simp [h]
  exact congrArg (fun M : Matrix H (Fin (n + 3) → C) ℂ => M.submatrix id v) merge

end SymPlGH.CopyPartition
