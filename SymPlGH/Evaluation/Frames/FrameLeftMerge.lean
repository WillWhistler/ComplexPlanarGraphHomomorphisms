module

public import SymPlGH.Evaluation.Frames.SlotReadersResolution
public import SymPlGH.Evaluation.Frames.ResolutionCupsRev
public import SymPlGH.Evaluation.Frames.SlotPointReadouts

/-!
# The left merge of a point on the full frame (Lemma 13.19)

See Lemma 13.19 (the frame product on the full frame is actual), (Lemma 13.19).

`frameLeft c i` is the left multiplication, by the frame product `F.frameMul` on the full frame of the sector, by the
image of the point `c` at the slot `i` (the fused slot point read on the sector). It is a product of frame operations
with no regular projection inside. Read through the regular coordinates it is the compressed left merge:
`ιᴴ · frameLeft c i = slotLeft c i · ιᴴ` (`SlotResolution.adj_frameLeft`), because the frame product absorbs the
regular projection and the sector projection on either input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
/-- `(1 ⊗ₖ M)` after inserting `u` on the right is inserting `M u` on the right. -/
theorem one_kron_mul_insertRightUnit {X : Type} [Fintype X] [DecidableEq X] (u : Matrix X Unit ℂ)
    (M : Matrix X X ℂ) : ((1 : Matrix X X ℂ) ⊗ₖ M) * insertRightUnit u = insertRightUnit (M * u) := by
  ext ⟨a, b⟩ x
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq']


end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Frames.RegularMoves

open Matrix SymPlGH.CopyPartition Equiv

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

/-- The port `i` of a cable. -/
def singleWireEmbedding (i : Fin (n + 2)) : Fin 1 ↪ Fin (n + 2) :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

private theorem slide_val (i : Fin (n + 2)) :
    adjacentSlideRight i.val (n + 1 - i.val) (by omega) i = Fin.last (n + 1) := by
  apply Fin.ext
  rw [adjacentSlideRight_val]
  simp only [ite_true, Fin.val_last]
  omega

include flip in
/-- **The slot point is the regular projection of the literal point state**: the point on the wire `i`, units on
the other wires. -/
theorem slotPoint_literal (p : Matrix (Fin 1 → C) Unit ℂ) (i : Fin (n + 2)) :
    physicalRegularSlotPoint (n := n) R square braid self fix natural p i =
      Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural) *
        ((copyUnitPad (C := C) (singleWireEmbedding i) : Matrix (Fin (n + 2) → C) (Fin 1 → C) ℂ) * p) := by
  set s := adjacentSlideRight i.val (n + 1 - i.val) (by omega : i.val + (n + 1 - i.val) < n + 2) with hs
  have hc : ∀ t, t < n + 1 - i.val →
      (CopyPadOccupies (singleWireEmbedding i) i.val ∧
        ¬ CopyPadOccupies (singleWireEmbedding i) (i.val + t + 1)) ∨
      (¬ CopyPadOccupies (singleWireEmbedding i) i.val ∧
        CopyPadOccupies (singleWireEmbedding i) (i.val + t + 1)) := by
    intro t _
    left
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    change i.val = i.val + t + 1 at hk
    omega
  have pad : copyUnitPad (C := C) ((singleWireEmbedding i).trans s.toEmbedding) =
      horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1)) (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) := by
    ext y x
    obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (n + 1) 1).surjective y
    obtain ⟨⟨u', v'⟩, rfl⟩ := (Fin.appendEquiv 0 1).surjective x
    change copyUnitPad _ (Fin.append u v) (Fin.append u' v') =
      horizontalCableMatrix _ _ (Fin.append u v) (Fin.append u' v')
    rw [horizontalCableMatrix_append_apply, copyUnitPad_apply, cableUnitMatrix, Matrix.of_apply,
      one_mul, Matrix.one_apply]
    have hu' : Fin.append u' v' = v' := by
      funext k
      have : k = Fin.natAdd 0 k := Fin.ext (by simp)
      conv_lhs => rw [this]
      exact Fin.append_right u' v' k
    have comp : Fin.append u v ∘ ((singleWireEmbedding i).trans s.toEmbedding) = v := by
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      change Fin.append u v (s i) = v 0
      rw [hs, slide_val]
      exact Fin.append_right u v 0
    first | rw [comp, hu'] | (rw [comp]; dsimp only; rw [hu'])
    split_ifs <;> simp_all
  have slide : physicalExchangeRepresentation (n := n + 1) R square braid s *
      copyUnitPad (C := C) (singleWireEmbedding i) =
        horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1)) (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) := by
    rw [physicalAdjacentSlideRight_copyUnitPad R square braid flip _ _ hc]
    exact pad
  have back : physicalExchangeRepresentation (n := n + 1) R square braid s⁻¹ *
      horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1)) (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) =
        copyUnitPad (singleWireEmbedding i) := by
    rw [← slide, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  have zlast : physicalRegularSlotPoint (n := n) R square braid self fix natural p (Fin.last (n + 1)) =
      Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural) *
        (horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1)) (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) * p) := by
    unfold physicalRegularSlotPoint physicalRegularSlotMap
    rw [swap_self, show (Equiv.refl (Fin (n + 2))) = (1 : Perm (Fin (n + 2))) from rfl, map_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have target : s⁻¹ (Fin.last (n + 1)) = i := by
    rw [Perm.inv_eq_iff_eq, hs, slide_val]
  have move := exchange_slotPoint R square braid self fix natural flip s⁻¹ p (Fin.last (n + 1))
  rw [target, zlast, ← Matrix.mul_assoc,
    physicalDistinctTupleProjection_commute R square braid self fix natural, Matrix.mul_assoc,
    ← Matrix.mul_assoc (physicalExchangeRepresentation (n := n + 1) R square braid s⁻¹), back] at move
  exact move.symm

end SymPlGH.Evaluation.Frames.RegularMoves

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}

/-- **The fused slot image of a point is the regular projection of its literal state**: the indicator of the
cables carrying the point at the slot. -/
theorem fusedSlotPoint_literal (c : F.Pt) (i : Fin (n + 2)) :
    F.fusedSlotPoint c i = F.fQ n * Matrix.of (fun (x : Fin (n + 2) → F.Pt) (_ : Unit) =>
      if x i = c then (1 : ℂ) else 0) := by
  unfold fusedSlotPoint
  rw [RegularMoves.slotPoint_literal F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural F.fR_flip]
  congr 1
  ext x u
  cases u
  simp only [Matrix.mul_apply, copyUnitPad_apply, oneWireBasisPoint, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  by_cases h : x i = c
  · rw [ite_eq_left (funext fun _ => h : (x ∘ RegularMoves.singleWireEmbedding i) = fun _ => c), ite_eq_left h]
  · rw [ite_eq_right (fun e' => h (congrFun e' 0)), ite_eq_right h]

end SymPlGH.Evaluation.Frames.CodeFamily
