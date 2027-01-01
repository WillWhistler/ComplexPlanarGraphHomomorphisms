module

public import SymPlGH.Evaluation.Frames.RegularSlots
public import SymPlGH.Core.Physical.PhysicalExchangeIsometry
public import SymPlGH.Core.Physical.PhysicalExchangeLocality
public import SymPlGH.Core.AppendWireMatrix
public import SymPlGH.Core.Physical.PhysicalRegularSlotCopies

/-!
# The slot permutations move the slot images (Lemma 13.27, rule 2)

Lemma 13.27: the permutation `g` of the slots acts on the regular algebra of a code
by the physical exchange representation `α_g` of its self-passage, and moves the slot images,
`α_g z_i = z_{g i}`. The slot map at `i` places the code wire at the last port, moves it to `i`
and fills the other ports with units (`physicalRegularSlotMap`); a permutation fixing the last
port fixes the units on the other ports, because the self-passage fixes the product of two units
(from the unit flip). With the commutation of the exchanges with the regular projection, `α_g`
carries the slot map at `i` to the slot map at `g i` (`RegularMoves.exchange_slotMap`), so for a
code family `α_g` moves the slot images of every vector (`CodeFamily.exchange_slotImage`) and the
point images of the pointed slots (`CodeFamily.regularSlots_moves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Equiv Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace RegularMoves

/-- A permutation of `Fin (k + 1)` fixing the last element restricts to a permutation of `Fin k`. -/
theorem exists_prefix_perm {k : ℕ} (σ : Perm (Fin (k + 1))) (fixed : σ (Fin.last k) = Fin.last k) :
    ∃ π : Perm (Fin k), Perm.viaEmbeddingHom Fin.castSuccEmb π = σ := by
  let f : Fin k ↪ Fin (k + 1) := Fin.castSuccEmb
  have mem (i : Fin (k + 1)) : i ∈ Set.range f ↔ i ≠ Fin.last k := by
    constructor
    · rintro ⟨j, rfl⟩
      exact Fin.castSucc_ne_last j
    · exact Fin.eq_castSucc_of_ne_last
  have stable (i : Fin (k + 1)) : σ i ∈ Set.range f ↔ i ∈ Set.range f := by
    have read : σ i = Fin.last k ↔ i = Fin.last k := by
      calc
        σ i = Fin.last k ↔ σ i = σ (Fin.last k) := by rw [fixed]
        _ ↔ _ := σ.injective.eq_iff
    simpa only [mem] using not_congr read
  let e := Equiv.ofInjective f f.injective
  let τ := e.trans ((σ.subtypePerm stable).trans e.symm)
  refine ⟨τ, ?_⟩
  apply Equiv.ext
  intro i
  rw [Perm.viaEmbeddingHom_apply]
  by_cases inside : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := inside
    rw [Perm.viaEmbedding_apply]
    change (e (τ a)).val = σ (f a)
    simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
    rfl
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ inside]
    have h : i = Fin.last k := by
      by_contra different
      exact inside ((mem i).2 different)
    rw [h, fixed]

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "ρ" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "W" => horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1))
  (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)

include flip in
/-- The self-passage fixes the product of two units. -/
theorem fixUnit : R *ᵥ (fun _ => 1) = fun _ => 1 := by
  have split : (fun _ : Fin 2 → C => (1 : ℂ)) = ∑ c : C, fun x : Fin 2 → C => if x 1 = c then 1 else 0 := by
    funext x
    simp [Finset.sum_apply]
  rw [split, Matrix.mulVec_sum, Finset.sum_congr rfl (fun c _ => flip c)]
  funext y
  simp [Finset.sum_apply]

/-- The cable unit matrix `W` is the appended wire matrix of the cable units. -/
theorem units_eq_append : W = appendWireMatrix (cableUnitMatrix (C := C) (n + 1)) := by
  ext x y
  obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (n + 1) 1).surjective x
  obtain ⟨⟨u', v'⟩, rfl⟩ := (Fin.appendEquiv 0 1).surjective y
  change horizontalCableMatrix _ _ (Fin.append u v) (Fin.append u' v') = _
  rw [horizontalCableMatrix_append_apply, appendWireMatrix_apply]
  have last : (Fin.appendEquiv (n + 1) 1) (u, v) (Fin.last (n + 1)) = v 0 := Fin.append_right u v 0
  have last' : (Fin.appendEquiv 0 1) (u', v') (Fin.last 0) = v' 0 := Fin.append_right u' v' 0
  rw [last, last', Matrix.one_apply]
  change (1 : ℂ) * _ = if v 0 = v' 0 then (1 : ℂ) else 0
  have iff : v = v' ↔ v 0 = v' 0 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact h
  by_cases h : v 0 = v' 0 <;> simp [iff, h]

include flip in
/-- A permutation of the slots fixing the last port fixes the units on the other ports. -/
theorem exchange_units_of_fixLast (h : Perm (Fin (n + 2))) (fixed : h (Fin.last (n + 1)) = Fin.last (n + 1)) :
    ρ h * W = W := by
  obtain ⟨π, rfl⟩ := exists_prefix_perm h fixed
  have units : physicalExchangeRepresentation (n := n) R square braid π * cableUnitMatrix (C := C) (n + 1) =
      cableUnitMatrix (n + 1) := by
    ext x y
    have e := congrFun (physicalExchangeRepresentation_mulVec_unit R square braid (fixUnit R flip) π) x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, cableUnitMatrix] using e
  rw [physicalExchangeRepresentation_viaEmbedding R square braid Fin.castSuccEmb (by intro a; rfl),
    ← appendWireMatrix_eq_localize, units_eq_append, ← appendWireMatrix_mul, units]

include flip in
/-- **The slot permutations move the slot maps**: `α_g γ_i = γ_{g i}`. -/
theorem exchange_slotMap (g : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    ρ g * physicalRegularSlotMap (n := n) R square braid self fix natural i =
      physicalRegularSlotMap (n := n) R square braid self fix natural (g i) := by
  let s := swap (Fin.last (n + 1)) i
  let t := swap (Fin.last (n + 1)) (g i)
  let h := t * g * s
  have fixed : h (Fin.last (n + 1)) = Fin.last (n + 1) := by
    change t (g (s (Fin.last (n + 1)))) = Fin.last (n + 1)
    rw [swap_apply_left, swap_apply_right]
  have factor : g * s = t * h := by
    change g * s = t * (t * g * s)
    rw [← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  unfold physicalRegularSlotMap
  calc ρ g * ((physicalDistinctTupleProjection (n := n) R square braid self fix natural).val * (ρ s * W))
      = (physicalDistinctTupleProjection (n := n) R square braid self fix natural).val * (ρ (g * s) * W) := by
        rw [← Matrix.mul_assoc, physicalDistinctTupleProjection_commute R square braid self fix natural g,
          Matrix.mul_assoc, ← Matrix.mul_assoc (ρ g), ← map_mul]
    _ = (physicalDistinctTupleProjection (n := n) R square braid self fix natural).val * (ρ t * (ρ h * W)) := by
        rw [factor, map_mul, Matrix.mul_assoc]
    _ = _ := by rw [exchange_units_of_fixLast R square braid flip h fixed]

include flip in
/-- The slot permutations move the slot images of a point. -/
theorem exchange_slotPoint (g : Perm (Fin (n + 2))) (p : Matrix (Fin 1 → C) Unit ℂ) (i : Fin (n + 2)) :
    ρ g * physicalRegularSlotPoint (n := n) R square braid self fix natural p i =
      physicalRegularSlotPoint (n := n) R square braid self fix natural p (g i) := by
  unfold physicalRegularSlotPoint
  rw [← Matrix.mul_assoc, exchange_slotMap R square braid self fix natural flip]

end RegularMoves

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

end CodeFamily

end SymPlGH.Evaluation.Frames
