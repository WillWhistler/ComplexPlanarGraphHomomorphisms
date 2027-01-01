module

public import SymPlGH.Core.Physical.PhysicalRegularPairStep

/-!
# The merges of pairs by exchanges and COPY alone (Sections 13 and 15)

Section 13 (opened points: the merges `β_i=m(I⊗γ_i)` identify the opened frame with copies of `K`; slot
products, units, adjoints and permutations on the full frame are actual), Section 15.

The copies of slots of the regular summand end with the regular projection `O`. Without it they are made of the
coherent exchanges and the COPY of the last wire alone:

* `rawSlotCopy i`: `ρ(τσ) D ρ(σ)ᴴ` for `σ` the exchange of the slot `i` with the last slot; the copy of the slot `i`
  is `rawSlotCopy i * O` (`slotCopy_eq_raw`);
* `rawTwoSlotCopy a b`: `(rawSlotCopy a ⊗ 1) rawSlotCopy b`; the copy of two slots is `rawTwoSlotCopy a b * O`
  (`twoSlotCopy_eq_raw`);
* `rawPairStep w a b`: the same beside `w` spectator wires; `pairStep w a b = rawPairStep w a b * Ō`
  (`pairStep_eq_raw`);
* `rawPairMerges p c`: the merges of `p` pairs, one pair at a time; `pairMerges p c = rawPairMerges p c * O`
  (`pairMerges_eq_raw`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := n + 2) R square braid
local notation "τ" => Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))

/-- **The copy of the slot `i` into a new last wire by the exchanges and the COPY of the last wire alone.** -/
def rawSlotCopy (i : Fin (n + 2)) : Matrix (Fin (n + 3) → C) (Fin (n + 2) → C) ℂ :=
  ρ₁ (τ (swap (Fin.last (n + 1)) i)) * copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1) *
    (ρ₀ (swap (Fin.last (n + 1)) i))ᴴ

include self fix natural in
/-- **The copy of a slot of the regular summand is the raw copy after the regular projection.** -/
theorem slotCopy_eq_raw (i : Fin (n + 2)) :
    physicalRegularSlotCopy R square braid self fix natural i = rawSlotCopy (n := n) R square braid i * O := by
  have comm : O * (ρ₀ (swap (Fin.last (n + 1)) i))ᴴ = (ρ₀ (swap (Fin.last (n + 1)) i))ᴴ * O := by
    rw [physicalExchangeRepresentation_conjTranspose R square braid self]
    exact (physicalDistinctTupleProjection_commute R square braid self fix natural _).symm
  simp only [physicalRegularSlotCopy, physicalRegularLastSlotCopy, rawSlotCopy, Matrix.mul_assoc]
  rw [comm]

/-- **The copy of two slots into two new last wires by the exchanges and COPY alone.** -/
def rawTwoSlotCopy (a b : Fin (n + 2)) : Matrix (Fin (n + 4) → C) (Fin (n + 2) → C) ℂ :=
  appendWireMatrix (rawSlotCopy (n := n) R square braid a) * rawSlotCopy (n := n) R square braid b

include self fix natural in
/-- **The copy of two slots of the regular summand is the raw copy after the regular projection.** -/
theorem twoSlotCopy_eq_raw (a b : Fin (n + 2)) :
    physicalRegularTwoSlotCopy R square braid self fix natural a b =
      rawTwoSlotCopy (n := n) R square braid a b * O := by
  have base : appendWireMatrix O * physicalRegularSlotCopy R square braid self fix natural b =
      physicalRegularSlotCopy R square braid self fix natural b := by
    rw [appendWireMatrix_eq_localize]
    exact regularExtendedBaseProjection_mul_slotCopy R square braid self fix natural b
  unfold physicalRegularTwoSlotCopy rawTwoSlotCopy
  rw [slotCopy_eq_raw R square braid self fix natural a, appendWireMatrix_mul, Matrix.mul_assoc, base,
    slotCopy_eq_raw R square braid self fix natural b, Matrix.mul_assoc]

/-- **The copy of two slots beside `w` spectator wires by the exchanges and COPY alone.** -/
def rawPairStep (w : ℕ) (a b : Fin (n + 2)) : Matrix (Fin (n + w + 4) → C) (Fin (n + w + 2) → C) ℂ :=
  withSpectators w (by omega : n + 4 + w = n + w + 4) (by omega : n + 2 + w = n + w + 2)
    (rawTwoSlotCopy (n := n) R square braid a b)

include self fix natural in
/-- **The copy of two slots beside spectators is the raw copy after the localized regular projection.** -/
theorem pairStep_eq_raw (w : ℕ) (a b : Fin (n + 2)) :
    pairStep R square braid self fix natural w a b =
      rawPairStep (n := n) R square braid w a b * localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + w + 2)) O := by
  rw [localizeMatrix_castLE_eq w (by omega : n + 2 + w = n + w + 2), pairStep, rawPairStep, withSpectators_mul,
    twoSlotCopy_eq_raw R square braid self fix natural]

/-- **The merges of `p` pairs by the exchanges and COPY alone**, one pair at a time, the later pairs as spectators. -/
def rawPairMerges : (p : ℕ) → (Fin p → Fin (n + 2) × Fin (n + 2)) →
    Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2) → C) ℂ
  | 0, _ => 1
  | p + 1, c => rawPairStep (n := n) R square braid (2 * p) (c 0).1 (c 0).2 * rawPairMerges p fun j => c j.succ

include self fix natural in
/-- **The merges of pairs of the regular summand are the raw merges after the regular projection.** -/
theorem pairMerges_eq_raw (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    pairMerges R square braid self fix natural p c = rawPairMerges (n := n) R square braid p c * O := by
  induction p with
  | zero => rw [pairMerges_zero, rawPairMerges, Matrix.one_mul]
  | succ p ih =>
    rw [pairMerges_succ, rawPairMerges, pairStep_eq_raw R square braid self fix natural, Matrix.mul_assoc,
      base_mul_pairMerges R square braid self fix natural p, ih, Matrix.mul_assoc]

end SymPlGH.CopyPartition
