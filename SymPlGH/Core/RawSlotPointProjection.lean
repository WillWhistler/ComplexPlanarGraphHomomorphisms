module

public import SymPlGH.Core.Physical.PhysicalRawMerges
public import SymPlGH.Core.Physical.PhysicalExchangeLocality

/-!
# The raw copy of a slot read at a point of its new wire (Lemmas 13.19 and 15.17)

Section 13 (opened points: the merges copy slots into new wires and are evaluation at the slots),
Section 15.

* `wirePointProj k c`: the projection on the cables whose wire `k` carries the point `c`;
* `lastPointContract c`: the contraction of a new last wire against the point `c`; it passes a map with an appended
  wire (`lastPointContract_appendWire`) and reads the COPY of the last wire as the projection on its point
  (`lastPointContract_copyLast`);
* `slotPointProj i c`: the projection of the last wire on `c`, conjugated by the exchange of the slot `i` with the
  last slot; it is a self-adjoint idempotent (`slotPointProj_adjoint`, `slotPointProj_idem`);
* `lastPointContract_rawSlotCopy`: **the raw copy of the slot `i` read at the point `c` of its new wire is
  `slotPointProj i c`**; `lastPointContract_rawTwoSlotCopy`: the raw copy of two slots read at the points of its two
  new wires is the product of the two slot projections;
* `exchange_castSucc_commute_last`: the exchanges of the first wires commute with the projections of the last wire.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **The projection on the cables whose wire `k` carries the point `c`.** -/
def wirePointProj {N : ℕ} (k : Fin N) (c : C) : Matrix (Fin N → C) (Fin N → C) ℂ :=
  diagonal fun x => if x k = c then 1 else 0

/-- **The contraction of a new last wire against the point `c`.** -/
def lastPointContract {N : ℕ} (c : C) : Matrix (Fin N → C) (Fin (N + 1) → C) ℂ :=
  Matrix.of fun x y => if y = Fin.snoc x c then 1 else 0

omit [Fintype C] in
/-- The wire point projection is self-adjoint. -/
theorem wirePointProj_adjoint {N : ℕ} (k : Fin N) (c : C) : (wirePointProj k c)ᴴ = wirePointProj k c := by
  ext x y
  by_cases h : x = y
  · subst h
    by_cases hc : x k = c <;> simp [wirePointProj, hc]
  · simp [wirePointProj, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- The wire point projection is idempotent. -/
theorem wirePointProj_idem {N : ℕ} (k : Fin N) (c : C) : wirePointProj k c * wirePointProj k c = wirePointProj k c := by
  rw [wirePointProj, diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hc : x k = c <;> simp [hc]

/-- Wire point projections commute. -/
theorem wirePointProj_commute {N : ℕ} (k k' : Fin N) (c c' : C) :
    Commute (wirePointProj k c) (wirePointProj k' c') := by
  unfold Commute SemiconjBy
  rw [wirePointProj, wirePointProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

/-- A map with an appended wire commutes with the projections of the last wire. -/
theorem appendWire_commute_wirePointProj {a : ℕ} (M : Matrix (Fin a → C) (Fin a → C) ℂ) (c : C) :
    Commute (appendWireMatrix M) (wirePointProj (Fin.last a) c) := by
  unfold Commute SemiconjBy
  ext x y
  rw [wirePointProj, mul_diagonal, diagonal_mul, appendWireMatrix_apply]
  by_cases h : x (Fin.last a) = y (Fin.last a)
  · rw [ite_eq_left h, h]
    exact mul_comm _ _
  · rw [ite_eq_right h, zero_mul, mul_zero]

/-- **The contraction of the last wire passes a map with an appended wire.** -/
theorem lastPointContract_appendWire {a b : ℕ} (c : C) (M : Matrix (Fin a → C) (Fin b → C) ℂ) :
    lastPointContract (N := a) c * appendWireMatrix M = M * lastPointContract (N := b) c := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.snoc x c : Fin (a + 1) → C)]
  · rw [Finset.sum_eq_single (Fin.init y)]
    · simp only [lastPointContract, Matrix.of_apply, ite_true, one_mul, appendWireMatrix_apply, Fin.snoc_last,
        Fin.init_snoc]
      by_cases h : y (Fin.last b) = c
      · have e : y = Fin.snoc (Fin.init y) c := by rw [← h, Fin.snoc_init_self]
        rw [ite_eq_left h.symm, ite_eq_left e, mul_one]
      · have e : ¬ y = Fin.snoc (Fin.init y) c := fun e => h (by rw [e, Fin.snoc_last])
        rw [ite_eq_right (Ne.symm h), ite_eq_right e, mul_zero]
    · intro w _ hw
      have e : ¬ y = Fin.snoc w c := fun e => hw (by rw [e, Fin.init_snoc])
      simp only [lastPointContract, Matrix.of_apply, ite_eq_right e, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    simp only [lastPointContract, Matrix.of_apply, ite_eq_right hz, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The contraction of the last wire reads the COPY of the last wire as the projection on its point.** -/
theorem lastPointContract_copyLast {n : ℕ} (c : C) :
    lastPointContract (N := n + 1) c * copyLastWireMatrix (C := C) (K := ℂ) (n := n) =
      wirePointProj (Fin.last n) c := by
  ext x y
  rw [mul_copyLastWireMatrix]
  simp only [lastPointContract, Matrix.of_apply, wirePointProj, diagonal_apply, appendLastCopy]
  by_cases hxy : x = y
  · subst hxy
    by_cases hc : x (Fin.last n) = c
    · rw [ite_eq_left (by rw [hc]), ite_eq_left rfl, ite_eq_left hc]
    · have e : ¬ (Fin.snoc x (x (Fin.last n)) : Fin (n + 2) → C) = Fin.snoc x c := fun e =>
        hc (by simpa using congrFun e (Fin.last (n + 1)))
      rw [ite_eq_right e, ite_eq_left rfl, ite_eq_right hc]
  · have e : ¬ (Fin.snoc y (y (Fin.last n)) : Fin (n + 2) → C) = Fin.snoc x c := fun e =>
      hxy (by simpa using (congrArg Fin.init e).symm)
    rw [ite_eq_right e, ite_eq_right hxy]

section Raw

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (self : Rᴴ = R)

local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid

/-- **The projection of the slot `i` on the point `c`**: the projection of the last wire on `c`, conjugated by the
exchange of the slot `i` with the last slot. -/
def slotPointProj (i : Fin (n + 2)) (c : C) : Matrix (Fin (n + 2) → C) (Fin (n + 2) → C) ℂ :=
  ρ₀ (swap (Fin.last (n + 1)) i) * wirePointProj (Fin.last (n + 1)) c * ρ₀ (swap (Fin.last (n + 1)) i)

/-- The exchange of two slots squares to the identity. -/
theorem exchange_swap_mul_self (i j : Fin (n + 2)) : ρ₀ (swap i j) * ρ₀ (swap i j) = 1 := by
  rw [← map_mul, Equiv.swap_mul_self, map_one]

include self in
/-- The exchange of a transposition is self-adjoint. -/
theorem exchange_swap_adjoint (i j : Fin (n + 2)) : (ρ₀ (swap i j))ᴴ = ρ₀ (swap i j) := by
  rw [physicalExchangeRepresentation_conjTranspose R square braid self, swap_inv]

include self in
/-- The slot point projection is self-adjoint. -/
theorem slotPointProj_adjoint (i : Fin (n + 2)) (c : C) :
    (slotPointProj R square braid i c)ᴴ = slotPointProj R square braid i c := by
  unfold slotPointProj
  rw [conjTranspose_mul, conjTranspose_mul, exchange_swap_adjoint R square braid self, wirePointProj_adjoint,
    Matrix.mul_assoc]

/-- The slot point projection is idempotent. -/
theorem slotPointProj_idem (i : Fin (n + 2)) (c : C) :
    slotPointProj R square braid i c * slotPointProj R square braid i c = slotPointProj R square braid i c := by
  unfold slotPointProj
  have h := exchange_swap_mul_self R square braid (Fin.last (n + 1)) i
  calc _ = ρ₀ (swap (Fin.last (n + 1)) i) * wirePointProj (Fin.last (n + 1)) c *
          (ρ₀ (swap (Fin.last (n + 1)) i) * ρ₀ (swap (Fin.last (n + 1)) i)) *
          wirePointProj (Fin.last (n + 1)) c * ρ₀ (swap (Fin.last (n + 1)) i) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc (ρ₀ (swap (Fin.last (n + 1)) i)) (wirePointProj _ c)
          (wirePointProj _ c), wirePointProj_idem]

/-- The exchange of the first wires, beside the last wire. -/
theorem exchange_castSucc (σ : Perm (Fin (n + 2))) :
    physicalExchangeRepresentation (n := n + 2) R square braid
        (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) σ) = appendWireMatrix (ρ₀ σ) := by
  rw [physicalExchangeRepresentation_viaEmbedding R square braid Fin.castSuccEmb (fun i => by simp) σ,
    appendWireMatrix_eq_localize]

include self in
/-- **The raw copy of the slot `i` read at the point `c` of its new wire is the slot projection.** -/
theorem lastPointContract_rawSlotCopy (i : Fin (n + 2)) (c : C) :
    lastPointContract (N := n + 2) c * rawSlotCopy (n := n) R square braid i = slotPointProj R square braid i c := by
  unfold rawSlotCopy slotPointProj
  rw [exchange_castSucc, exchange_swap_adjoint R square braid self, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    lastPointContract_appendWire, Matrix.mul_assoc _ (lastPointContract c), lastPointContract_copyLast]

include self in
/-- **The raw copy of two slots read at the points of its two new wires** is the product of the slot projections. -/
theorem lastPointContract_rawTwoSlotCopy (a b : Fin (n + 2)) (c d : C) :
    lastPointContract (N := n + 2) c * (lastPointContract (N := n + 3) d * rawTwoSlotCopy (n := n) R square braid a b) =
      slotPointProj R square braid a c * slotPointProj R square braid b d := by
  unfold rawTwoSlotCopy
  rw [← Matrix.mul_assoc (lastPointContract d), lastPointContract_appendWire, Matrix.mul_assoc,
    lastPointContract_rawSlotCopy R square braid self, ← Matrix.mul_assoc,
    lastPointContract_rawSlotCopy R square braid self]

/-- **The exchange of two of the first wires commutes with the projections of the last wire.** -/
theorem exchange_castSucc_commute_last (a b : Fin (n + 1)) (c : C) :
    Commute (ρ₀ (swap a.castSucc b.castSucc)) (wirePointProj (Fin.last (n + 1)) c) := by
  have e : swap a.castSucc b.castSucc = Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 1) ↪ Fin (n + 2)) (swap a b) :=
    (viaEmbeddingHom_swap (Fin.castSuccEmb : Fin (n + 1) ↪ Fin (n + 2)) a b).symm
  rw [e, physicalExchangeRepresentation_viaEmbedding R square braid Fin.castSuccEmb (fun i => by simp) (swap a b),
    ← appendWireMatrix_eq_localize]
  exact appendWire_commute_wirePointProj _ c

end Raw

end SymPlGH.CopyPartition
