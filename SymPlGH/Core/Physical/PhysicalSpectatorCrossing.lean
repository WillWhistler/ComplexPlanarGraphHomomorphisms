module

public import SymPlGH.Core.Physical.PhysicalRegularPairStep
public import SymPlGH.Core.LocalRegularCopyExchange
public import SymPlGH.Core.Physical.PhysicalRegularCopyLast

/-!
# Pair tests pass the copies of slots beside spectator wires (Sections 13 and 15)

Section 13 (the pattern projections; the pair tests are the COPY tests moved by exchanges; the merges copy
slots of the regular frame into new wires) and Lemma 15.17 (with several independent pairs the merges are made
one pair at a time).

A copy of slots into new wires placed before some spectator wires passes every physical pair test of the old wires and
the spectators, the spectators shifted past the new wires. The crossing of a spectator over a copied wire is COPY
naturality (`SatisfiesCopyNaturality`):

* `pairTest_mul_exchange`: `e(σ i, σ j) ρ(σ) = ρ(σ) e(i, j)`; `pairTest_intertwine_exchange`: exchanges on both sides
  of an intertwiner of pair tests give an intertwiner along the moved indices;
* `copyNaturality_prefix`, `appendCopyLast_eq_exchange`: after a prefix of wires, the COPY of the last wire beside one
  spectator is the COPY of the last wire conjugated by exchanges;
* `appendCopyLast_pairTest`: the COPY of the last wire beside one spectator passes every pair test;
* `spectatorEmb`, `localizeMatrix_spectator_mul_withSpectators`, `withSpectators_succ`: the spectator block, matrices
  on it commute past matrices beside it, and `w + 1` spectators are one spectator beside `w` further ones;
* `insertShift`, `spectatorPairTest_withSpectators`, `withSpectators_pairTest_intertwine`: a matrix beside one
  spectator that passes every pair test passes every pair test beside any number of spectators, the positions after
  the first `a` wires shifted by the new wires;
* `slotCopy_one_pairTest`, `slotCopy_spectators_pairTest`, `twoSlotCopy_spectators_pairTest`: the copies of one and
  of two slots beside spectators pass every pair test;
* `pairStep_pairTest`: the merge of a pair beside the later pairs passes every pair test,
  `e(i⁺, j⁺) PS = PS e(i, j)` with the positions after the old wires shifted by two.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

include self fix in
/-- **A pair test moved by an exchange**: `e(σ i, σ j) ρ(σ) = ρ(σ) e(i, j)`. -/
theorem pairTest_mul_exchange {n : ℕ} (σ : Perm (Fin (n + 2))) (i j : Fin (n + 2)) :
    physicalCopyPairTest (n := n) R square braid (σ i) (σ j) * physicalExchangeRepresentation R square braid σ =
      physicalExchangeRepresentation R square braid σ * physicalCopyPairTest (n := n) R square braid i j := by
  rw [← physicalCopyPairTest_covariant R square braid self fix σ i j, conjugateByPermutation, Matrix.mul_assoc,
    ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

include self fix in
/-- **Exchanges on both sides carry an intertwiner of pair tests**: if `Z` intertwines the pair tests along `f`, then
`ρ(π) Z ρ(σ)` intertwines them along `π ∘ f ∘ σ`. -/
theorem pairTest_intertwine_exchange {m N : ℕ} (Z : Matrix (Fin (N + 2) → C) (Fin (m + 2) → C) ℂ)
    (f : Fin (m + 2) → Fin (N + 2))
    (hZ : ∀ i j, physicalCopyPairTest (n := N) R square braid (f i) (f j) * Z =
      Z * physicalCopyPairTest (n := m) R square braid i j)
    (π : Perm (Fin (N + 2))) (σ : Perm (Fin (m + 2))) (i j : Fin (m + 2)) :
    physicalCopyPairTest (n := N) R square braid (π (f (σ i))) (π (f (σ j))) *
        (physicalExchangeRepresentation R square braid π * Z * physicalExchangeRepresentation R square braid σ) =
      (physicalExchangeRepresentation R square braid π * Z * physicalExchangeRepresentation R square braid σ) *
        physicalCopyPairTest (n := m) R square braid i j := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pairTest_mul_exchange R square braid self fix, Matrix.mul_assoc _ _ Z,
    hZ, Matrix.mul_assoc, Matrix.mul_assoc, pairTest_mul_exchange R square braid self fix]
  simp only [Matrix.mul_assoc]

include natural in
/-- **COPY naturality after a prefix of wires**: moving the wire after a copied wire across both copies is moving it
across the original wire, then copying. -/
theorem copyNaturality_prefix (m : ℕ) :
    placedExchange R (Fin.natAdd m (0 : Fin 2)) * placedExchange R (Fin.natAdd m (1 : Fin 2)) *
        appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m)) =
      copyLastWireMatrix (C := C) (K := ℂ) (n := m + 1) * placedExchange R (Fin.natAdd m (0 : Fin 1)) := by
  have h := congrArg (prefixWireMatrix m) natural
  have place : prefixWireMatrix m R = placedExchange R (Fin.natAdd m (0 : Fin 1)) := by
    rw [prefixWireMatrix_eq_localize, placedExchange]
    congr 1
  rw [prefixWireMatrix_mul, prefixWireMatrix_mul, prefixWireMatrix_mul, prefixWireMatrix_placedExchange,
    prefixWireMatrix_placedExchange, copyFirstOfTwo_eq_appendWireMatrix, prefixWireMatrix_appendWireMatrix,
    prefixWireMatrix_copyLastWireMatrix, copyLastOfTwo_eq_copyLastWireMatrix, prefixWireMatrix_copyLastWireMatrix,
    place] at h
  exact h

include square natural in
/-- **The COPY of the last wire beside one spectator, by exchanges**: it is the COPY of the last wire of the cable with
the spectator moved before the copied wire, the spectator then moved back across both copies. -/
theorem appendCopyLast_eq_exchange (m : ℕ) :
    appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m)) =
      placedExchange R (Fin.natAdd m (1 : Fin 2)) * placedExchange R (Fin.natAdd m (0 : Fin 2)) *
        copyLastWireMatrix (C := C) (K := ℂ) (n := m + 1) * placedExchange R (Fin.natAdd m (0 : Fin 1)) := by
  have h := copyNaturality_prefix R natural m
  have inv (i : Fin (m + 2)) : placedExchange R i * placedExchange R i = 1 := by
    rw [placedExchange, ← map_mul, square, map_one]
  calc appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m))
      = (placedExchange R (Fin.natAdd m (1 : Fin 2)) *
          (placedExchange R (Fin.natAdd m (0 : Fin 2)) * placedExchange R (Fin.natAdd m (0 : Fin 2))) *
            placedExchange R (Fin.natAdd m (1 : Fin 2))) *
          appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m)) := by
        rw [inv, Matrix.mul_one, inv, Matrix.one_mul]
    _ = placedExchange R (Fin.natAdd m (1 : Fin 2)) * placedExchange R (Fin.natAdd m (0 : Fin 2)) *
          (placedExchange R (Fin.natAdd m (0 : Fin 2)) * placedExchange R (Fin.natAdd m (1 : Fin 2)) *
            appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h]
        simp only [Matrix.mul_assoc]

omit [Fintype C] [DecidableEq C] in
/-- The value of a transposition of positions. -/
private theorem swap_apply_val {n : ℕ} (a b x : Fin n) :
    (Equiv.swap a b x).val = if x.val = a.val then b.val else if x.val = b.val then a.val else x.val := by
  by_cases h1 : x = a
  · subst h1
    simp
  · have h1' : ¬ x.val = a.val := fun h => h1 (Fin.ext h)
    by_cases h2 : x = b
    · subst h2
      rw [Equiv.swap_apply_right, ite_eq_right h1', ite_eq_left rfl]
    · have h2' : ¬ x.val = b.val := fun h => h2 (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ite_eq_right h1', ite_eq_right h2']

/-- The positions of the wires of a cable of `m + 2` wires after the COPY of the wire `m` into a new wire placed right
after it: the wires before stay, the last wire moves one place on. -/
def afterCopyPosition (m : ℕ) (i : Fin (m + 2)) : Fin (m + 3) :=
  ⟨if i.val ≤ m then i.val else i.val + 1, by split_ifs <;> omega⟩

include square self fix natural in
/-- **The COPY of the last wire beside one spectator passes every pair test**, the spectator moved past the new
wire. -/
theorem appendCopyLast_pairTest (m : ℕ) (i j : Fin (m + 2)) :
    physicalCopyPairTest (n := m + 1) R square braid (afterCopyPosition m i) (afterCopyPosition m j) *
        appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m)) =
      appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m)) *
        physicalCopyPairTest (n := m) R square braid i j := by
  have eq : appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := m)) =
      physicalExchangeRepresentation R square braid
          (adjacentSwap (Fin.natAdd m (1 : Fin 2)) * adjacentSwap (Fin.natAdd m (0 : Fin 2))) *
        copyLastWireMatrix (C := C) (K := ℂ) (n := m + 1) *
        physicalExchangeRepresentation R square braid (adjacentSwap (Fin.natAdd m (0 : Fin 1))) := by
    rw [appendCopyLast_eq_exchange R square natural m, map_mul, physicalExchangeRepresentation_swap,
      physicalExchangeRepresentation_swap, physicalExchangeRepresentation_swap]
  have position (k : Fin (m + 2)) :
      (adjacentSwap (Fin.natAdd m (1 : Fin 2)) * adjacentSwap (Fin.natAdd m (0 : Fin 2)))
        (Fin.castSucc (adjacentSwap (Fin.natAdd m (0 : Fin 1)) k)) = afterCopyPosition m k := by
    apply Fin.ext
    have hk := k.isLt
    rw [Perm.mul_apply]
    simp only [adjacentSwap, swap_apply_val, Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd, Fin.val_zero,
      Fin.val_one, afterCopyPosition]
    split_ifs <;> omega
  have copy := physicalCopyPairTest_copyLast R square braid self fix natural (n := m)
  rw [eq, ← position i, ← position j]
  exact pairTest_intertwine_exchange R square braid self fix _ Fin.castSucc copy _ _ i j

/-! ### The spectator block -/

/-- **The spectator block**: the last `W` of `a + W = N` wires. -/
def spectatorEmb (a W N : ℕ) (h : a + W = N) : Fin W ↪ Fin N :=
  ⟨fun j => ⟨a + j, by omega⟩, fun x y e => Fin.ext (by have := congrArg Fin.val e; simp only at this; omega)⟩

/-- The spectator embedding preserves consecutive ports. -/
theorem spectatorEmb_consecutive {a W N : ℕ} (h : a + (W + 1) = N + 1) :
    PreservesConsecutivePorts (spectatorEmb a (W + 1) (N + 1) h) := by
  intro i
  change (a + (Fin.castSucc i).val) + 1 = a + (Fin.succ i).val
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

/-- **A matrix on the spectator block is the identity on the first wires beside it.** -/
theorem localizeMatrix_spectator_eq (a W N : ℕ) (h : a + W = N) (Y : Matrix (Fin W → C) (Fin W → C) ℂ) :
    localizeMatrix (spectatorEmb a W N h) Y =
      ((1 : Matrix (Fin a → C) (Fin a → C) ℂ) ⊗ₖ Y).submatrix (splitCable a W N h) (splitCable a W N h) := by
  ext y y'
  rw [localizeMatrix_apply]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have key : EqualOffPorts (spectatorEmb a W N h) y y' ↔ (splitCable a W N h y).1 = (splitCable a W N h y').1 := by
    constructor
    · intro e
      funext i
      refine e ⟨i, by omega⟩ ?_
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      change a + j.val = i.val at this
      omega
    · intro e k hk
      have hka : k.val < a := by
        by_contra hc
        exact hk ⟨⟨k.val - a, by omega⟩, Fin.ext (show a + (k.val - a) = k.val by omega)⟩
      exact congrFun e ⟨k, hka⟩
  by_cases hs : (splitCable a W N h y).1 = (splitCable a W N h y').1
  · simp only [key.mpr hs, hs, ↓reduceIte, one_mul]
    rfl
  · have he : ¬ EqualOffPorts (spectatorEmb a W N h) y y' := fun e => hs (key.mp e)
    simp only [he, hs, ↓reduceIte, zero_mul]

/-- **A matrix on the spectator block commutes past a matrix beside the spectators.** -/
theorem localizeMatrix_spectator_mul_withSpectators {a b W N M : ℕ} (hN : a + W = N) (hM : b + W = M)
    (Y : Matrix (Fin W → C) (Fin W → C) ℂ) (X : Matrix (Fin a → C) (Fin b → C) ℂ) :
    localizeMatrix (spectatorEmb a W N hN) Y * withSpectators W hN hM X =
      withSpectators W hN hM X * localizeMatrix (spectatorEmb b W M hM) Y := by
  rw [localizeMatrix_spectator_eq, localizeMatrix_spectator_eq]
  unfold withSpectators
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

omit [Fintype C] in
/-- **Matrices beside `w + 1` spectators are matrices beside one spectator, beside `w` further spectators.** -/
theorem withSpectators_succ {a b N M : ℕ} (w : ℕ) (hN : a + (w + 1) = N) (hM : b + (w + 1) = M)
    (X : Matrix (Fin a → C) (Fin b → C) ℂ) :
    withSpectators (w + 1) hN hM X = withSpectators w (by omega : a + 1 + w = N) (by omega : b + 1 + w = M)
      (withSpectators 1 (rfl : a + 1 = a + 1) (rfl : b + 1 = b + 1) X) := by
  ext y x
  simp only [withSpectators, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have key : (splitCable a (w + 1) N hN y).2 = (splitCable b (w + 1) M hM x).2 ↔
      (splitCable a 1 (a + 1) rfl (splitCable (a + 1) w N (by omega) y).1).2 =
          (splitCable b 1 (b + 1) rfl (splitCable (b + 1) w M (by omega) x).1).2 ∧
        (splitCable (a + 1) w N (by omega) y).2 = (splitCable (b + 1) w M (by omega) x).2 := by
    simp only [splitCable, Equiv.coe_fn_mk, funext_iff]
    constructor
    · intro e
      refine ⟨fun j => e ⟨j.val, by omega⟩, fun j => ?_⟩
      have := e ⟨j.val + 1, by omega⟩
      convert this using 2 <;> exact Fin.ext (by simp only; omega)
    · rintro ⟨e1, e2⟩ j
      by_cases hj : j.val = 0
      · have := e1 ⟨0, by omega⟩
        convert this using 2 <;> exact Fin.ext (by simp only; omega)
      · have := e2 ⟨j.val - 1, by omega⟩
        convert this using 2 <;> exact Fin.ext (by simp only; omega)
  by_cases h1 : (splitCable a (w + 1) N hN y).2 = (splitCable b (w + 1) M hM x).2
  · have h2 := key.mp h1
    simp only [h1, h2.1, h2.2, ↓reduceIte, mul_one]
    rfl
  · rw [ite_eq_right h1, mul_zero]
    by_cases h3 : (splitCable a 1 (a + 1) rfl (splitCable (a + 1) w N (by omega) y).1).2 =
        (splitCable b 1 (b + 1) rfl (splitCable (b + 1) w M (by omega) x).1).2
    · have h4 : ¬ (splitCable (a + 1) w N (by omega) y).2 = (splitCable (b + 1) w M (by omega) x).2 :=
        fun h4 => h1 (key.mpr ⟨h3, h4⟩)
      simp only [h4, ↓reduceIte, mul_zero]
    · simp only [h3, ↓reduceIte, mul_zero, zero_mul]

/-! ### Pair tests beside spectators -/

/-- **The positions of a cable after `k` new wires are inserted after its first `a` wires.** -/
def insertShift (a k : ℕ) {M N : ℕ} (h : M + k = N) (i : Fin M) : Fin N :=
  ⟨if i.val < a then i.val else i.val + k, by split_ifs <;> omega⟩

/-- The inserted shift fixes indices below `a` and adds `k` to the others. -/
theorem insertShift_val (a k : ℕ) {M N : ℕ} (h : M + k = N) (i : Fin M) :
    (insertShift a k h i).val = if i.val < a then i.val else i.val + k := rfl

include self fix natural in
/-- **Pair tests between spectators pass a matrix beside the spectators.** -/
theorem spectatorPairTest_withSpectators {m k : ℕ} (X : Matrix (Fin (m + k + 2) → C) (Fin (m + 2) → C) ℂ)
    (w : ℕ) (i j : Fin (m + (w + 1) + 2)) (hi : m + 2 ≤ i.val) (hj : m + 2 ≤ j.val) :
    physicalCopyPairTest (n := m + (w + 1) + k) R square braid (insertShift (m + 2) k (by omega) i)
          (insertShift (m + 2) k (by omega) j) *
        withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
          (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X =
      withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
          (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X *
        physicalCopyPairTest (n := m + (w + 1)) R square braid i j := by
  by_cases hij : i = j
  · subst hij
    rw [physicalCopyPairTest_same, physicalCopyPairTest_same, Matrix.one_mul, Matrix.mul_one]
  cases w with
  | zero => exact absurd (Fin.ext (by omega)) hij
  | succ w =>
    have hs := physicalCopyPairTest_localize (m := w) (n := m + (w + 1 + 1)) R square braid self fix natural
      (spectatorEmb (m + 2) (w + 1 + 1) (m + (w + 1 + 1) + 2) (by omega)) (spectatorEmb_consecutive (by omega))
      ⟨i.val - (m + 2), by omega⟩ ⟨j.val - (m + 2), by omega⟩
    have ht := physicalCopyPairTest_localize (m := w) (n := m + (w + 1 + 1) + k) R square braid self fix natural
      (spectatorEmb (m + k + 2) (w + 1 + 1) (m + (w + 1 + 1) + k + 2) (by omega)) (spectatorEmb_consecutive (by omega))
      ⟨i.val - (m + 2), by omega⟩ ⟨j.val - (m + 2), by omega⟩
    have si : spectatorEmb (m + 2) (w + 1 + 1) (m + (w + 1 + 1) + 2) (by omega) ⟨i.val - (m + 2), by omega⟩ = i :=
      Fin.ext (show m + 2 + (i.val - (m + 2)) = i.val by omega)
    have sj : spectatorEmb (m + 2) (w + 1 + 1) (m + (w + 1 + 1) + 2) (by omega) ⟨j.val - (m + 2), by omega⟩ = j :=
      Fin.ext (show m + 2 + (j.val - (m + 2)) = j.val by omega)
    have ti : spectatorEmb (m + k + 2) (w + 1 + 1) (m + (w + 1 + 1) + k + 2) (by omega)
        ⟨i.val - (m + 2), by omega⟩ = insertShift (m + 2) k (by omega) i :=
      Fin.ext (by rw [insertShift_val, ite_eq_right (by omega)]; show m + k + 2 + (i.val - (m + 2)) = i.val + k; omega)
    have tj : spectatorEmb (m + k + 2) (w + 1 + 1) (m + (w + 1 + 1) + k + 2) (by omega)
        ⟨j.val - (m + 2), by omega⟩ = insertShift (m + 2) k (by omega) j :=
      Fin.ext (by rw [insertShift_val, ite_eq_right (by omega)]; show m + k + 2 + (j.val - (m + 2)) = j.val + k; omega)
    rw [si, sj] at hs
    rw [ti, tj] at ht
    rw [← hs, ← ht]
    exact localizeMatrix_spectator_mul_withSpectators _ _ _ X

omit [Fintype C] [DecidableEq C] in
/-- **Moving an intertwining along conjugations**: if `A₀ W = W B₀`, `ρt W = W ρs` with `ρs` invertible, and `A`,
`B` are the conjugates of `A₀`, `B₀` by `ρt`, `ρs`, then `A W = W B`. -/
theorem mul_eq_mul_of_conj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A A₀ ρt : Matrix α α ℂ) (B B₀ ρs ρs' : Matrix β β ℂ) (W : Matrix α β ℂ)
    (h₀ : A₀ * W = W * B₀) (hρ : ρt * W = W * ρs) (hA : A * ρt = ρt * A₀) (hB : B * ρs = ρs * B₀)
    (inv : ρs * ρs' = 1) : A * W = W * B := by
  calc A * W = A * W * (ρs * ρs') := by rw [inv, Matrix.mul_one]
    _ = A * ρt * W * ρs' := by
      rw [Matrix.mul_assoc A W, ← Matrix.mul_assoc W, ← hρ]
      simp only [Matrix.mul_assoc]
    _ = ρt * (A₀ * W) * ρs' := by
      rw [hA]
      simp only [Matrix.mul_assoc]
    _ = ρt * W * B₀ * ρs' := by
      rw [h₀]
      simp only [Matrix.mul_assoc]
    _ = W * (B * ρs) * ρs' := by
      rw [hρ, hB]
      simp only [Matrix.mul_assoc]
    _ = W * B := by rw [Matrix.mul_assoc, Matrix.mul_assoc, inv, Matrix.mul_one]

include self fix natural in
/-- **Pair tests pass a matrix beside any number of spectators** once they pass it beside one spectator: a test with
a far spectator is a test with the first spectator moved by an exchange of the spectators, which passes the matrix, and
a test on the first wires is the test of the matrix beside one spectator. -/
theorem withSpectators_pairTest_intertwine {m k : ℕ} (X : Matrix (Fin (m + k + 2) → C) (Fin (m + 2) → C) ℂ)
    (one : ∀ i j : Fin (m + 1 + 2),
      physicalCopyPairTest (n := m + k + 1) R square braid (insertShift (m + 2) k (by omega) i)
          (insertShift (m + 2) k (by omega) j) *
        withSpectators 1 (by omega : m + k + 2 + 1 = m + k + 1 + 2) (by omega : m + 2 + 1 = m + 1 + 2) X =
      withSpectators 1 (by omega : m + k + 2 + 1 = m + k + 1 + 2) (by omega : m + 2 + 1 = m + 1 + 2) X *
        physicalCopyPairTest (n := m + 1) R square braid i j)
    (w : ℕ) (i j : Fin (m + (w + 1) + 2)) :
    physicalCopyPairTest (n := m + (w + 1) + k) R square braid (insertShift (m + 2) k (by omega) i)
          (insertShift (m + 2) k (by omega) j) *
        withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
          (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X =
      withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
          (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X *
        physicalCopyPairTest (n := m + (w + 1)) R square braid i j := by
  have prefixCase (i j : Fin (m + (w + 1) + 2)) (hi : i.val < m + 3) (hj : j.val < m + 3) :
      physicalCopyPairTest (n := m + (w + 1) + k) R square braid (insertShift (m + 2) k (by omega) i)
            (insertShift (m + 2) k (by omega) j) *
          withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
            (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X =
        withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
            (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X *
          physicalCopyPairTest (n := m + (w + 1)) R square braid i j := by
    have src : physicalCopyPairTest (n := m + (w + 1)) R square braid i j =
        withSpectators w (by omega : m + 1 + 2 + w = m + (w + 1) + 2) (by omega : m + 1 + 2 + w = m + (w + 1) + 2)
          (physicalCopyPairTest (n := m + 1) R square braid ⟨i, hi⟩ ⟨j, hj⟩) :=
      (withSpectators_pairTest R square braid self fix natural (m := m + 1) (N := m + (w + 1)) w (by omega)
        ⟨i, hi⟩ ⟨j, hj⟩).symm
    have tgt : physicalCopyPairTest (n := m + (w + 1) + k) R square braid (insertShift (m + 2) k (by omega) i)
          (insertShift (m + 2) k (by omega) j) =
        withSpectators w (by omega : m + k + 1 + 2 + w = m + (w + 1) + k + 2)
          (by omega : m + k + 1 + 2 + w = m + (w + 1) + k + 2)
          (physicalCopyPairTest (n := m + k + 1) R square braid
            (insertShift (m + 2) k (by omega : m + 1 + 2 + k = m + k + 1 + 2) ⟨i, hi⟩)
            (insertShift (m + 2) k (by omega : m + 1 + 2 + k = m + k + 1 + 2) ⟨j, hj⟩)) :=
      (withSpectators_pairTest R square braid self fix natural (m := m + k + 1) (N := m + (w + 1) + k) w (by omega)
        (insertShift (m + 2) k (by omega : m + 1 + 2 + k = m + k + 1 + 2) ⟨i, hi⟩)
        (insertShift (m + 2) k (by omega : m + 1 + 2 + k = m + k + 1 + 2) ⟨j, hj⟩)).symm
    rw [src, tgt, withSpectators_succ, withSpectators_mul, withSpectators_mul, one]
  have oldCase (i j : Fin (m + (w + 1) + 2)) (hi : i.val < m + 2) :
      physicalCopyPairTest (n := m + (w + 1) + k) R square braid (insertShift (m + 2) k (by omega) i)
            (insertShift (m + 2) k (by omega) j) *
          withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
            (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X =
        withSpectators (w + 1) (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2)
            (by omega : m + 2 + (w + 1) = m + (w + 1) + 2) X *
          physicalCopyPairTest (n := m + (w + 1)) R square braid i j := by
    by_cases hj : j.val < m + 3
    · exact prefixCase i j (by omega) hj
    obtain ⟨t, ht⟩ : ∃ t : Fin (w + 1), t.val = j.val - (m + 2) := ⟨⟨j.val - (m + 2), by omega⟩, rfl⟩
    have cs := spectatorEmb_consecutive (a := m + 2) (W := w) (N := m + (w + 1) + 1) (by omega)
    have ct := spectatorEmb_consecutive (a := m + k + 2) (W := w) (N := m + (w + 1) + k + 1) (by omega)
    have h₀ := prefixCase i ⟨m + 2, by omega⟩ (by omega) (by simp only; omega)
    -- the exchange of the spectators `0` and `t`, on the source and on the target
    have viaS (x : Fin (w + 1)) :
        Perm.viaEmbeddingHom (spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega)) (Equiv.swap 0 t)
          (spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega) x) =
        spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega) (Equiv.swap 0 t x) :=
      Perm.viaEmbedding_apply _ _ x
    have viaT (x : Fin (w + 1)) :
        Perm.viaEmbeddingHom (spectatorEmb (m + k + 2) (w + 1) (m + (w + 1) + k + 1 + 1) (by omega)) (Equiv.swap 0 t)
          (spectatorEmb (m + k + 2) (w + 1) (m + (w + 1) + k + 1 + 1) (by omega) x) =
        spectatorEmb (m + k + 2) (w + 1) (m + (w + 1) + k + 1 + 1) (by omega) (Equiv.swap 0 t x) :=
      Perm.viaEmbedding_apply _ _ x
    have fixS : Perm.viaEmbeddingHom (spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega))
        (Equiv.swap 0 t) i = i := by
      apply Perm.viaEmbedding_apply_of_notMem
      rintro ⟨x, hx⟩
      have := congrArg Fin.val hx
      change m + 2 + x.val = i.val at this
      omega
    have fixT : Perm.viaEmbeddingHom (spectatorEmb (m + k + 2) (w + 1) (m + (w + 1) + k + 1 + 1) (by omega))
        (Equiv.swap 0 t) (insertShift (m + 2) k (by omega) i) = insertShift (m + 2) k (by omega) i := by
      apply Perm.viaEmbedding_apply_of_notMem
      rintro ⟨x, hx⟩
      have := congrArg Fin.val hx
      rw [insertShift_val, ite_eq_left hi] at this
      change m + k + 2 + x.val = i.val at this
      omega
    have firstS : spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega) 0 = ⟨m + 2, by omega⟩ :=
      Fin.ext (show m + 2 + 0 = m + 2 by omega)
    have firstT : spectatorEmb (m + k + 2) (w + 1) (m + (w + 1) + k + 1 + 1) (by omega) 0 =
        insertShift (m + 2) k (M := m + (w + 1) + 2) (by omega) ⟨m + 2, by omega⟩ :=
      Fin.ext (by rw [insertShift_val, ite_eq_right (by simp only; omega)]; show m + k + 2 + 0 = m + 2 + k; omega)
    have farS : spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega) t = j :=
      Fin.ext (show m + 2 + t.val = j.val by omega)
    have farT : spectatorEmb (m + k + 2) (w + 1) (m + (w + 1) + k + 1 + 1) (by omega) t =
        insertShift (m + 2) k (by omega) j :=
      Fin.ext (by rw [insertShift_val, ite_eq_right (by omega)]; show m + k + 2 + t.val = j.val + k; omega)
    have hB := pairTest_mul_exchange R square braid self fix
      (Perm.viaEmbeddingHom (spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega)) (Equiv.swap 0 t))
      i ⟨m + 2, by omega⟩
    rw [fixS, ← firstS, viaS, Equiv.swap_apply_left, farS, firstS] at hB
    have hA := pairTest_mul_exchange R square braid self fix
      (Perm.viaEmbeddingHom (spectatorEmb (m + k + 2) (w + 1) (m + (w + 1) + k + 1 + 1) (by omega))
        (Equiv.swap 0 t)) (insertShift (m + 2) k (by omega) i)
      (insertShift (m + 2) k (M := m + (w + 1) + 2) (by omega) ⟨m + 2, by omega⟩)
    rw [fixT, ← firstT, viaT, Equiv.swap_apply_left, farT, firstT] at hA
    have hρ := localizeMatrix_spectator_mul_withSpectators
      (by omega : m + k + 2 + (w + 1) = m + (w + 1) + k + 2) (by omega : m + 2 + (w + 1) = m + (w + 1) + 2)
      (physicalExchangeRepresentation R square braid (Equiv.swap (0 : Fin (w + 1)) t)) X
    rw [← physicalExchangeRepresentation_viaEmbedding R square braid _ ct,
      ← physicalExchangeRepresentation_viaEmbedding R square braid _ cs] at hρ
    refine mul_eq_mul_of_conj _ _ _ _ _ _
      (physicalExchangeRepresentation R square braid
        (Perm.viaEmbeddingHom (spectatorEmb (m + 2) (w + 1) (m + (w + 1) + 1 + 1) (by omega)) (Equiv.swap 0 t))⁻¹)
      _ h₀ hρ hA hB ?_
    rw [← map_mul, mul_inv_cancel, map_one]
  by_cases hi : i.val < m + 2
  · exact oldCase i j hi
  · by_cases hj : j.val < m + 2
    · rw [physicalCopyPairTest_symm R square braid self fix (insertShift (m + 2) k _ i),
        physicalCopyPairTest_symm R square braid self fix i]
      exact oldCase j i hj
    · exact spectatorPairTest_withSpectators R square braid self fix natural X w i j (by omega) (by omega)

/-! ### The copy of one slot beside one spectator -/

omit [Fintype C] in
/-- A matrix beside one spectator is the matrix with an identity wire appended. -/
theorem withSpectators_one_eq_appendWireMatrix {a b : ℕ} (X : Matrix (Fin a → C) (Fin b → C) ℂ) :
    withSpectators 1 (rfl : a + 1 = a + 1) (rfl : b + 1 = b + 1) X = appendWireMatrix X := by
  ext y x
  rw [appendWireMatrix_apply]
  simp only [withSpectators, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have last : (splitCable a 1 (a + 1) rfl y).2 = (splitCable b 1 (b + 1) rfl x).2 ↔
      y (Fin.last a) = x (Fin.last b) := by
    constructor
    · intro e
      exact congrFun e 0
    · intro e
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact e
  by_cases h : y (Fin.last a) = x (Fin.last b)
  · simp only [last.mpr h, h, ↓reduceIte, mul_one]
    rfl
  · simp only [show ¬ (splitCable a 1 (a + 1) rfl y).2 = (splitCable b 1 (b + 1) rfl x).2 from
      fun e => h (last.mp e), h, ↓reduceIte, mul_zero]

/-- An exchange with an identity wire appended is the exchange extended by the fixed last wire. -/
theorem appendWireMatrix_exchange {n : ℕ} (σ : Perm (Fin (n + 1))) :
    appendWireMatrix (physicalExchangeRepresentation R square braid σ) =
      physicalExchangeRepresentation R square braid (Perm.viaEmbeddingHom Fin.castSuccEmb σ) := by
  rw [appendWireMatrix_eq_localize,
    physicalExchangeRepresentation_viaEmbedding R square braid Fin.castSuccEmb (by intro i; rfl) σ]

include self fix natural in
/-- **The copy of one slot beside one spectator passes every pair test**, the spectator moved past the new wire. -/
theorem slotCopy_one_pairTest {n : ℕ} (i₀ : Fin (n + 2)) (i j : Fin (n + 1 + 2)) :
    physicalCopyPairTest (n := n + 1 + 1) R square braid (insertShift (n + 2) 1 (by omega) i)
        (insertShift (n + 2) 1 (by omega) j) *
      withSpectators 1 (by omega : n + 1 + 2 + 1 = n + 1 + 1 + 2) (by omega : n + 2 + 1 = n + 1 + 2)
        (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀) =
    withSpectators 1 (by omega : n + 1 + 2 + 1 = n + 1 + 1 + 2) (by omega : n + 2 + 1 = n + 1 + 2)
        (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀) *
      physicalCopyPairTest (n := n + 1) R square braid i j := by
  have one := withSpectators_one_eq_appendWireMatrix
    (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀)
  change withSpectators 1 (by omega : n + 1 + 2 + 1 = n + 1 + 1 + 2) (by omega : n + 2 + 1 = n + 1 + 2)
      (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀) =
    appendWireMatrix (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀) at one
  rw [one]
  -- the copy is the COPY of the last wire, conjugated by exchanges
  have shape : appendWireMatrix (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀) =
      physicalExchangeRepresentation R square braid
          (Perm.viaEmbeddingHom Fin.castSuccEmb
            (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
              (Equiv.swap (Fin.last (n + 1)) i₀))) *
        (appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)) *
          appendWireMatrix (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural))) *
        physicalExchangeRepresentation R square braid
          (Perm.viaEmbeddingHom Fin.castSuccEmb (Equiv.swap (Fin.last (n + 1)) i₀)⁻¹) := by
    change appendWireMatrix (physicalExchangeRepresentation R square braid
        (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) (Equiv.swap (Fin.last (n + 1)) i₀)) *
      (copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1) *
        Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)) *
      (physicalExchangeRepresentation R square braid (Equiv.swap (Fin.last (n + 1)) i₀))ᴴ) = _
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, appendWireMatrix_mul,
      appendWireMatrix_mul, appendWireMatrix_mul, appendWireMatrix_exchange, appendWireMatrix_exchange]
  -- the COPY and the regular projection beside the spectator pass the pair tests along `afterCopyPosition`
  have base : appendWireMatrix (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix
      natural)) = localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 1 + 2))
        (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)) := by
    rw [appendWireMatrix_eq_localize]
    congr 1
  have hZ (a b : Fin (n + 1 + 2)) :
      physicalCopyPairTest (n := n + 1 + 1) R square braid (afterCopyPosition (n + 1) a) (afterCopyPosition (n + 1) b) *
          (appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)) *
            appendWireMatrix (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix
              natural))) =
        (appendWireMatrix (copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)) *
            appendWireMatrix (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix
              natural))) * physicalCopyPairTest (n := n + 1) R square braid a b := by
    rw [← Matrix.mul_assoc, appendCopyLast_pairTest R square braid self fix natural (n + 1) a b, Matrix.mul_assoc,
      Matrix.mul_assoc, base, localizedRegular_commute_pairTest R square braid self fix natural]
  have position (x : Fin (n + 1 + 2)) :
      Perm.viaEmbeddingHom Fin.castSuccEmb
          (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
            (Equiv.swap (Fin.last (n + 1)) i₀))
        (afterCopyPosition (n + 1)
          (Perm.viaEmbeddingHom Fin.castSuccEmb (Equiv.swap (Fin.last (n + 1)) i₀)⁻¹ x)) =
      insertShift (n + 2) 1 (by omega) x := by
    refine Fin.lastCases ?_ (fun y => ?_) x
    · have h1 : Perm.viaEmbeddingHom Fin.castSuccEmb (Equiv.swap (Fin.last (n + 1)) i₀)⁻¹ (Fin.last (n + 2)) =
          Fin.last (n + 2) := by
        apply Perm.viaEmbedding_apply_of_notMem
        rintro ⟨z, hz⟩
        exact Fin.castSucc_ne_last z hz
      have h2 : afterCopyPosition (n + 1) (Fin.last (n + 2)) = Fin.last (n + 3) :=
        Fin.ext (by simp only [afterCopyPosition, Fin.val_last]; split_ifs <;> omega)
      have h3 : Perm.viaEmbeddingHom Fin.castSuccEmb
            (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
              (Equiv.swap (Fin.last (n + 1)) i₀)) (Fin.last (n + 3)) = Fin.last (n + 3) := by
        apply Perm.viaEmbedding_apply_of_notMem
        rintro ⟨z, hz⟩
        exact Fin.castSucc_ne_last z hz
      rw [h1, h2, h3]
      exact Fin.ext (by rw [insertShift_val]; simp only [Fin.val_last]; split_ifs <;> omega)
    · have h1 : Perm.viaEmbeddingHom Fin.castSuccEmb (Equiv.swap (Fin.last (n + 1)) i₀)⁻¹ (Fin.castSucc y) =
          Fin.castSucc ((Equiv.swap (Fin.last (n + 1)) i₀)⁻¹ y) :=
        Perm.viaEmbedding_apply _ _ y
      have h2 (z : Fin (n + 2)) : afterCopyPosition (n + 1) (Fin.castSucc z) = Fin.castSucc (Fin.castSucc z) :=
        Fin.ext (by simp only [afterCopyPosition, Fin.val_castSucc]; split_ifs <;> omega)
      have h3 (z : Fin (n + 2)) : Perm.viaEmbeddingHom Fin.castSuccEmb
            (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
              (Equiv.swap (Fin.last (n + 1)) i₀)) (Fin.castSucc (Fin.castSucc z)) =
          Fin.castSucc (Fin.castSucc (Equiv.swap (Fin.last (n + 1)) i₀ z)) :=
        (Perm.viaEmbedding_apply _ _ (Fin.castSucc z)).trans
          (congrArg Fin.castSucc (Perm.viaEmbedding_apply _ _ z))
      rw [h1, h2, h3]
      exact Fin.ext (by rw [insertShift_val]; simp)
  rw [shape, ← position i, ← position j]
  exact pairTest_intertwine_exchange R square braid self fix _ _ hZ _ _ i j

/-! ### The copies of slots beside any number of spectators -/

include self fix natural in
/-- **The copy of one slot beside spectators passes every pair test**, the spectators moved past the new wire. -/
theorem slotCopy_spectators_pairTest {n : ℕ} (i₀ : Fin (n + 2)) (w : ℕ) (i j : Fin (n + (w + 1) + 2)) :
    physicalCopyPairTest (n := n + (w + 1) + 1) R square braid (insertShift (n + 2) 1 (by omega) i)
        (insertShift (n + 2) 1 (by omega) j) *
      withSpectators (w + 1) (by omega : n + 1 + 2 + (w + 1) = n + (w + 1) + 1 + 2)
        (by omega : n + 2 + (w + 1) = n + (w + 1) + 2)
        (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀) =
    withSpectators (w + 1) (by omega : n + 1 + 2 + (w + 1) = n + (w + 1) + 1 + 2)
        (by omega : n + 2 + (w + 1) = n + (w + 1) + 2)
        (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀) *
      physicalCopyPairTest (n := n + (w + 1)) R square braid i j :=
  withSpectators_pairTest_intertwine R square braid self fix natural (m := n) (k := 1)
    (physicalRegularSlotCopy (n := n) R square braid self fix natural i₀)
    (slotCopy_one_pairTest R square braid self fix natural i₀) w i j

include self fix natural in
/-- **The copy of two slots beside spectators passes every pair test**, the spectators moved past the two new
wires. -/
theorem twoSlotCopy_spectators_pairTest {n : ℕ} (a b : Fin (n + 2)) (w : ℕ) (i j : Fin (n + (w + 1) + 2)) :
    physicalCopyPairTest (n := n + (w + 1) + 2) R square braid (insertShift (n + 2) 2 (by omega) i)
        (insertShift (n + 2) 2 (by omega) j) *
      withSpectators (w + 1) (by omega : n + 4 + (w + 1) = n + (w + 1) + 2 + 2)
        (by omega : n + 2 + (w + 1) = n + (w + 1) + 2)
        (physicalRegularTwoSlotCopy (n := n) R square braid self fix natural a b) =
    withSpectators (w + 1) (by omega : n + 4 + (w + 1) = n + (w + 1) + 2 + 2)
        (by omega : n + 2 + (w + 1) = n + (w + 1) + 2)
        (physicalRegularTwoSlotCopy (n := n) R square braid self fix natural a b) *
      physicalCopyPairTest (n := n + (w + 1)) R square braid i j := by
  have hb := slotCopy_spectators_pairTest R square braid self fix natural b w i j
  have ha := slotCopy_spectators_pairTest R square braid self fix natural a (w + 1)
    (insertShift (n + 2) 1 (by omega) i) (insertShift (n + 2) 1 (by omega) j)
  have split : withSpectators (w + 1) (by omega : n + 4 + (w + 1) = n + (w + 1) + 2 + 2)
        (by omega : n + 2 + (w + 1) = n + (w + 1) + 2)
        (physicalRegularTwoSlotCopy (n := n) R square braid self fix natural a b) =
      withSpectators (w + 1 + 1) (by omega : n + 1 + 2 + (w + 1 + 1) = n + (w + 1 + 1) + 1 + 2)
          (by omega : n + 2 + (w + 1 + 1) = n + (w + 1 + 1) + 2)
          (physicalRegularSlotCopy (n := n) R square braid self fix natural a) *
        withSpectators (w + 1) (by omega : n + 1 + 2 + (w + 1) = n + (w + 1) + 1 + 2)
          (by omega : n + 2 + (w + 1) = n + (w + 1) + 2)
          (physicalRegularSlotCopy (n := n) R square braid self fix natural b) := by
    rw [withSpectators_succ (w := w + 1), withSpectators_one_eq_appendWireMatrix, withSpectators_mul]
    rfl
  have shift (x : Fin (n + (w + 1) + 2)) :
      insertShift (n + 2) 1 (by omega : n + (w + 1 + 1) + 2 + 1 = n + (w + 1) + 2 + 2)
          (insertShift (n + 2) 1 (by omega : n + (w + 1) + 2 + 1 = n + (w + 1 + 1) + 2) x) =
        insertShift (n + 2) 2 (by omega) x :=
    Fin.ext (by simp only [insertShift_val]; split_ifs <;> omega)
  rw [split, ← Matrix.mul_assoc, ← shift i, ← shift j, ha, Matrix.mul_assoc, hb, ← Matrix.mul_assoc]

include self fix natural in
/-- **The merge of a pair beside the later pairs passes every pair test**, the later pairs moved past the merged
pair. -/
theorem pairStep_pairTest {n : ℕ} (p : ℕ) (a b : Fin (n + 2)) (i j : Fin (n + 2 * (p + 1) + 2)) :
    physicalCopyPairTest (n := n + 2 * (p + 1) + 2) R square braid (insertShift (n + 2) 2 (by omega) i)
        (insertShift (n + 2) 2 (by omega) j) *
      pairStep R square braid self fix natural (2 * (p + 1)) a b =
    pairStep R square braid self fix natural (2 * (p + 1)) a b *
      physicalCopyPairTest (n := n + 2 * (p + 1)) R square braid i j :=
  twoSlotCopy_spectators_pairTest R square braid self fix natural a b (2 * p + 1) i j

end SymPlGH.CopyPartition
