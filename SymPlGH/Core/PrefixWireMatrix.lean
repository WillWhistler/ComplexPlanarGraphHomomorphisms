module

public import SymPlGH.Core.AppendWireMatrix

/-!
# Placing a rectangular box after an unchanged prefix

The prefix can be any finite tuple of wires. The placement
commutes with composition and with adding an identity wire
on the right.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K] {a b c : ℕ}

/-- Place a rectangular box after a fixed number of identity wires. -/
def prefixWireMatrix (m : ℕ) (M : Matrix (Fin a → C) (Fin b → C) K) :
    Matrix (Fin (m + a) → C) (Fin (m + b) → C) K :=
  ((1 : Matrix (Fin m → C) (Fin m → C) K) ⊗ₖ M).submatrix
    (Fin.appendEquiv m a).symm (Fin.appendEquiv m b).symm

omit [Fintype C] in
/-- The prefix wire matrix on appended words is `M x y` when the prefixes agree and zero otherwise. -/
theorem prefixWireMatrix_append_apply {m : ℕ}
    (M : Matrix (Fin a → C) (Fin b → C) K)
    (u v : Fin m → C) (x : Fin a → C) (y : Fin b → C) :
    prefixWireMatrix m M (Fin.append u x) (Fin.append v y) = if u = v then M x y else 0 := by
  simp only [prefixWireMatrix, Matrix.submatrix_apply, show Fin.append u x =
    Fin.appendEquiv m a (u, x) from rfl, show Fin.append v y = Fin.appendEquiv m b (v, y) from rfl,
    Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

/-- Placing a box after an unchanged prefix is multiplicative. -/
theorem prefixWireMatrix_mul (m : ℕ) (M : Matrix (Fin a → C) (Fin b → C) K)
    (N : Matrix (Fin b → C) (Fin c → C) K) :
    prefixWireMatrix m (M * N) = prefixWireMatrix m M * prefixWireMatrix m N := by
  unfold prefixWireMatrix
  rw [Matrix.submatrix_mul_equiv _ _ _ (Fin.appendEquiv m b).symm,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype C] in
/-- Prefixing wires commutes with appending an identity wire. -/
theorem prefixWireMatrix_appendWireMatrix (m : ℕ) (M : Matrix (Fin a → C) (Fin b → C) K) :
    prefixWireMatrix m (appendWireMatrix M) = appendWireMatrix (prefixWireMatrix m M) := by
  ext x y
  obtain ⟨⟨u, x⟩, rfl⟩ := (Fin.appendEquiv m (a + 1)).surjective x
  obtain ⟨⟨v, y⟩, rfl⟩ := (Fin.appendEquiv m (b + 1)).surjective y
  obtain ⟨⟨p, x⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (a + 1) => C)).surjective x
  obtain ⟨⟨q, y⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (b + 1) => C)).surjective y
  change prefixWireMatrix m (appendWireMatrix M)
      (Fin.append u (Fin.snoc x p)) (Fin.append v (Fin.snoc y q)) =
    appendWireMatrix (a := m + a) (b := m + b) (prefixWireMatrix m M)
      (Fin.append (m := m) (n := a + 1) u (Fin.snoc x p))
      (Fin.append (m := m) (n := b + 1) v (Fin.snoc y q))
  rw [prefixWireMatrix_append_apply, Fin.append_snoc, Fin.append_snoc]
  simp only [appendWireMatrix_apply, Fin.snoc_last, Fin.init_snoc, prefixWireMatrix_append_apply]
  by_cases same : u = v <;> by_cases tail : p = q <;> simp [same, tail]

/-- Prefixing `m` wires is localising the matrix to the positions after the prefix. -/
theorem prefixWireMatrix_eq_localize (m : ℕ) (M : Matrix (Fin a → C) (Fin a → C) K) :
    prefixWireMatrix m M = localizeMatrix (Fin.natAddEmb m) M := by
  ext x y
  obtain ⟨⟨u, x⟩, rfl⟩ := (Fin.appendEquiv m a).surjective x
  obtain ⟨⟨v, y⟩, rfl⟩ := (Fin.appendEquiv m a).surjective y
  change prefixWireMatrix m M (Fin.append u x) (Fin.append v y) =
    localizeMatrix (Fin.natAddEmb m) M (Fin.append u x) (Fin.append v y)
  have off : EqualOffPorts (Fin.natAddEmb m) (Fin.append u x) (Fin.append v y) ↔ u = v := by
    constructor
    · intro h
      funext i
      have before : i.castAdd a ∉ Set.range (Fin.natAddEmb m : Fin a ↪ Fin (m + a)) := by
        rintro ⟨j, hj⟩
        have value : m + j.val = i.val := congrArg Fin.val hj
        have := i.isLt
        omega
      simpa only [Fin.append_left] using h _ before
    · rintro rfl i hi
      obtain ⟨j | j, rfl⟩ := (@finSumFinEquiv m a).surjective i
      · simp only [finSumFinEquiv_apply_left, Fin.append_left]
      · exact (hi ⟨j, rfl⟩).elim
  rw [prefixWireMatrix_append_apply, localizeMatrix_apply, off]
  have row : Fin.append u x ∘ Fin.natAddEmb m = x := funext fun i => Fin.append_right _ _ _
  have col : Fin.append v y ∘ Fin.natAddEmb m = y := funext fun i => Fin.append_right _ _ _
  rw [row, col]
  by_cases same : u = v <;> simp [same]

omit [Fintype C] in
/-- Placing the last-wire COPY after a prefix gives the last-wire
COPY of the larger tuple. -/
theorem prefixWireMatrix_copyLastWireMatrix (m a : ℕ) :
    prefixWireMatrix m (copyLastWireMatrix (C := C) (K := K) (n := a)) =
      copyLastWireMatrix (n := m + a) := by
  ext x y
  obtain ⟨⟨u, x⟩, rfl⟩ := (Fin.appendEquiv m (a + 2)).surjective x
  obtain ⟨⟨v, y⟩, rfl⟩ := (Fin.appendEquiv m (a + 1)).surjective y
  change prefixWireMatrix m (copyLastWireMatrix (n := a))
      (Fin.append u x) (Fin.append v y) = copyLastWireMatrix (C := C) (K := K) (n := m + a)
      (Fin.append (m := m) (n := a + 2) u x) (Fin.append (m := m) (n := a + 1) v y)
  have last : Fin.natAdd m (Fin.last a) = Fin.last (m + a) := Fin.natAdd_last
  have extend : appendLastCopy (n := m + a) (Fin.append (m := m) (n := a + 1) v y) =
      Fin.append v (appendLastCopy y) := by
    simp only [appendLastCopy, Fin.append_snoc, ← last, Fin.append_right]
  rw [prefixWireMatrix_append_apply]
  unfold copyLastWireMatrix
  rw [extend]
  have read : Fin.append v (appendLastCopy y) = Fin.append u x ↔ v = u ∧ appendLastCopy y = x := by
    change Fin.appendEquiv m (a + 2) (v, appendLastCopy y) = Fin.appendEquiv m (a + 2) (u, x) ↔ _
    simp
  by_cases left : v = u
  · subst v
    by_cases right : appendLastCopy y = x <;> simp [read, right]
  · simp [read, left, Ne.symm left]

end SymPlGH.CopyPartition
