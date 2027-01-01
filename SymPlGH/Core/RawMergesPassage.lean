module

public import SymPlGH.Core.Physical.PhysicalRawMerges
public import SymPlGH.Core.LastReferenceAnchorPassage

/-!
# The raw merges of pairs are natural for the cable of a magic passage (Sections 13 and 15)

Section 13 (assuming the braid relations, opposite passages inverse, and naturality for the products, units
and their adjoints, the passage through a carrier is natural for the COPY and for the exchanges; the passage
through a word is the successive passage through its letters; the merges `β_i = m(I ⊗ γ_i)`), Section 15 (the
merges of the adjoined slots with the old ones, one pair at a time).

For a magic passage `P` of a point type `C` through a carrier, the ordered cable of `P` over the wires of a cable
(`orderedCablePassage`) is natural (`MatrixPassNatural`) for:

* the COPY of the last wire (`copyLastWireMatrix_orderedPassNatural`: the copy squares of the magic blocks, placed
  after the other wires);
* a matrix beside spectator wires (`MatrixPassNatural.withSpectators`, the cable splitting at the spectators,
  `orderedCablePassage_splitCable`), and beside one appended wire (`MatrixPassNatural.appendWire`);
* given its naturality for the coherent exchanges at every width, the raw copies of slots, of two slots, of two slots
  beside spectators, and the raw merges of `p` pairs (`MatrixPassNatural.rawSlotCopy`, `rawTwoSlotCopy`,
  `rawPairStep`, `rawPairMerges`), each made of exchanges, the COPY of the last wire and spectators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C Y : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]

omit [Fintype C] [DecidableEq C] in
/-- The split of a cable of `a + w` wires is the inverse of the append of tuples. -/
theorem splitCable_eq_appendEquiv (a w : ℕ) :
    splitCable (C := C) a w (a + w) rfl = (Fin.appendEquiv a w).symm :=
  Equiv.ext fun _ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

omit [Fintype C] [DecidableEq C] in
/-- **The cable splits at the spectators**: the ordered cable over `a + w` wires is the successive passage of the
cables over the first `a` and the last `w` wires. -/
theorem orderedCablePassage_splitCable (P : Matrix (Y × C) (C × Y) ℂ) (a w N : ℕ) (h : a + w = N) :
    orderedCablePassage P N =
      reindexMatrixPassage (splitCable a w N h)
        (successiveCablePassage (orderedCablePassage P a) (orderedCablePassage P w)) := by
  subst h
  rw [splitCable_eq_appendEquiv]
  exact orderedCablePassage_append P a w

/-- **A matrix beside spectator wires is natural** when the matrix is natural on its own wires. -/
theorem MatrixPassNatural.withSpectators (P : Matrix (Y × C) (C × Y) ℂ) (w : ℕ) {a b N M : ℕ}
    (hN : a + w = N) (hM : b + w = M) {X : Matrix (Fin a → C) (Fin b → C) ℂ}
    (natural : MatrixPassNatural (orderedCablePassage P b) (orderedCablePassage P a) X) :
    MatrixPassNatural (orderedCablePassage P M) (orderedCablePassage P N)
      (SymPlGH.CopyPartition.withSpectators w hN hM X) := by
  rw [orderedCablePassage_splitCable P b w M hM, orderedCablePassage_splitCable P a w N hN]
  exact (natural.kronecker (MatrixPassNatural.one (orderedCablePassage P w))).reindex
    (splitCable b w M hM) (splitCable a w N hN)

omit [Fintype C] in
/-- An appended identity wire is the horizontal product with the identity of one wire. -/
theorem appendWireMatrix_eq_horizontal {a b : ℕ} (X : Matrix (Fin a → C) (Fin b → C) ℂ) :
    appendWireMatrix X = horizontalCableMatrix X (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) := by
  ext x y
  rw [appendWireMatrix_apply]
  change _ = X (fun i => x (Fin.castAdd 1 i)) (fun i => y (Fin.castAdd 1 i)) *
    (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) (fun j => x (Fin.natAdd a j)) (fun j => y (Fin.natAdd b j))
  have e : ((fun j : Fin 1 => x (Fin.natAdd a j)) = fun j => y (Fin.natAdd b j)) ↔
      x (Fin.last a) = y (Fin.last b) := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext j
      fin_cases j
      exact h
  rw [Matrix.one_apply]
  by_cases h : x (Fin.last a) = y (Fin.last b)
  · rw [ite_eq_left h, ite_eq_left (e.mpr h), mul_one]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h')), mul_zero]

/-- **A matrix with an appended identity wire is natural** when the matrix is natural. -/
theorem MatrixPassNatural.appendWire (P : Matrix (Y × C) (C × Y) ℂ) {a b : ℕ} {X : Matrix (Fin a → C) (Fin b → C) ℂ}
    (natural : MatrixPassNatural (orderedCablePassage P b) (orderedCablePassage P a) X) :
    MatrixPassNatural (orderedCablePassage P (b + 1)) (orderedCablePassage P (a + 1)) (appendWireMatrix X) := by
  rw [appendWireMatrix_eq_horizontal]
  exact natural.horizontalCableMatrix P (MatrixPassNatural.one (orderedCablePassage P 1))

section Raw

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (self : Rᴴ = R) (P : Matrix (Y × C) (C × Y) ℂ) (magic : CheckerboardBlockProjections P)
  (exch : ∀ (m : ℕ) (π : Perm (Fin (m + 2))), MatrixPassNatural (orderedCablePassage P (m + 2))
    (orderedCablePassage P (m + 2)) (physicalExchangeRepresentation (n := m + 1) R square braid π))

include self exch in
/-- The adjoint of a coherent exchange is natural, being the inverse exchange. -/
theorem MatrixPassNatural.exchange_adjoint (m : ℕ) (π : Perm (Fin (m + 2))) :
    MatrixPassNatural (orderedCablePassage P (m + 2)) (orderedCablePassage P (m + 2))
      (physicalExchangeRepresentation (n := m + 1) R square braid π)ᴴ := by
  rw [physicalExchangeRepresentation_conjTranspose R square braid self]
  exact exch m π⁻¹

include self magic exch in
/-- **The raw copy of a slot is natural** (exchanges, the COPY of the last wire, exchanges back). -/
theorem MatrixPassNatural.rawSlotCopy (i : Fin (n + 2)) :
    MatrixPassNatural (orderedCablePassage P (n + 2)) (orderedCablePassage P (n + 3))
      (SymPlGH.CopyPartition.rawSlotCopy (n := n) R square braid i) :=
  ((exch (n + 1) _).mul (copyLastWireMatrix_orderedPassNatural P magic (n + 1))).mul
    (MatrixPassNatural.exchange_adjoint R square braid self P exch n _)

include self magic exch in
/-- **The raw copy of two slots is natural.** -/
theorem MatrixPassNatural.rawTwoSlotCopy (a b : Fin (n + 2)) :
    MatrixPassNatural (orderedCablePassage P (n + 2)) (orderedCablePassage P (n + 4))
      (SymPlGH.CopyPartition.rawTwoSlotCopy (n := n) R square braid a b) :=
  (MatrixPassNatural.appendWire P (MatrixPassNatural.rawSlotCopy R square braid self P magic exch a)).mul
    (MatrixPassNatural.rawSlotCopy R square braid self P magic exch b)

include self magic exch in
/-- **The raw copy of two slots beside spectators is natural.** -/
theorem MatrixPassNatural.rawPairStep (w : ℕ) (a b : Fin (n + 2)) :
    MatrixPassNatural (orderedCablePassage P (n + w + 2)) (orderedCablePassage P (n + w + 4))
      (SymPlGH.CopyPartition.rawPairStep (n := n) R square braid w a b) :=
  MatrixPassNatural.withSpectators P w _ _ (MatrixPassNatural.rawTwoSlotCopy R square braid self P magic exch a b)

include self magic exch in
/-- **The raw merges of `p` pairs are natural for the cable of a magic passage** (Lemma 15.17, the merges one pair at
a time), given its naturality for the coherent exchanges. -/
theorem MatrixPassNatural.rawPairMerges : ∀ (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)),
    MatrixPassNatural (orderedCablePassage P (n + 2)) (orderedCablePassage P (n + 2 * p + 2))
      (SymPlGH.CopyPartition.rawPairMerges (n := n) R square braid p c)
  | 0, _ => MatrixPassNatural.one _
  | p + 1, c => (MatrixPassNatural.rawPairStep R square braid self P magic exch (2 * p) (c 0).1 (c 0).2).mul
      (MatrixPassNatural.rawPairMerges p fun j => c j.succ)

end Raw

end SymPlGH.CopyPartition
