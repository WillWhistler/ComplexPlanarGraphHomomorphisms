module

public import SymPlGH.Core.InterleavedCopyOrderedPassage
public import SymPlGH.Core.RegularProductMatchingSupport

/-!
# Naturality of a placed two-port box

A consecutive placement tensors the box with identity cables
before and after its two ports. This places a local naturality
equation on the ordered word without changing the box.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

private theorem horizontalCableMatrix_identity_right {m n : ℕ}
    (M : Matrix (Fin m → C) (Fin m → C) ℂ) :
    horizontalCableMatrix M (1 : Matrix (Fin n → C) (Fin n → C) ℂ) =
      localizeMatrix (Fin.castAddEmb n) M := by
  ext y x
  obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv m n).surjective y
  obtain ⟨⟨c, d⟩, rfl⟩ := (Fin.appendEquiv m n).surjective x
  have read := congrFun (congrFun (localizeMatrix_castAdd_submatrix_append (a := m) (b := n) M) (a, b)) (c, d)
  change localizeMatrix (Fin.castAddEmb n) M (Fin.append a b) (Fin.append c d) = M a c * (1 : Matrix _ _ ℂ) b d at read
  change horizontalCableMatrix M (1 : Matrix (Fin n → C) (Fin n → C) ℂ) (Fin.append a b) (Fin.append c d) = _
  rw [horizontalCableMatrix_append_apply]
  exact read.symm

private theorem localizeMatrix_changeCableWidth {m a b : ℕ} (h : a = b)
    (f : Fin m ↪ Fin b) (M : Matrix (Fin m → C) (Fin m → C) ℂ) :
    (localizeMatrix f M).submatrix (cableAssignmentEquiv h) (cableAssignmentEquiv h) =
      localizeMatrix (f.trans (finCongr h.symm).toEmbedding) M := by
  subst b
  rfl

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {n : ℕ}

/-- The local two-port naturality law holds at every consecutive placement. -/
theorem MatrixPassNatural.localize_adjacent_wire_ports
    (pass : Matrix (Y × C) (C × Y) ℂ) (M : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (natural : MatrixPassNatural (orderedCablePassage pass 2) (orderedCablePassage pass 2) M)
    (i : Fin (n + 1)) :
    MatrixPassNatural (orderedCablePassage pass (n + 2)) (orderedCablePassage pass (n + 2))
      (localizeMatrix (adjacentWirePorts i) M) := by
  let a := i.val
  let b := n - a
  let g : Fin 2 ↪ Fin ((a + 2) + b) :=
    (Fin.natAddEmb a : Fin 2 ↪ Fin (a + 2)).trans (Fin.castAddEmb b)
  have h : n + 2 = (a + 2) + b := by have := i.isLt; dsimp [a, b]; omega
  have before := MatrixPassNatural.horizontalCableMatrix pass
    (MatrixPassNatural.one (orderedCablePassage pass a)) natural
  change MatrixPassNatural (orderedCablePassage pass (a + 2)) (orderedCablePassage pass (a + 2))
    (prefixWireMatrix a M) at before
  have placed := MatrixPassNatural.horizontalCableMatrix pass before
    (MatrixPassNatural.one (orderedCablePassage pass b))
  rw [horizontalCableMatrix_identity_right, prefixWireMatrix_eq_localize, localizeMatrix_trans] at placed
  have adjust := MatrixPassNatural.change_cable_width pass placed h h
  have ports : g.trans (finCongr h.symm).toEmbedding = adjacentWirePorts i := by
    apply Function.Embedding.ext
    intro j
    exact Fin.ext rfl
  rw [localizeMatrix_changeCableWidth] at adjust
  change MatrixPassNatural (orderedCablePassage pass (n + 2)) (orderedCablePassage pass (n + 2))
    (localizeMatrix (g.trans (finCongr h.symm).toEmbedding) M) at adjust
  rwa [ports] at adjust

end SymPlGH.CopyPartition
