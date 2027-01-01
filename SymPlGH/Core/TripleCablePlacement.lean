module

public import SymPlGH.Core.RegularProductMatchingSupport

/-!
# The two adjacent placements on a triple cable

The consecutive prefix and suffix hold the first two and the
last two blocks. Their localized operators are the corresponding
two-block matrices tensored with the identity on the omitted block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*}

/-- Right-associated coordinates for three equal cable blocks. -/
def cableTripleAssignmentEquiv (q : ℕ) :
    ((Fin q → C) × ((Fin q → C) × (Fin q → C))) ≃ (Fin (q + (q + q)) → C) :=
  ((Equiv.refl (Fin q → C)).prodCongr (Fin.appendEquiv q q)).trans (Fin.appendEquiv q (q + q))

/-- The first two blocks in a cable of three. -/
def cableTriplePrefix (q : ℕ) : Fin (q + q) ↪ Fin (q + (q + q)) :=
  (Fin.castAddEmb q).trans (finCongr (Nat.add_assoc q q q)).toEmbedding

private theorem cableTripleAssignmentEquiv_alt (q : ℕ) :
    cableTripleAssignmentEquiv (C := C) q =
      (((Equiv.prodAssoc (Fin q → C) (Fin q → C) (Fin q → C)).symm.trans
        ((Fin.appendEquiv q q).prodCongr (Equiv.refl (Fin q → C)))).trans
          (Fin.appendEquiv (q + q) q)).trans
        (Equiv.arrowCongr (finCongr (Nat.add_assoc q q q)) (Equiv.refl C)) := by
  apply Equiv.ext
  rintro ⟨x, y, z⟩
  funext j
  change Fin.append x (Fin.append y z) j =
    Fin.append (Fin.append x y) z ((finCongr (Nat.add_assoc q q q)).symm j)
  have compare := congrFun (Fin.append_assoc x y z) ((finCongr (Nat.add_assoc q q q)).symm j)
  change Fin.append (Fin.append x y) z ((finCongr (Nat.add_assoc q q q)).symm j) =
    Fin.append x (Fin.append y z) ((finCongr (Nat.add_assoc q q q))
      ((finCongr (Nat.add_assoc q q q)).symm j)) at compare
  rw [Equiv.apply_symm_apply] at compare
  exact compare.symm

/-- At the prefix position `i` of the first two cables, the triple cable assignment takes the value
    of `x.1` followed by `x.2.1` at `i`. -/
theorem cableTripleAssignmentEquiv_apply_prefix {q : ℕ}
    (x : (Fin q → C) × ((Fin q → C) × (Fin q → C))) (i : Fin (q + q)) :
    cableTripleAssignmentEquiv q x (cableTriplePrefix q i) =
      Fin.append x.1 x.2.1 i := by
  rw [cableTripleAssignmentEquiv_alt]
  change Fin.append (Fin.append x.1 x.2.1) x.2.2
    (((finCongr (Nat.add_assoc q q q)).symm) ((finCongr (Nat.add_assoc q q q)) (i.castAdd q))) = _
  rw [Equiv.symm_apply_apply, Fin.append_left]

/-- At position `q + i`, the triple cable assignment takes the value of `x.2.1` followed by `x.2.2`
    at `i`. -/
theorem cableTripleAssignmentEquiv_apply_suffix {q : ℕ}
    (x : (Fin q → C) × ((Fin q → C) × (Fin q → C))) (i : Fin (q + q)) :
    cableTripleAssignmentEquiv q x (Fin.natAdd q i) = Fin.append x.2.1 x.2.2 i :=
  Fin.append_right _ _ _

variable [Fintype C] [DecidableEq C]

private theorem localizeMatrix_alongEquiv {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (M : Matrix (I → C) (I → C) ℂ) :
    (localizeMatrix e.toEmbedding M).submatrix (Equiv.arrowCongr e (Equiv.refl C))
      (Equiv.arrowCongr e (Equiv.refl C)) = M := by
  ext x y
  let E := Equiv.arrowCongr e (Equiv.refl C)
  change localizeMatrix e.toEmbedding M (E x) (E y) = M x y
  have off : EqualOffPorts e.toEmbedding (E x) (E y) := by
    intro a missing
    exact (missing (e.surjective a)).elim
  have read (z : I → C) : (E z) ∘ e.toEmbedding = z := by
    funext i
    change z (e.symm (e i)) = z i
    rw [Equiv.symm_apply_apply]
  rw [localizeMatrix_apply, ite_eq_left off, read, read]

variable {q : ℕ}

local notation "H" => (Fin q → C)
local notation "W" => (Fin (q + q) → C)
local notation "a" => Fin.appendEquiv (α := C) q q
local notation "v" => cableTripleAssignmentEquiv (C := C) q
local notation "t" => Equiv.symm (Equiv.prodAssoc H H H)

/-- The first two blocks form a tensor factor in the numbered
triple cable. -/
theorem localizeMatrix_cableTriplePrefix (M : Matrix W W ℂ) :
    (localizeMatrix (cableTriplePrefix q) M).submatrix v v =
      ((M.submatrix a a) ⊗ₖ (1 : Matrix H H ℂ)).submatrix t t := by
  let e := finCongr (Nat.add_assoc q q q)
  let w := Fin.appendEquiv (α := C) (q + q) q
  let u := (Equiv.prodCongr a (Equiv.refl H))
  let F : Matrix (Fin ((q + q) + q) → C) (Fin ((q + q) + q) → C) ℂ :=
    localizeMatrix (Fin.castAddEmb q) M
  have prep : localizeMatrix (cableTriplePrefix q) M = localizeMatrix e.toEmbedding F :=
    (localizeMatrix_trans (Fin.castAddEmb q) e.toEmbedding M).symm
  rw [prep, cableTripleAssignmentEquiv_alt]
  change ((localizeMatrix e.toEmbedding F).submatrix (Equiv.arrowCongr e (Equiv.refl C))
    (Equiv.arrowCongr e (Equiv.refl C))).submatrix (w ∘ u ∘ t) (w ∘ u ∘ t) = _
  rw [localizeMatrix_alongEquiv]
  change ((F.submatrix w w).submatrix u u).submatrix t t = _
  rw [localizeMatrix_castAdd_submatrix_append]
  rfl

/-- The last two blocks form a tensor factor in the numbered
triple cable. -/
theorem localizeMatrix_cableTripleSuffix (M : Matrix W W ℂ) :
    (localizeMatrix (Fin.natAddEmb q) M).submatrix v v =
      (1 : Matrix H H ℂ) ⊗ₖ (M.submatrix a a) := by
  let w := Fin.appendEquiv (α := C) q (q + q)
  let u := Equiv.prodCongr (Equiv.refl H) a
  change (((localizeMatrix (Fin.natAddEmb q) M).submatrix w w).submatrix u u) = _
  rw [localizeMatrix_natAdd_submatrix_append]
  rfl

end SymPlGH.CopyPartition
