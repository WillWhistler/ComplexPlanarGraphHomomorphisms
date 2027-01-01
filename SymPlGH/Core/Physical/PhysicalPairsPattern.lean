module

public import SymPlGH.Core.Physical.PhysicalSpectatorCrossing

/-!
# The range of the merges of several pairs is the equality pattern of all the pairs (Sections 13 and 15)

Section 13: for a pattern, `o : 1 → A` denotes its indicator. Its multiplication is a central
orthogonal projection even in the original algebra; Section 13 (the merges copy slots of the regular frame),
Section 15 (the copies of the regular algebra indexed by the position pairs; with several independent pairs the
merges are made one pair at a time).

On a cable of `n + 2 * p + 2` wires, the first `n + 2` carrying the regular projection and pair `j` on the wires
`n + 2 + 2 j`, `n + 3 + 2 j`:

* `pairsTests p c`: the product of the pair tests of each pair with the old slots of its position pair `c j`;
  `pairsTests_succ`: the tests of `p + 1` pairs are the tests of the first pair beside the tests of the later pairs,
  moved two wires on;
* `pairMerges_mul_adjoint`: the range of the merges of the pairs at the position pairs `c` (`pairMerges`) is the
  regular projection of the old wires times `pairsTests p c`: the merge of the first pair passes the tests of the
  later pairs (`pairStep_pairTest`), and its own range is the pattern of the first pair (`pairStep_range`).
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

variable {n : ℕ}

/-- The pair tests of pair `j` with the old slots `a`, `b`, on a cable of `n + 2 * p + 2` wires. -/
abbrev pairTests (p : ℕ) (a b : Fin (n + 2)) (j : ℕ) (hj : j < p) :
    Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2 * p + 2) → C) ℂ :=
  physicalCopyPairTest (n := n + 2 * p) R square braid (Fin.castLEEmb (by omega) a) ⟨n + 2 + 2 * j, by omega⟩ *
    physicalCopyPairTest (n := n + 2 * p) R square braid (Fin.castLEEmb (by omega) b) ⟨n + 3 + 2 * j, by omega⟩

/-- **The pair tests of the pairs with their old slots**: pair `j` tests its new wires `n + 2 + 2 j`, `n + 3 + 2 j`
against the old slots of the position pair `c j`. -/
def pairsTests (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2 * p + 2) → C) ℂ :=
  ((List.finRange p).map fun j => pairTests R square braid p (c j).1 (c j).2 j j.isLt).prod

/-- With no pairs the pairs test is one. -/
theorem pairsTests_zero (c : Fin 0 → Fin (n + 2) × Fin (n + 2)) : pairsTests R square braid 0 c = 1 := rfl

/-- **The tests of `p + 1` pairs** are the tests of the first pair beside the tests of the later pairs. -/
theorem pairsTests_succ (p : ℕ) (c : Fin (p + 1) → Fin (n + 2) × Fin (n + 2)) :
    pairsTests R square braid (p + 1) c =
      pairTests R square braid (p + 1) (c 0).1 (c 0).2 0 (by omega) *
        ((List.finRange p).map fun j : Fin p => pairTests R square braid (p + 1) (c j.succ).1 (c j.succ).2
          (j.val + 1) (by omega)).prod := by
  rw [pairsTests, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

omit [Fintype C] [DecidableEq C] in
/-- **A matrix passing every factor of a product passes the product.** -/
theorem mul_list_prod_of_forall {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ι : Type*} (A : Matrix α β ℂ) (f : ι → Matrix β β ℂ) (g : ι → Matrix α α ℂ) (l : List ι)
    (h : ∀ i ∈ l, A * f i = g i * A) : A * (l.map f).prod = (l.map g).prod * A := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, h x (by simp),
      Matrix.mul_assoc, ih (fun i hi => h i (by simp [hi])), ← Matrix.mul_assoc]

include self fix natural in
/-- **The merge of the first pair passes the tests of the later pairs**, moved two wires on. -/
theorem pairStep_mul_pairsTests (p : ℕ) (c : Fin (p + 1) → Fin (n + 2) × Fin (n + 2)) :
    pairStep R square braid self fix natural (2 * p) (c 0).1 (c 0).2 *
        pairsTests R square braid p (fun j => c j.succ) =
      ((List.finRange p).map fun j : Fin p => pairTests R square braid (p + 1) (c j.succ).1 (c j.succ).2
          (j.val + 1) (by omega)).prod *
        pairStep R square braid self fix natural (2 * p) (c 0).1 (c 0).2 := by
  cases p with
  | zero => simp [pairsTests_zero]
  | succ p =>
    apply mul_list_prod_of_forall
    intro j _
    have single (x y : Fin (n + 2 * (p + 1) + 2)) :=
      (pairStep_pairTest R square braid self fix natural p (c 0).1 (c 0).2 x y).symm
    have s1 : insertShift (n + 2) 2 (by omega : n + 2 * (p + 1) + 2 + 2 = n + 2 * (p + 1) + 2 + 2)
        (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1) + 2) (c j.succ).1) =
        Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1 + 1) + 2) (c j.succ).1 :=
      Fin.ext (by rw [insertShift_val]; simp)
    have s2 : insertShift (n + 2) 2 (by omega : n + 2 * (p + 1) + 2 + 2 = n + 2 * (p + 1) + 2 + 2)
        (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1) + 2) (c j.succ).2) =
        Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1 + 1) + 2) (c j.succ).2 :=
      Fin.ext (by rw [insertShift_val]; simp)
    have s3 : insertShift (n + 2) 2 (by omega : n + 2 * (p + 1) + 2 + 2 = n + 2 * (p + 1) + 2 + 2)
        (⟨n + 2 + 2 * j.val, by omega⟩ : Fin (n + 2 * (p + 1) + 2)) =
        ⟨n + 2 + 2 * (j.val + 1), by omega⟩ :=
      Fin.ext (by rw [insertShift_val, ite_eq_right (by simp only; omega)]; simp only; omega)
    have s4 : insertShift (n + 2) 2 (by omega : n + 2 * (p + 1) + 2 + 2 = n + 2 * (p + 1) + 2 + 2)
        (⟨n + 3 + 2 * j.val, by omega⟩ : Fin (n + 2 * (p + 1) + 2)) =
        ⟨n + 3 + 2 * (j.val + 1), by omega⟩ :=
      Fin.ext (by rw [insertShift_val, ite_eq_right (by simp only; omega)]; simp only; omega)
    change pairStep R square braid self fix natural (2 * (p + 1)) (c 0).1 (c 0).2 *
        (physicalCopyPairTest (n := n + 2 * (p + 1)) R square braid
            (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1) + 2) (c j.succ).1) ⟨n + 2 + 2 * j.val, by omega⟩ *
          physicalCopyPairTest (n := n + 2 * (p + 1)) R square braid
            (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1) + 2) (c j.succ).2) ⟨n + 3 + 2 * j.val, by omega⟩) =
      (physicalCopyPairTest (n := n + 2 * (p + 1) + 2) R square braid
            (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1 + 1) + 2) (c j.succ).1)
            ⟨n + 2 + 2 * (j.val + 1), by omega⟩ *
          physicalCopyPairTest (n := n + 2 * (p + 1) + 2) R square braid
            (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1 + 1) + 2) (c j.succ).2)
            ⟨n + 3 + 2 * (j.val + 1), by omega⟩) *
        pairStep R square braid self fix natural (2 * (p + 1)) (c 0).1 (c 0).2
    rw [← Matrix.mul_assoc, single, Matrix.mul_assoc, single, ← Matrix.mul_assoc, s1, s2, s3, s4]

include self fix natural in
/-- **The range of the merges of the pairs at the position pairs `c` is the equality pattern of all the pairs**: the
regular projection of the old wires times the tests of all the pairs (when `C` has `n + 2` points). -/
theorem pairMerges_mul_adjoint (full : Fintype.card C = n + 2) (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    pairMerges R square braid self fix natural p c * (pairMerges R square braid self fix natural p c)ᴴ =
      localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * p + 2))
          (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)) *
        pairsTests R square braid p c := by
  induction p with
  | zero =>
    rw [pairMerges_zero, pairsTests_zero, Matrix.mul_one, localizeMatrix_castLE_self,
      physicalDistinctTupleProjection_adjoint R square braid self fix natural]
    exact congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  | succ p ih =>
    have commE (x y : Fin (n + 2 * (p + 1) + 2)) :
        Commute (physicalCopyPairTest (n := n + 2 * (p + 1)) R square braid x y)
          (localizedPattern (N := n + 2 * p + 2) R square braid self fix natural (by omega) (c 0).1 (c 0).2
            ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩) := by
      have cO : Commute (physicalCopyPairTest (n := n + 2 * (p + 1)) R square braid x y)
          (localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * (p + 1) + 2))
            (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural))) :=
        (localizedRegular_commute_pairTest R square braid self fix natural (n := n) (N := n + 2 * (p + 1))
          (by omega) x y).symm
      exact (cO.mul_right (physicalCopyPairTest_commute R square braid self fix natural _ _ _ _)).mul_right
        (physicalCopyPairTest_commute R square braid self fix natural _ _ _ _)
    have commT := Commute.list_prod_left
      ((List.finRange p).map fun j : Fin p => pairTests R square braid (p + 1) (c j.succ).1 (c j.succ).2
        (j.val + 1) (by omega))
      (localizedPattern (N := n + 2 * p + 2) R square braid self fix natural (by omega) (c 0).1 (c 0).2
            ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩)
      (fun y hy => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact (commE _ _).mul_left (commE _ _))
    rw [pairMerges_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pairMerges R square braid self fix natural p _), ih]
    simp only [← Matrix.mul_assoc]
    rw [pairStep_mul_base R square braid self fix natural (2 * p), pairStep_mul_pairsTests R square braid self fix
      natural p c, Matrix.mul_assoc, pairStep_range R square braid self fix natural full, commT.eq, pairsTests_succ]
    simp only [localizedPattern, pairTests, Matrix.mul_assoc]

end SymPlGH.CopyPartition
