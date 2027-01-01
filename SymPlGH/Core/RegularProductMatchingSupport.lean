module

public import SymPlGH.Core.RegularProductMatchingCopy
public import SymPlGH.Core.PrefixWireMatrix

/-!
# The two input placements of the regular support agree

Every matched pair agrees on the output of the cable COPY.
Consequently the distinct-tuple projection can be tested on
either copied block, with the same result.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

private theorem product_actions_agree {A V U I : Type*} [CommMonoid A]
    [Fintype V] [DecidableEq V] [Fintype I]
    (L R : A →* Matrix V V ℂ) (G : Matrix V U ℂ) (E : I → A)
    (commute : ∀ a b, Commute (L a) (R b))
    (equal : ∀ i, L (E i) * G = R (E i) * G) (s : Finset I) :
    L (∏ i ∈ s, E i) * G = R (∏ i ∈ s, E i) * G := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s notMem ih =>
    rw [Finset.prod_insert notMem, map_mul, map_mul, Matrix.mul_assoc, ih]
    calc
      _ = R (∏ j ∈ s, E j) * (L (E i) * G) := by
        rw [← Matrix.mul_assoc, (commute (E i) _).eq, Matrix.mul_assoc]
      _ = R (E i) * R (∏ j ∈ s, E j) * G := by
        rw [equal, ← Matrix.mul_assoc, ← map_mul, mul_comm (∏ j ∈ s, E j), map_mul]

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
private theorem equalOffPorts_castAdd_append {a b : ℕ}
    (x y : Fin a → C) (u v : Fin b → C) :
    EqualOffPorts (Fin.castAddEmb b) (Fin.append x u) (Fin.append y v) ↔ u = v := by
  constructor
  · intro h
    funext j
    have off : Fin.natAdd a j ∉ Set.range (Fin.castAddEmb b : Fin a ↪ Fin (a + b)) := by
      rintro ⟨k, hk⟩
      have val : k.val = a + j.val := congrArg Fin.val hk
      have := k.isLt
      omega
    simpa only [Fin.append_right] using h _ off
  · rintro rfl k hk
    obtain ⟨j | j, rfl⟩ := (@finSumFinEquiv a b).surjective k
    · exact (hk ⟨j, rfl⟩).elim
    · simp only [finSumFinEquiv_apply_right, Fin.append_right]

/-- Placement on the first block reads as tensoring by the identity
in the two-block matrix coordinates. -/
theorem localizeMatrix_castAdd_submatrix_append {a b : ℕ}
    (M : Matrix (Fin a → C) (Fin a → C) ℂ) :
    (localizeMatrix (Fin.castAddEmb b) M).submatrix (Fin.appendEquiv a b) (Fin.appendEquiv a b) =
      M ⊗ₖ (1 : Matrix (Fin b → C) (Fin b → C) ℂ) := by
  ext ⟨x, u⟩ ⟨y, v⟩
  change localizeMatrix (Fin.castAddEmb b) M (Fin.append x u) (Fin.append y v) = _
  rw [localizeMatrix_apply, equalOffPorts_castAdd_append, Matrix.kronecker_apply, Matrix.one_apply]
  have aRead : Fin.append x u ∘ Fin.castAddEmb b = x := funext fun i => Fin.append_left _ _ _
  have bRead : Fin.append y v ∘ Fin.castAddEmb b = y := funext fun i => Fin.append_left _ _ _
  rw [aRead, bRead]
  by_cases eq : u = v <;> simp [eq]

/-- Placement on the second block reads as tensoring an identity
on the left. -/
theorem localizeMatrix_natAdd_submatrix_append {a b : ℕ}
    (M : Matrix (Fin b → C) (Fin b → C) ℂ) :
    (localizeMatrix (Fin.natAddEmb a) M).submatrix (Fin.appendEquiv a b) (Fin.appendEquiv a b) =
      (1 : Matrix (Fin a → C) (Fin a → C) ℂ) ⊗ₖ M := by
  ext ⟨x, u⟩ ⟨y, v⟩
  change localizeMatrix (Fin.natAddEmb a) M (Fin.append x u) (Fin.append y v) = _
  rw [← prefixWireMatrix_eq_localize, prefixWireMatrix_append_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases eq : x = y <;> simp [eq]

variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "ι" => (Fin.castAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "κ" => (Fin.natAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "D" => groupedPhysicalCableCopy (n := n) R square braid

/-- Testing the two blocks of the grouped copy for distinctness
has the same effect. -/
theorem groupedPhysicalCableCopy_regularSupport_agree :
    localizeMatrix ι P * D = localizeMatrix κ P * D := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let A (i j : Fin q) : S := equalityElement R square braid i j
  let L := (localizeMatrix (C := C) (K := ℂ) ι).comp S.val.toRingHom
  let M := (localizeMatrix (C := C) (K := ℂ) κ).comp S.val.toRingHom
  have cross (x y : S) : Commute (L x) (M y) := by
    apply localizeMatrix_commute
    intro i j clash
    have val : i.val = q + j.val := congrArg Fin.val clash
    have := i.isLt
    omega
  have test (i j : Fin q) : L (A i j) * D = M (A i j) * D := by
    change localizeMatrix ι (physicalCopyPairTest R square braid i j) * D =
      localizeMatrix κ (physicalCopyPairTest R square braid i j) * D
    rw [physicalCopyPairTest_localize R square braid self fix natural ι (by intro k; rfl),
      physicalCopyPairTest_localize R square braid self fix natural κ (by intro k; rfl)]
    exact groupedPhysicalCableCopy_matching_pair_test R square braid self fix natural i j
  have complement (ab : Fin q × Fin q) : L (1 - A ab.1 ab.2) * D = M (1 - A ab.1 ab.2) * D := by
    rw [map_sub, map_sub, map_one, map_one, Matrix.sub_mul, Matrix.sub_mul, test]
  change L (distinctTupleProjection A) * D = M (distinctTupleProjection A) * D
  unfold distinctTupleProjection
  exact product_actions_agree L.toMonoidHom M.toMonoidHom D
    (fun ab : Fin q × Fin q => 1 - A ab.1 ab.2) cross complement _

/-- In two-block coordinates, the left and right regular support
projections agree on the physical coproduct. -/
theorem physicalCableCopy_regularSupport_agree :
    (P ⊗ₖ (1 : Matrix H H ℂ)) * physicalCableCopy (n := n) R square braid =
      ((1 : Matrix H H ℂ) ⊗ₖ P) * physicalCableCopy (n := n) R square braid := by
  let e : H × H ≃ (Fin (q + q) → C) := Fin.appendEquiv q q
  have read := congrArg (fun M : Matrix (Fin (q + q) → C) H ℂ => M.submatrix e id)
    (groupedPhysicalCableCopy_regularSupport_agree R square braid self fix natural)
  change (localizeMatrix ι P * D).submatrix e id = (localizeMatrix κ P * D).submatrix e id at read
  rw [← Matrix.submatrix_mul_equiv (localizeMatrix ι P) D e e id,
    ← Matrix.submatrix_mul_equiv (localizeMatrix κ P) D e e id] at read
  simpa only [e, localizeMatrix_castAdd_submatrix_append, localizeMatrix_natAdd_submatrix_append,
    physicalCableCopy] using read

end SymPlGH.CopyPartition
