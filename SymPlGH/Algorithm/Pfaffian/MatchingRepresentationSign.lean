module

public import SymPlGH.Algorithm.Pfaffian.MatchingReorientation

/-!
# Sign of one perfect matching across its ordered representations

An ordered representation can permute its pair slots and reverse either
endpoint order within each pair. Pair-slot permutations are even on the
vertex list; reversing one pair changes both the permutation sign and
its direction sign. Consequently, the matching sign belongs to the
underlying labelled perfect edge set rather than to its representation.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- Permute the consecutive pair slots, keeping each pair's internal
endpoint order. -/
def pairSlotPerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (2 * m)) :=
  (blockIndexEquiv m).permCongr
    (Equiv.prodCongr π (Equiv.refl (Fin 2)))

/-- The pair slot permutation sends the first slot of pair `i` to the first slot of pair `π i`. -/
@[simp] theorem pairSlotPerm_first {m : ℕ}
    (π : Equiv.Perm (Fin m)) (i : Fin m) :
    pairSlotPerm π (blockFirst i) = blockFirst (π i) := by
  rw [← blockIndexEquiv_zero]
  simp [pairSlotPerm]

/-- The pair slot permutation sends the second slot of pair `i` to the second slot of pair `π i`. -/
@[simp] theorem pairSlotPerm_second {m : ℕ}
    (π : Equiv.Perm (Fin m)) (i : Fin m) :
    pairSlotPerm π (blockSecond i) = blockSecond (π i) := by
  rw [← blockIndexEquiv_one]
  simp [pairSlotPerm]

/-- Permuting whole pairs of slots is an even permutation. -/
theorem pairSlotPerm_sign {m : ℕ}
    (π : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (pairSlotPerm π) = 1 := by
  have hprod :
      (Equiv.prodCongr π (Equiv.refl (Fin 2)) :
        Equiv.Perm (Fin m × Fin 2)) =
        Equiv.prodCongrLeft (fun _ : Fin 2 => π) := rfl
  rw [pairSlotPerm, Equiv.Perm.sign_permCongr, hprod,
    Equiv.Perm.sign_prodCongrLeft]
  simp only [Fin.prod_univ_two]
  have hsign : Equiv.Perm.sign π * Equiv.Perm.sign π = 1 := by
    calc
      Equiv.Perm.sign π * Equiv.Perm.sign π =
          Equiv.Perm.sign π * Equiv.Perm.sign π⁻¹ := by
            rw [Equiv.Perm.sign_inv]
      _ = Equiv.Perm.sign (π * π⁻¹) := (map_mul _ _ _).symm
      _ = 1 := by simp
  exact hsign

/-- Changing the edge enumeration permutes the consecutive pair slots.
The endpoint order within each pair remains the source-target order. -/
theorem orderedPermutation_changeEnumeration
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (first second : Fin m ≃ {row : Fin e // row ∈ selected}) :
    orderedPermutation edges selected hperfect second (fun _ => 0) =
      orderedPermutation edges selected hperfect first (fun _ => 0) *
        pairSlotPerm (second.trans first.symm) := by
  ext x
  obtain ⟨⟨i, bit⟩, rfl⟩ := (blockIndexEquiv m).surjective x
  fin_cases bit
  · simp [Equiv.Perm.coe_mul, Function.comp_apply,
      orderedPermutation_first, orientedSource]
  · simp [Equiv.Perm.coe_mul, Function.comp_apply,
      orderedPermutation_second, orientedTarget]

/-- The sign of the ordered permutation with no flips does not depend on the enumeration of the
    selected edges. -/
theorem orderedPermutation_zeroFlip_sign_independent
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (first second : Fin m ≃ {row : Fin e // row ∈ selected}) :
    Equiv.Perm.sign
      (orderedPermutation edges selected hperfect first (fun _ => 0)) =
    Equiv.Perm.sign
      (orderedPermutation edges selected hperfect second (fun _ => 0)) := by
  rw [orderedPermutation_changeEnumeration edges selected hperfect
    first second, map_mul, pairSlotPerm_sign, mul_one]

/-- Reverse the internal endpoint order of the pair slots chosen by
`flip`. -/
def pairFlipPerm {m : ℕ} (flip : Fin m → Fin 2) :
    Equiv.Perm (Fin (2 * m)) :=
  (blockIndexEquiv m).permCongr (orientationAction flip)

/-- The sign of the pair flip permutation is the product of `-1` over the flipped pairs. -/
theorem pairFlipPerm_sign {m : ℕ} (flip : Fin m → Fin 2) :
    ((Equiv.Perm.sign (pairFlipPerm flip) : ℤˣ) : ℤ) =
      ∏ i : Fin m, (if flip i = 0 then 1 else -1 : ℤ) := by
  have haction :
      orientationAction flip =
        Equiv.prodCongrRight (fun i : Fin m =>
          if flip i = 0 then Equiv.refl (Fin 2)
          else Equiv.swap 0 1) := by
    apply Equiv.ext
    rintro ⟨i, bit⟩
    by_cases hflip : flip i = 0 <;>
      simp [orientationAction, flipBit, hflip]
  rw [pairFlipPerm, Equiv.Perm.sign_permCongr, haction,
    Equiv.Perm.sign_prodCongrRight]
  rw [Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hflip : flip i = 0
  · simp [hflip]
  · simp [hflip,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

/-- The ordered permutation with flips is the one without flips composed with the pair flip
    permutation. -/
theorem orderedPermutation_flip
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {row : Fin e // row ∈ selected})
    (flip : Fin m → Fin 2) :
    orderedPermutation edges selected hperfect enumeration flip =
      orderedPermutation edges selected hperfect enumeration (fun _ => 0) *
        pairFlipPerm flip := by
  ext x
  simp [orderedPermutation, pairFlipPerm, Equiv.Perm.coe_mul,
    Function.comp_apply, orientationAction, flipBit]

/-- The direction sign of an edge at its oriented endpoints is `1` without flip and `-1` with flip. -/
theorem directionSign_orientedEdge
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (row : Fin e) (flip : Fin 2) :
    directionSign (edges row)
      (orientedSource edges row flip)
      (orientedTarget edges row flip) =
        (if flip = 0 then 1 else -1 : ℤ) := by
  fin_cases flip <;>
    simp [directionSign, orientedSource, orientedTarget,
      (edges row).distinct, (edges row).distinct.symm]

/-- Reversing pair orientations does not change the sign of a fixed
labelled matching representation. -/
theorem matchingSign_representationOf_eq_zeroFlip
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {row : Fin e // row ∈ selected})
    (flip : Fin m → Fin 2) :
    matchingSign edges
      (representationOf edges selected hperfect enumeration flip).val.1
      (representationOf edges selected hperfect enumeration flip).val.2 =
    matchingSign edges
      (representationOf edges selected hperfect enumeration
        (fun _ => 0)).val.1
      (representationOf edges selected hperfect enumeration
        (fun _ => 0)).val.2 := by
  classical
  let f : Fin m → ℤ := fun i => if flip i = 0 then 1 else -1
  have hdir :
      (∏ i : Fin m,
        directionSign (edges (enumeration i).val)
          (orderedPermutation edges selected hperfect enumeration flip
            (blockFirst i))
          (orderedPermutation edges selected hperfect enumeration flip
            (blockSecond i))) = ∏ i : Fin m, f i := by
    apply Finset.prod_congr rfl
    intro i _
    rw [orderedPermutation_first, orderedPermutation_second,
      directionSign_orientedEdge]
  have hdirZero :
      (∏ i : Fin m,
        directionSign (edges (enumeration i).val)
          (orderedPermutation edges selected hperfect enumeration
            (fun _ => 0) (blockFirst i))
          (orderedPermutation edges selected hperfect enumeration
            (fun _ => 0) (blockSecond i))) = 1 := by
    simp [orderedPermutation_first, orderedPermutation_second,
      directionSign_orientedEdge]
  have hfactor : (∏ i : Fin m, f i) * (∏ i : Fin m, f i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    by_cases h : flip i = 0 <;> simp [f, h]
  change ((Equiv.Perm.sign
      (orderedPermutation edges selected hperfect enumeration flip) : ℤˣ) : ℤ) *
      (∏ i : Fin m,
        directionSign (edges (enumeration i).val)
          (orderedPermutation edges selected hperfect enumeration flip
            (blockFirst i))
          (orderedPermutation edges selected hperfect enumeration flip
            (blockSecond i))) = _
  rw [hdir, orderedPermutation_flip, map_mul, Units.val_mul,
    pairFlipPerm_sign]
  change (((Equiv.Perm.sign
      (orderedPermutation edges selected hperfect enumeration
        (fun _ => 0)) : ℤˣ) : ℤ) * (∏ i : Fin m, f i)) *
      (∏ i : Fin m, f i) = _
  rw [mul_assoc, hfactor, mul_one]
  simp only [matchingSign, representationOf, hdirZero, mul_one]

/-- For a perfect selection, the matching sign of the representation with no flips equals the sign
    of the ordered permutation. -/
theorem matchingSign_representationOf_zeroFlip
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (enumeration : Fin m ≃ {row : Fin e // row ∈ selected}) :
    matchingSign edges
      (representationOf edges selected hperfect enumeration
        (fun _ => 0)).val.1
      (representationOf edges selected hperfect enumeration
        (fun _ => 0)).val.2 =
      ((Equiv.Perm.sign
        (orderedPermutation edges selected hperfect enumeration
          (fun _ => 0)) : ℤˣ) : ℤ) := by
  classical
  unfold matchingSign
  change ((Equiv.Perm.sign
      (orderedPermutation edges selected hperfect enumeration
        (fun _ => 0)) : ℤˣ) : ℤ) *
      (∏ i : Fin m,
        directionSign (edges (enumeration i).val)
          (orderedPermutation edges selected hperfect enumeration
            (fun _ => 0) (blockFirst i))
          (orderedPermutation edges selected hperfect enumeration
            (fun _ => 0) (blockSecond i))) = _
  simp [orderedPermutation_first, orderedPermutation_second,
    directionSign_orientedEdge]

/-- The matching sign of a representation of a perfect selection does not depend on the enumeration
    and the flips. -/
theorem matchingSign_representationOf_independent
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (first second : Fin m ≃ {row : Fin e // row ∈ selected})
    (firstFlip secondFlip : Fin m → Fin 2) :
    matchingSign edges
      (representationOf edges selected hperfect first firstFlip).val.1
      (representationOf edges selected hperfect first firstFlip).val.2 =
    matchingSign edges
      (representationOf edges selected hperfect second secondFlip).val.1
      (representationOf edges selected hperfect second secondFlip).val.2 := by
  calc
    matchingSign edges
        (representationOf edges selected hperfect first firstFlip).val.1
        (representationOf edges selected hperfect first firstFlip).val.2 =
      matchingSign edges
        (representationOf edges selected hperfect first (fun _ => 0)).val.1
        (representationOf edges selected hperfect first (fun _ => 0)).val.2 :=
          matchingSign_representationOf_eq_zeroFlip edges selected hperfect
            first firstFlip
    _ = ((Equiv.Perm.sign
        (orderedPermutation edges selected hperfect first
          (fun _ => 0)) : ℤˣ) : ℤ) :=
          matchingSign_representationOf_zeroFlip edges selected hperfect first
    _ = ((Equiv.Perm.sign
        (orderedPermutation edges selected hperfect second
          (fun _ => 0)) : ℤˣ) : ℤ) :=
          congrArg (fun unit : ℤˣ => (unit : ℤ))
            (orderedPermutation_zeroFlip_sign_independent edges selected
              hperfect first second)
    _ = matchingSign edges
        (representationOf edges selected hperfect second (fun _ => 0)).val.1
        (representationOf edges selected hperfect second (fun _ => 0)).val.2 :=
          (matchingSign_representationOf_zeroFlip edges selected hperfect
            second).symm
    _ = matchingSign edges
        (representationOf edges selected hperfect second secondFlip).val.1
        (representationOf edges selected hperfect second secondFlip).val.2 :=
          (matchingSign_representationOf_eq_zeroFlip edges selected hperfect
            second secondFlip).symm

/-- Encoding an ordered representation from its decoded edge order and
endpoint orientations recovers that exact representation. -/
theorem representationOf_decodeRepresentation
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (representation : OrderedRepresentation edges selected) :
    representationOf edges selected hperfect
      (decodeRepresentation edges selected representation).1
      (decodeRepresentation edges selected representation).2 =
        representation := by
  apply decodeRepresentation_injective edges selected
  exact decodeRepresentation_representationOf edges selected hperfect
    (decodeRepresentation edges selected representation).1
    (decodeRepresentation edges selected representation).2

/-- The sign of a perfect labelled edge set is independent of both its
edge ordering and the orientation chosen for each pair. -/
theorem matchingSign_independent_representations
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (first second : OrderedRepresentation edges selected) :
    matchingSign edges first.val.1 first.val.2 =
      matchingSign edges second.val.1 second.val.2 := by
  let firstDecoded := decodeRepresentation edges selected first
  let secondDecoded := decodeRepresentation edges selected second
  have hfirst :
      representationOf edges selected hperfect
        firstDecoded.1 firstDecoded.2 = first :=
    representationOf_decodeRepresentation edges selected hperfect first
  have hsecond :
      representationOf edges selected hperfect
        secondDecoded.1 secondDecoded.2 = second :=
    representationOf_decodeRepresentation edges selected hperfect second
  calc
    matchingSign edges first.val.1 first.val.2 =
        matchingSign edges
          (representationOf edges selected hperfect
            firstDecoded.1 firstDecoded.2).val.1
          (representationOf edges selected hperfect
            firstDecoded.1 firstDecoded.2).val.2 := by rw [hfirst]
    _ = matchingSign edges
          (representationOf edges selected hperfect
            secondDecoded.1 secondDecoded.2).val.1
          (representationOf edges selected hperfect
            secondDecoded.1 secondDecoded.2).val.2 :=
        matchingSign_representationOf_independent edges selected hperfect
          firstDecoded.1 secondDecoded.1 firstDecoded.2 secondDecoded.2
    _ = matchingSign edges second.val.1 second.val.2 := by rw [hsecond]

/-- Choose one ordered representation of a perfect labelled edge set.
The subsequent sign theorem proves that the choice does not affect the
result. -/
def canonicalOrderedRepresentation
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    OrderedRepresentation edges selected := by
  classical
  let enumeration : Fin m ≃ {edge : Fin e // edge ∈ selected} :=
    (Fintype.equivFinOfCardEq
      (by simpa only [Fintype.card_coe] using
        perfectSelection_card edges selected hperfect)).symm
  exact representationOf edges selected hperfect enumeration (fun _ => 0)

/-- The intrinsic sign of a perfect labelled edge set. -/
def matchingSetSign
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) : ℤ :=
  matchingSign edges
    (canonicalOrderedRepresentation edges selected hperfect).val.1
    (canonicalOrderedRepresentation edges selected hperfect).val.2

/-- The sign of an ordered representation of a perfect matching depends only on the matching. -/
theorem matchingSign_eq_matchingSetSign
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (representation : OrderedRepresentation edges selected) :
    matchingSign edges representation.val.1 representation.val.2 =
      matchingSetSign edges selected hperfect :=
  matchingSign_independent_representations edges selected hperfect
    representation (canonicalOrderedRepresentation edges selected hperfect)

/-- The normalized signed coefficient is the intrinsic matching sign,
with no averaging left in its statement. -/
theorem matchingCoefficient_eq_matchingSetSign
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    matchingCoefficient edges selected =
      ((matchingSetSign edges selected hperfect : ℤ) : K) := by
  apply matchingCoefficient_eq_of_constant_sign edges selected hperfect
  intro representation
  exact congrArg (fun sign : ℤ => (sign : K))
    (matchingSign_eq_matchingSetSign edges selected hperfect representation)

/-- The direction sign of an edge between two indices squares to `1`. -/
theorem directionSign_sq_one
    {K : Type} {n : ℕ}
    (edge : Edge K n) (first second : Fin n) :
    directionSign edge first second *
      directionSign edge first second = 1 := by
  unfold directionSign
  split_ifs <;> norm_num

/-- Every matching sign squares to `1`. -/
theorem matchingSign_sq_one
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m)))
    (choice : Fin m → Fin e) :
    matchingSign edges σ choice * matchingSign edges σ choice = 1 := by
  classical
  have hsignUnits : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
    calc
      Equiv.Perm.sign σ * Equiv.Perm.sign σ =
          Equiv.Perm.sign σ * Equiv.Perm.sign σ⁻¹ := by
            rw [Equiv.Perm.sign_inv]
      _ = Equiv.Perm.sign (σ * σ⁻¹) := (map_mul _ _ _).symm
      _ = 1 := by simp
  have hsign :
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
    exact congrArg (fun unit : ℤˣ => (unit : ℤ)) hsignUnits
  have hproduct :
      (∏ i : Fin m,
        directionSign (edges (choice i))
          (σ (blockFirst i)) (σ (blockSecond i))) *
      (∏ i : Fin m,
        directionSign (edges (choice i))
          (σ (blockFirst i)) (σ (blockSecond i))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    exact directionSign_sq_one (edges (choice i))
      (σ (blockFirst i)) (σ (blockSecond i))
  unfold matchingSign
  calc
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ∏ i : Fin m,
          directionSign (edges (choice i))
            (σ (blockFirst i)) (σ (blockSecond i))) *
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ∏ i : Fin m,
          directionSign (edges (choice i))
            (σ (blockFirst i)) (σ (blockSecond i))) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) *
      ((∏ i : Fin m,
          directionSign (edges (choice i))
            (σ (blockFirst i)) (σ (blockSecond i))) *
       (∏ i : Fin m,
          directionSign (edges (choice i))
            (σ (blockFirst i)) (σ (blockSecond i)))) := by ring
    _ = 1 := by rw [hsign, hproduct]; norm_num

/-- The sign of a perfect matching squares to one. -/
theorem matchingSetSign_sq_one
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    matchingSetSign edges selected hperfect *
      matchingSetSign edges selected hperfect = 1 :=
  matchingSign_sq_one edges
    (canonicalOrderedRepresentation edges selected hperfect).val.1
    (canonicalOrderedRepresentation edges selected hperfect).val.2

end
end SymPlGH.Algorithm.Pfaffian
