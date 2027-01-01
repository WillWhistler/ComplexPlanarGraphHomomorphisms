module

public import SymPlGH.Core.Physical.PhysicalRegularTwoWireOpening
public import SymPlGH.Core.Physical.PhysicalRegularOpeningExchange

/-!
# The two-slot copies of the regular summand are the equality patterns of the new wires (Lemmas 13.19 and 15.17)

Section 13 (opened points: the merges identify the opened frame unitarily with copies of `K`, one for
each choice of the slots), Section 15 (the summand of equal slots; the copy `c` identifies the
additional slots with the slots of the regular words at `c`).

On a full regular summand `O` with two extra wires, the copy `V i j` of the slots `i` and `j` into the two extra wires
(`physicalRegularTwoSlotCopy`) has as range projection the equality pattern of the extra wires with these slots:

* `slotCopy_pairTest_fixed`, `twoSlotCopy_pairTest_first`, `twoSlotCopy_pairTest_second`: the test of each extra
  wire against its slot fixes the copy (the second by the exchange of the extra wires, `exchange_pairTest_first`,
  `exchange_square`);
* `twoWireBase_commute_pairTest`, `twoWireBase_idempotent`: the extended regular projection `O₂` of the old slots is
  a projection commuting with every pair test;
* `twoWire_firstPattern_orthogonal`, `twoWire_secondPattern_orthogonal`, `twoWirePattern_orthogonal`: on `O₂` the
  tests of either extra wire against distinct old slots are orthogonal, and so are the patterns of the two extra wires
  for distinct pairs of slots;
* `twoSlotCopy_range_sum`, `twoWirePattern_mul_base`, `twoWirePattern_mul_range`, `eq_of_orthogonal_cover`:
  the ranges of the copies sum to `O₂`, and each pattern lies under `O₂` and fixes the range of its copy;
* `twoSlotCopy_range`: `V i j (V i j)ᴴ = O₂ e(i, first) e(j, second)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "O₊" => regularExtendedBaseProjection (n := n) R square braid self fix natural
local notation "O₂" => appendWireMatrix (regularExtendedBaseProjection (n := n) R square braid self fix natural)
local notation "Fx" => regularExtendedSlotProjection (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural
local notation "E₂" => physicalCopyPairTest (n := n) R square braid
local notation "E₃" => physicalCopyPairTest (n := n + 1) R square braid
local notation "E₄" => physicalCopyPairTest (n := n + 2) R square braid
local notation "T" => placedExchange R (Fin.last (n + 2))
local notation "new₁" => Fin.castSucc (Fin.last (n + 2))
local notation "new₂" => Fin.last (n + 3)

/-- The old slot `a` among the `n + 4` wires. -/
local notation "old₄" a => Fin.castSucc (Fin.castSucc a)

include self fix natural in
/-- The extended regular projection commutes with the test of the extra wire against an old slot. -/
theorem regularExtendedBase_commute_pairTest (a : Fin (n + 2)) :
    O₊ * E₃ a.castSucc (Fin.last (n + 2)) = E₃ a.castSucc (Fin.last (n + 2)) * O₊ := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let e (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  let L := (localizeMatrix (C := C) (K := ℂ) (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))).comp S.val.toRingHom
  change L (distinctTupleProjection e) * E₃ a.castSucc (Fin.last (n + 2)) =
    E₃ a.castSucc (Fin.last (n + 2)) * L (distinctTupleProjection e)
  refine distinctTupleProjection_intertwine e e L L _ ?_
  intro i j
  change localizeMatrix Fin.castSuccEmb (E₂ i j) * E₃ a.castSucc (Fin.last (n + 2)) =
    E₃ a.castSucc (Fin.last (n + 2)) * localizeMatrix Fin.castSuccEmb (E₂ i j)
  rw [physicalCopyPairTest_localize R square braid self fix natural Fin.castSuccEmb (by intro k; rfl)]
  exact (physicalCopyPairTest_commute R square braid self fix natural _ _ _ _).eq

include self fix natural in
/-- **The test of the extra wire against its slot fixes the slot copy.** -/
theorem slotCopy_pairTest_fixed (a : Fin (n + 2)) : E₃ a.castSucc (Fin.last (n + 2)) * U a = U a := by
  obtain ⟨initial, keeps, final⟩ := physicalRegularSlotCopy_projections R square braid self fix natural a
  have back : U a = Fx a * U a := by
    rw [← final, Matrix.mul_assoc, initial, keeps]
  have idem := physicalCopyPairTest_idempotent R square braid a.castSucc (Fin.last (n + 2))
  calc E₃ a.castSucc (Fin.last (n + 2)) * U a = E₃ a.castSucc (Fin.last (n + 2)) * (Fx a * U a) := by
        rw [← back]
    _ = O₊ * (E₃ a.castSucc (Fin.last (n + 2)) * E₃ a.castSucc (Fin.last (n + 2))) * U a := by
        unfold regularExtendedSlotProjection
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← regularExtendedBase_commute_pairTest R square braid self fix natural a, Matrix.mul_assoc O₊]
    _ = U a := by
        rw [idem]
        exact back.symm

include self fix natural in
/-- The test of the first extra wire against an old slot is the appended test of the one-wire extension. -/
theorem pairTest_first_eq_append (a : Fin (n + 2)) :
    E₄ (old₄ a) new₁ = appendWireMatrix (E₃ a.castSucc (Fin.last (n + 2))) := by
  rw [appendWireMatrix_eq_localize,
    physicalCopyPairTest_localize R square braid self fix natural Fin.castSuccEmb (by intro k; rfl)]
  rfl

include self fix natural in
/-- **The test of the first extra wire against its slot fixes the two-slot copy.** -/
theorem twoSlotCopy_pairTest_first (a b : Fin (n + 2)) : E₄ (old₄ a) new₁ * V a b = V a b := by
  rw [pairTest_first_eq_append R square braid self fix natural a]
  unfold physicalRegularTwoSlotCopy
  rw [← Matrix.mul_assoc, ← appendWireMatrix_mul, slotCopy_pairTest_fixed R square braid self fix natural a]

include square braid self fix in
/-- The exchange of the two extra wires carries the test of the first extra wire to that of the second. -/
theorem exchange_pairTest_first (a : Fin (n + 2)) : T * E₄ (old₄ a) new₁ * T = E₄ (old₄ a) new₂ := by
  have cov := physicalCopyPairTest_covariant R square braid self fix (adjacentSwap (Fin.last (n + 2)))
    (old₄ a) new₁
  have inv : (adjacentSwap (Fin.last (n + 2)))⁻¹ = adjacentSwap (Fin.last (n + 2)) := by
    unfold adjacentSwap
    exact Equiv.swap_inv _ _
  rw [conjugateByPermutation, inv, physicalExchangeRepresentation_swap] at cov
  rw [cov]
  congr 1
  · unfold adjacentSwap
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have h1 := congrArg Fin.val h
      have h2 := a.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at h1
      omega
    · intro h
      have h1 := congrArg Fin.val h
      have h2 := a.isLt
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h1
      omega
  · unfold adjacentSwap
    exact Equiv.swap_apply_left _ _

include square braid in
/-- The exchange of the two extra wires is an involution. -/
theorem exchange_square : T * T = 1 := by
  rw [← physicalExchangeRepresentation_swap R square braid, ← map_mul]
  unfold adjacentSwap
  rw [Equiv.swap_mul_self, map_one]

include self fix natural in
/-- **The test of the second extra wire against its slot fixes the two-slot copy**: by the exchange of the extra
wires, which exchanges the two slot indices (`physicalRegularTwoSlotCopy_exchange`). -/
theorem twoSlotCopy_pairTest_second (a b : Fin (n + 2)) : E₄ (old₄ b) new₂ * V a b = V a b := by
  have swapped : V a b = T * V b a := by
    rw [← physicalRegularTwoSlotCopy_exchange R square braid self fix natural b a]
  have tt := exchange_square (n := n) R square braid
  calc E₄ (old₄ b) new₂ * V a b = (T * E₄ (old₄ b) new₁ * T) * (T * V b a) := by
        rw [exchange_pairTest_first R square braid self fix b, ← swapped]
    _ = T * (E₄ (old₄ b) new₁ * V b a) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc T T, tt, Matrix.one_mul]
    _ = V a b := by
        rw [twoSlotCopy_pairTest_first R square braid self fix natural b a, ← swapped]


/-- **Projections under the members of an orthogonal family covering their sum coincide with them**: if the `Q c`
sum to `S`, each `P c` is fixed by `S` on the right and fixes `Q c` on the left, and the `P c` are orthogonal, then
`P c = Q c`. -/
theorem eq_of_orthogonal_cover {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (P Q : ι → Matrix W W ℂ) (S : Matrix W W ℂ) (sumQ : ∑ c, Q c = S) (PS : ∀ c, P c * S = P c)
    (orthP : ∀ c d, c ≠ d → P c * P d = 0) (under : ∀ c, P c * Q c = Q c) (c : ι) : P c = Q c := by
  calc P c = P c * S := (PS c).symm
    _ = ∑ d, P c * Q d := by rw [← sumQ, Matrix.mul_sum]
    _ = P c * Q c := Finset.sum_eq_single c
        (fun d _ hd => by rw [← under d, ← Matrix.mul_assoc, orthP c d (Ne.symm hd), Matrix.zero_mul])
        (fun h => absurd (Finset.mem_univ c) h)
    _ = Q c := under c

include self fix natural in
/-- The extended regular projection of the two extra wires commutes with every physical pair test of the `n + 4`
wires: it is the distinct-tuple projection of the old slots, a polynomial in their pair tests. -/
theorem twoWireBase_commute_pairTest (x y : Fin (n + 4)) : O₂ * E₄ x y = E₄ x y * O₂ := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let e (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  let f : Fin (n + 2) ↪ Fin (n + 4) := Fin.castSuccEmb.trans Fin.castSuccEmb
  let L := (localizeMatrix (C := C) (K := ℂ) f).comp S.val.toRingHom
  have base : O₂ = L (distinctTupleProjection e) := by
    change appendWireMatrix (localizeMatrix Fin.castSuccEmb (S.val (distinctTupleProjection e))) = _
    rw [appendWireMatrix_eq_localize, localizeMatrix_trans]
    rfl
  rw [base]
  refine distinctTupleProjection_intertwine e e L L _ ?_
  intro i j
  change localizeMatrix f (E₂ i j) * E₄ x y = E₄ x y * localizeMatrix f (E₂ i j)
  rw [physicalCopyPairTest_localize R square braid self fix natural f (by intro k; rfl)]
  exact (physicalCopyPairTest_commute R square braid self fix natural _ _ _ _).eq

include self fix natural in
/-- The extended regular projection of the two extra wires is idempotent. -/
theorem twoWireBase_idempotent : O₂ * O₂ = O₂ := by
  rw [← appendWireMatrix_mul]
  congr 1
  change localizeMatrix Fin.castSuccEmb O * localizeMatrix Fin.castSuccEmb O = localizeMatrix Fin.castSuccEmb O
  rw [← map_mul]
  exact congrArg (localizeMatrix Fin.castSuccEmb)
    (congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural))

include self fix natural in
/-- **The tests of the first extra wire against distinct old slots are orthogonal on the extended regular summand.** -/
theorem twoWire_firstPattern_orthogonal (full : Fintype.card C = n + 2) (a b : Fin (n + 2)) (hab : a ≠ b) :
    (O₂ * E₄ (old₄ a) new₁) * (O₂ * E₄ (old₄ b) new₁) = 0 := by
  obtain ⟨-, orth⟩ := regularExtendedSlotProjection_decomposition R square braid self fix natural full
  have term (c : Fin (n + 2)) : appendWireMatrix (Fx c) = O₂ * E₄ (old₄ c) new₁ := by
    unfold regularExtendedSlotProjection
    rw [appendWireMatrix_mul, ← pairTest_first_eq_append R square braid self fix natural c]
  rw [← term a, ← term b, ← appendWireMatrix_mul, orth a b hab]
  ext x y
  simp [appendWireMatrix_apply]

include square braid self fix natural in
/-- The exchange of the two extra wires commutes with the extended regular projection. -/
theorem exchange_commute_twoWireBase : T * O₂ = O₂ * T := by
  have base : O₂ = localizeMatrix (Fin.castSuccEmb.trans Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 4)) O := by
    change appendWireMatrix (localizeMatrix Fin.castSuccEmb O) = _
    rw [appendWireMatrix_eq_localize, localizeMatrix_trans]
  rw [base, placedExchange]
  refine (localizeMatrix_commute (adjacentWirePorts (Fin.last (n + 2)))
    (Fin.castSuccEmb.trans Fin.castSuccEmb) ?_ R O).eq
  intro p a eq
  have h1 := congrArg Fin.val eq
  have h2 := a.isLt
  have h3 := p.isLt
  simp only [adjacentWirePorts, Function.Embedding.trans_apply, Fin.castSuccEmb_apply, Fin.val_castSucc,
    Function.Embedding.coeFn_mk, Fin.val_last] at h1
  omega

include self fix natural in
/-- **The tests of the second extra wire against distinct old slots are orthogonal on the extended regular
summand**, by the exchange of the two extra wires. -/
theorem twoWire_secondPattern_orthogonal (full : Fintype.card C = n + 2) (a b : Fin (n + 2)) (hab : a ≠ b) :
    (O₂ * E₄ (old₄ a) new₂) * (O₂ * E₄ (old₄ b) new₂) = 0 := by
  have tt := exchange_square (n := n) R square braid
  have tO := exchange_commute_twoWireBase (n := n) R square braid self fix natural
  have conj (c : Fin (n + 2)) : O₂ * E₄ (old₄ c) new₂ = T * (O₂ * E₄ (old₄ c) new₁) * T := by
    rw [← exchange_pairTest_first R square braid self fix c]
    calc O₂ * (T * E₄ (old₄ c) new₁ * T) = (O₂ * T) * E₄ (old₄ c) new₁ * T := by
          simp only [Matrix.mul_assoc]
      _ = T * (O₂ * E₄ (old₄ c) new₁) * T := by rw [← tO]; simp only [Matrix.mul_assoc]
  rw [conj a, conj b]
  calc T * (O₂ * E₄ (old₄ a) new₁) * T * (T * (O₂ * E₄ (old₄ b) new₁) * T)
      = T * ((O₂ * E₄ (old₄ a) new₁) * (T * T) * (O₂ * E₄ (old₄ b) new₁)) * T := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [tt, Matrix.mul_one, twoWire_firstPattern_orthogonal R square braid self fix natural full a b hab,
          Matrix.mul_zero, Matrix.zero_mul]

include self fix natural in
/-- The extended regular projection fixes the two-slot copy. -/
theorem twoWireBase_mul_twoSlotCopy (a b : Fin (n + 2)) : O₂ * V a b = V a b := by
  unfold physicalRegularTwoSlotCopy
  rw [← Matrix.mul_assoc, ← appendWireMatrix_mul,
    regularExtendedBaseProjection_mul_slotCopy R square braid self fix natural a]

include self fix natural in
/-- The pattern of the two extra wires splits as the product of the patterns of each extra wire. -/
theorem twoWirePattern_split (x y : Fin (n + 2)) :
    O₂ * E₄ (old₄ x) new₁ * E₄ (old₄ y) new₂ = (O₂ * E₄ (old₄ x) new₁) * (O₂ * E₄ (old₄ y) new₂) := by
  have cO := twoWireBase_commute_pairTest R square braid self fix natural (old₄ x) new₁
  have idemO := twoWireBase_idempotent (n := n) R square braid self fix natural
  calc O₂ * E₄ (old₄ x) new₁ * E₄ (old₄ y) new₂ = (O₂ * O₂) * E₄ (old₄ x) new₁ * E₄ (old₄ y) new₂ := by
        rw [idemO]
    _ = O₂ * (O₂ * E₄ (old₄ x) new₁) * E₄ (old₄ y) new₂ := by simp only [Matrix.mul_assoc]
    _ = O₂ * (E₄ (old₄ x) new₁ * O₂) * E₄ (old₄ y) new₂ := by rw [cO]
    _ = (O₂ * E₄ (old₄ x) new₁) * (O₂ * E₄ (old₄ y) new₂) := by simp only [Matrix.mul_assoc]

include self fix natural in
/-- The patterns of the two extra wires commute. -/
theorem twoWirePattern_commute (x y : Fin (n + 2)) :
    Commute (O₂ * E₄ (old₄ y) new₂) (O₂ * E₄ (old₄ x) new₁) := by
  have c1 : Commute O₂ (E₄ (old₄ x) new₁) := twoWireBase_commute_pairTest R square braid self fix natural _ _
  have c2 : Commute O₂ (E₄ (old₄ y) new₂) := twoWireBase_commute_pairTest R square braid self fix natural _ _
  have c3 := physicalCopyPairTest_commute R square braid self fix natural (old₄ y) new₂ (old₄ x) new₁
  exact Commute.mul_left (Commute.mul_right (Commute.refl O₂) c1) (Commute.mul_right c2.symm c3)

include self fix natural in
/-- **The patterns of the two extra wires for distinct pairs of slots are orthogonal.** -/
theorem twoWirePattern_orthogonal (full : Fintype.card C = n + 2) (c d : Fin (n + 2) × Fin (n + 2)) (h : c ≠ d) :
    ((O₂ * E₄ (old₄ c.1) new₁) * (O₂ * E₄ (old₄ c.2) new₂)) *
      ((O₂ * E₄ (old₄ d.1) new₁) * (O₂ * E₄ (old₄ d.2) new₂)) = 0 := by
  have re : ((O₂ * E₄ (old₄ c.1) new₁) * (O₂ * E₄ (old₄ c.2) new₂)) *
      ((O₂ * E₄ (old₄ d.1) new₁) * (O₂ * E₄ (old₄ d.2) new₂)) =
      ((O₂ * E₄ (old₄ c.1) new₁) * (O₂ * E₄ (old₄ d.1) new₁)) *
      ((O₂ * E₄ (old₄ c.2) new₂) * (O₂ * E₄ (old₄ d.2) new₂)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (O₂ * E₄ (old₄ c.2) new₂),
      (twoWirePattern_commute R square braid self fix natural d.1 c.2).eq]
    simp only [Matrix.mul_assoc]
  rw [re]
  by_cases h1 : c.1 = d.1
  · have h2 : c.2 ≠ d.2 := fun h2 => h (Prod.ext h1 h2)
    rw [twoWire_secondPattern_orthogonal R square braid self fix natural full c.2 d.2 h2, Matrix.mul_zero]
  · rw [twoWire_firstPattern_orthogonal R square braid self fix natural full c.1 d.1 h1, Matrix.zero_mul]

include self fix natural in
/-- The ranges of the two-slot copies sum to the extended regular projection. -/
theorem twoSlotCopy_range_sum (full : Fintype.card C = n + 2) :
    (∑ c : Fin (n + 2) × Fin (n + 2), V c.1 c.2 * (V c.1 c.2)ᴴ) = O₂ :=
  (regularSlotOpeningMatrix_adjoint_mul (fun ij : Fin (n + 2) × Fin (n + 2) => V ij.1 ij.2)).symm.trans
    (physicalRegularTwoWireOpening_projections R square braid self fix natural full).1

include self fix natural in
/-- The pattern of the two extra wires lies under the extended regular projection. -/
theorem twoWirePattern_mul_base (x y : Fin (n + 2)) :
    ((O₂ * E₄ (old₄ x) new₁) * (O₂ * E₄ (old₄ y) new₂)) * O₂ = (O₂ * E₄ (old₄ x) new₁) * (O₂ * E₄ (old₄ y) new₂) := by
  have cO := twoWireBase_commute_pairTest R square braid self fix natural (old₄ y) new₂
  have idemO := twoWireBase_idempotent (n := n) R square braid self fix natural
  rw [Matrix.mul_assoc, Matrix.mul_assoc O₂ (E₄ (old₄ y) new₂), ← cO, ← Matrix.mul_assoc O₂ O₂, idemO]

include self fix natural in
/-- The pattern of the two extra wires fixes the range of the two-slot copy of its slots. -/
theorem twoWirePattern_mul_range (x y : Fin (n + 2)) :
    ((O₂ * E₄ (old₄ x) new₁) * (O₂ * E₄ (old₄ y) new₂)) * (V x y * (V x y)ᴴ) = V x y * (V x y)ᴴ := by
  rw [← twoWirePattern_split R square braid self fix natural x y]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E₄ (old₄ y) new₂), twoSlotCopy_pairTest_second R square braid self fix natural,
    ← Matrix.mul_assoc (E₄ (old₄ x) new₁), twoSlotCopy_pairTest_first R square braid self fix natural,
    ← Matrix.mul_assoc O₂, twoWireBase_mul_twoSlotCopy R square braid self fix natural]

include self fix natural in
/-- **The range of the two-slot copy is the equality pattern of the two extra wires with the two slots**:
`V a b (V a b)ᴴ = O₂ e(a, first) e(b, second)`. -/
theorem twoSlotCopy_range (full : Fintype.card C = n + 2) (a b : Fin (n + 2)) :
    V a b * (V a b)ᴴ = O₂ * E₄ (old₄ a) new₁ * E₄ (old₄ b) new₂ := by
  rw [twoWirePattern_split R square braid self fix natural a b]
  exact (eq_of_orthogonal_cover
    (fun c : Fin (n + 2) × Fin (n + 2) => (O₂ * E₄ (old₄ c.1) new₁) * (O₂ * E₄ (old₄ c.2) new₂))
    (fun c : Fin (n + 2) × Fin (n + 2) => V c.1 c.2 * (V c.1 c.2)ᴴ) O₂
    (twoSlotCopy_range_sum R square braid self fix natural full)
    (fun c => twoWirePattern_mul_base R square braid self fix natural c.1 c.2)
    (twoWirePattern_orthogonal R square braid self fix natural full)
    (fun c => twoWirePattern_mul_range R square braid self fix natural c.1 c.2) (a, b)).symm

end SymPlGH.CopyPartition
