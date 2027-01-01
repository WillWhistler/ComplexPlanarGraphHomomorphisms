module

public import SymPlGH.Core.Physical.PhysicalRegularProduct
public import SymPlGH.Core.Physical.PhysicalCopyLocality

/-!
# Equality tests on the two copied cable blocks

A matching pair of ports has equal colour on the range of the
grouped COPY. Thus changing one endpoint of a test to its copied
partner does not change its action on the coproduct.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ρ" => physicalExchangeRepresentation (n := (n + 2) + (n + 1)) R square braid
local notation "E" => physicalCopyPairTest (n := (n + 2) + n) R square braid
local notation "σ" => Core.cableCopyOutputShuffle (n + 2)
local notation "ι" => (Fin.castAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "κ" => (Fin.natAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "D" => interleavedCableCopy (C := C) (n + 2)
local notation "G" => groupedPhysicalCableCopy (n := n) R square braid

include self fix natural in
/-- Before grouping, the adjacent members of each copied pair
satisfy their physical equality test. -/
theorem interleavedCableCopy_matching_test (i : Fin (n + 2)) :
    E (σ (ι i)) (σ (κ i)) * D = D := by
  have left : (σ (ι i)).val = 2 * i.val := by
    simp [Core.cableCopyOutputShuffle, Core.groupedToInterleavedIndex, i.isLt]
  have right : (σ (κ i)).val = 2 * i.val + 1 := by
    simp [Core.cableCopyOutputShuffle, Core.groupedToInterleavedIndex]
  have step : (σ (ι i)).val + 1 = (σ (κ i)).val := by rw [left, right]
  rw [physicalCopyPairTest_consecutive R square braid self fix natural step]
  ext row column
  rw [coordinateEqualityProjection, Matrix.diagonal_mul, interleavedCableCopy_apply]
  by_cases equal : row = Core.interleavedCableCopyRow q column
  · subst row
    have read := Core.interleavedCableCopyRow_comp_shuffle q column
    have a : Core.interleavedCableCopyRow q column (σ (i.castAdd q)) = column i := by
      simpa only [Function.comp_apply, Fin.append_left] using congrFun read (i.castAdd q)
    have b : Core.interleavedCableCopyRow q column (σ (Fin.natAdd q i)) = column i := by
      simpa only [Function.comp_apply, Fin.append_right] using congrFun read (Fin.natAdd q i)
    have agree : Core.interleavedCableCopyRow q column (σ (ι i)) =
        Core.interleavedCableCopyRow q column (σ (κ i)) := a.trans b.symm
    simp only [agree, ite_true, one_mul]
  · simp [equal]

include self fix natural in
/-- The two ports copied from one input slot agree on the range
of the grouped physical cable coproduct. -/
theorem groupedPhysicalCableCopy_matching_test (i : Fin (n + 2)) :
    E (ι i) (κ i) * G = G := by
  let action : Equiv.Perm (Fin (q + q)) →* Matrix W W ℂ := ρ
  let s := σ⁻¹
  have left : s (σ (ι i)) = ι i := Equiv.symm_apply_apply σ _
  have right : s (σ (κ i)) = κ i := Equiv.symm_apply_apply σ _
  have move := physicalCopyPairTest_covariant R square braid self fix s (σ (ι i)) (σ (κ i))
  rw [left, right] at move
  have through : E (ι i) (κ i) * action s = action s * E (σ (ι i)) (σ (κ i)) := by
    rw [← move, conjugateByPermutation, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
  change E (ι i) (κ i) * (action s * D) = action s * D
  rw [← Matrix.mul_assoc, through, Matrix.mul_assoc, interleavedCableCopy_matching_test R square braid self fix natural]

include self fix natural in
/-- An equality test can use either endpoint of a pair known to
agree on the given matrix range. -/
theorem physicalCopyPairTest_replace_on_copiedCable {U : Type*} [Fintype U] (a b c : Fin (q + q))
    (M : Matrix W U ℂ) (supports : E a b * M = M) :
    E a c * M = E b c * M := by
  have m₀ := physicalCopyPairTest_transitive R square braid self fix natural b a c
  rw [physicalCopyPairTest_symm R square braid self fix b a] at m₀
  have m₁ := physicalCopyPairTest_transitive R square braid self fix natural a b c
  have perm : E a c * E b c = E b c * E a c :=
    (physicalCopyPairTest_commute R square braid self fix natural a c b c).eq
  have consequence : E a b * E a c = E a b * E b c := by
    rw [← m₀, Matrix.mul_assoc, perm, ← Matrix.mul_assoc, m₁]
  have swapA := (physicalCopyPairTest_commute R square braid self fix natural a c a b).eq
  have swapB := (physicalCopyPairTest_commute R square braid self fix natural a b b c).eq
  calc
    E a c * M = E a c * (E a b * M) := by rw [supports]
    _ = (E a b * E a c) * M := by rw [← Matrix.mul_assoc, swapA]
    _ = E b c * M := by rw [consequence, swapB, Matrix.mul_assoc, supports]

include self fix natural in
/-- The same equality test on the two cable blocks has the same
effect on the output of the grouped coproduct. -/
theorem groupedPhysicalCableCopy_matching_pair_test (i j : Fin (n + 2)) :
    E (ι i) (ι j) * G = E (κ i) (κ j) * G := by
  have mi := groupedPhysicalCableCopy_matching_test R square braid self fix natural i
  have mj := groupedPhysicalCableCopy_matching_test R square braid self fix natural j
  calc
    E (ι i) (ι j) * G = E (κ i) (ι j) * G :=
      physicalCopyPairTest_replace_on_copiedCable R square braid self fix natural _ _ _ _ mi
    _ = E (κ i) (κ j) * G := by
      rw [physicalCopyPairTest_symm R square braid self fix (κ i) (ι j),
        physicalCopyPairTest_symm R square braid self fix (κ i) (κ j)]
      exact physicalCopyPairTest_replace_on_copiedCable R square braid self fix natural _ _ _ _ mj

end SymPlGH.CopyPartition
