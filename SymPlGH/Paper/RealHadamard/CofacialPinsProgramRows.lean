module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramSpec
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramFacesDefs

/-!
# Elimination of a label system with an affine solution set

The evaluation of the label system does not use its particular rows: it applies
to any exact-width system whose solutions are the label words of an affine set
`S` of labellings, with direction space `W`, on which the phase has vanishing
third differences. The value printed from the elimination, the coset and the
phase table is then the sum of `(-1)` to the phase over `S`. This covers the
sectors of the several-face evaluation.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.Bridge
open SymPlGH.Bridge.FiniteNetworkCyclicSmith

theorem labelSystemValue_eq_rows (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ)) :
    labelSystemValue n edges table =
      rowsSystemValue n edges (pinFrequencyBits table) (labelRows n edges table) := rfl

section Generic

variable {n : ℕ} {rows : List BoolParityRow}
variable (hwidth : ∀ row ∈ rows, row.1.length = 2 * n)

variable {basis : BoolParityBasis}
variable (hres : boolBasisAddRows (List.replicate (2 * n) none) rows = some basis)

variable {S : Set (Fin n → ZMod 2 × ZMod 2)}
variable (hrows : ∀ a : Fin (2 * n) → Bool,
  (∀ row ∈ rows, BoolParityRow.Satisfied row (List.ofFn a)) ↔ labelOfWord a ∈ S)

include hwidth hres hrows in
theorem rowsCosetPoint_mem (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    rowsCosetPoint n basis x ∈ S := by
  let free : Fin (boolBasisFreeCount basis) → Bool := fun i => decide (x i = 1)
  let e := boolBasisAddRowsFreeAssignmentEquiv _ _ hwidth basis hres
  have hlist := boolBasisAddRows_freeAssignmentEquiv_apply_list _ _ hwidth basis hres free
  have hmem := (hrows (e free).val).mp (e free).property
  rw [labelOfWord_eq_labelOfList, hlist] at hmem
  exact hmem

/-- The directions of the coset. -/
def rowsCosetDirection (hwidth : ∀ row ∈ rows, row.1.length = 2 * n)
    (hres : boolBasisAddRows (List.replicate (2 * n) none) rows = some basis) :
    (Fin (boolBasisFreeCount basis) → ZMod 2) →+ (Fin n → ZMod 2 × ZMod 2) where
  toFun x := rowsCosetPoint n basis x + rowsCosetPoint n basis 0
  map_zero' := labelling_add_self _
  map_add' x y := by
    have h := rowsCosetPoint_add hwidth hres x y
    calc rowsCosetPoint n basis (x + y) + rowsCosetPoint n basis 0
        = rowsCosetPoint n basis x + rowsCosetPoint n basis y := h
      _ = (rowsCosetPoint n basis x + rowsCosetPoint n basis 0) +
          (rowsCosetPoint n basis y + rowsCosetPoint n basis 0) := by
        rw [add_add_add_comm, labelling_add_self, add_zero]

theorem rowsCosetPoint_eq (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    rowsCosetPoint n basis x = rowsCosetPoint n basis 0 + rowsCosetDirection hwidth hres x := by
  change _ = rowsCosetPoint n basis 0 + (rowsCosetPoint n basis x + rowsCosetPoint n basis 0)
  rw [add_comm (rowsCosetPoint n basis x), ← add_assoc, labelling_add_self, zero_add]

theorem rowsCosetDirection_smul (c : ZMod 2) (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    rowsCosetDirection hwidth hres (c • x) = c • rowsCosetDirection hwidth hres x := by
  rcases zmod_two_cases c with rfl | rfl
  · simp
  · simp

variable {W : Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2)}
variable (hdir : ∀ s ∈ S, ∀ ℓ, ℓ ∈ S ↔ ℓ - s ∈ W)

include hrows hdir in
theorem rowsCosetDirection_mem (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    rowsCosetDirection hwidth hres x ∈ W := by
  have h := (hdir _ (rowsCosetPoint_mem hwidth hres hrows 0) _).mp
    (rowsCosetPoint_mem hwidth hres hrows x)
  rw [sub_eq_add_neg, labelling_neg_eq] at h
  exact h

variable {φ : (Fin n → ZMod 2 × ZMod 2) → ZMod 2}

include hwidth hres hrows hdir in
theorem thirdDifferences_rowsCosetPhase (hcube : ∀ s ∈ S, ThirdDifferencesVanish φ s W) :
    ThirdDifferencesVanish (fun x => φ (rowsCosetPoint n basis x)) 0 ⊤ := by
  have h := hcube _ (rowsCosetPoint_mem hwidth hres hrows 0)
  intro x _ y _ z _
  have hxyz := h _ (rowsCosetDirection_mem hwidth hres hrows hdir x) _
    (rowsCosetDirection_mem hwidth hres hrows hdir y) _
        (rowsCosetDirection_mem hwidth hres hrows hdir z)
  rw [← hxyz]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
    fun c _ => ?_
  simp only
  rw [rowsCosetPoint_eq hwidth hres, zero_add, map_add, map_add, rowsCosetDirection_smul,
    rowsCosetDirection_smul, rowsCosetDirection_smul, ← add_assoc, ← add_assoc]

open Classical in
include hwidth hres hrows in
theorem sum_rows_eq_free :
    (∑ ℓ : Fin n → ZMod 2 × ZMod 2, if ℓ ∈ S then bitSign ℤ (φ ℓ) else 0) =
      ∑ bits : Fin (boolBasisFreeCount basis) → Bool,
        bitSign ℤ (φ (rowsCosetPoint n basis fun i => boolToF2 (bits i))) := by
  rw [← Fintype.sum_equiv (labelWordEquiv n) (fun a => if ∀ row ∈ rows,
      BoolParityRow.Satisfied row (List.ofFn a) then bitSign ℤ (φ (labelOfWord a)) else 0) _
    (fun a => by
      by_cases hA : ∀ row ∈ rows, BoolParityRow.Satisfied row (List.ofFn a)
      · rw [ite_eq_left hA]; exact (ite_eq_left ((hrows a).mp hA)).symm
      · rw [ite_eq_right hA]; exact (ite_eq_right fun hB => hA ((hrows a).mpr hB)).symm)]
  rw [boolBasisAddRows_sum_over_free _ _ hwidth basis hres]
  refine Finset.sum_congr rfl fun bits _ => ?_
  have hlist := boolBasisAddRows_freeAssignmentEquiv_apply_list _ _ hwidth basis hres bits
  unfold rowsCosetPoint
  rw [labelOfWord_eq_labelOfList, hlist]
  congr 3
  unfold freeWord
  exact congrArg (boolBasisBackSubstituteFree basis)
    (congrArg List.ofFn (funext fun i => (decide_boolToF2 (bits i)).symm))

end Generic

open Classical in
/-- **A label system with an affine solution set is evaluated by elimination and
pair completion.** -/
theorem rowsSystemValue_eq {n : ℕ} {rows : List BoolParityRow} {edges : List (ℕ × ℕ)}
    {pinBits : List (Bool × Bool)} (hwidth : ∀ row ∈ rows, row.1.length = 2 * n)
    {S : Set (Fin n → ZMod 2 × ZMod 2)}
    (hrows : ∀ a : Fin (2 * n) → Bool,
      (∀ row ∈ rows, BoolParityRow.Satisfied row (List.ofFn a)) ↔ labelOfWord a ∈ S)
    {W : Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2)} (hdir : ∀ s ∈ S, ∀ ℓ, ℓ ∈ S ↔ ℓ - s ∈ W)
    {φ : (Fin n → ZMod 2 × ZMod 2) → ZMod 2} (hcube : ∀ s ∈ S, ThirdDifferencesVanish φ s W)
    (hφ : ∀ w : List Bool, w.length = 2 * n →
      boolToF2 (cofacialPhaseAt n edges pinBits w) = φ (labelOfList n w)) :
    rowsSystemValue n edges pinBits rows =
      ∑ ℓ : Fin n → ZMod 2 × ZMod 2, if ℓ ∈ S then bitSign ℤ (φ ℓ) else 0 := by
  unfold rowsSystemValue
  cases hres : boolBasisAddRows (List.replicate (2 * n) none) rows with
  | none =>
    symm
    refine Finset.sum_eq_zero fun ℓ _ => ite_eq_right fun hℓ => ?_
    have hnone : boolSolveRows (2 * n) rows = none := by simp [boolSolveRows, hres]
    have hsat := (hrows ((labelWordEquiv n).symm ℓ)).mpr (by
      change (labelWordEquiv n) ((labelWordEquiv n).symm ℓ) ∈ S
      rw [Equiv.apply_symm_apply]; exact hℓ)
    exact boolSolveRows_none_no_solution (2 * n) rows hwidth hnone ⟨_, by simp, hsat⟩
  | some basis =>
    simp only
    rw [cofacialPhaseTable_rowsCoset hwidth hres hφ, sum_rows_eq_free hwidth hres hrows]
    simp only [decide_eq_true_eq]
    have hg := sum_bitSign_family_eq_gaussianPair (M := Fin (boolBasisFreeCount basis) → ZMod 2)
      (W := ⊤) gaussI gaussI_sq (thirdDifferences_rowsCosetPhase hwidth hres hrows hdir hcube)
      (fun i => ⟨unitParameter _ i, Submodule.mem_top⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, zero_add, sum_unitParameter] at hg
    have hre := congrArg Zsqrtd.re hg
    rw [re_bitSign_mul_gaussianPairValue] at hre
    rw [← hre]
    rw [← Zsqrtd.re_intCast (d := -1) (∑ bits : Fin (boolBasisFreeCount basis) → Bool,
      bitSign ℤ (φ (rowsCosetPoint n basis fun i => boolToF2 (bits i))))]
    push_cast [cast_bitSign]
    rfl

end SymPlGH.Paper.RealHadamard
