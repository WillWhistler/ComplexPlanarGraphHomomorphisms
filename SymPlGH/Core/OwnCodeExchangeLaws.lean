module

public import SymPlGH.Core.LocalCopyNaturality
public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.OrderedCodePassageSquares

/-!
# Read the self passage in ordered code coordinates

The two equivalent triple indices keep the first and last
adjacent exchanges in the original word order. A carrier
half-braid and a carrier COPY square become their local
three-site equations without changing any coefficients.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {C : Type} [Fintype C] [DecidableEq C]

private def lastPairIndex (C : Type) : (Fin 3 → C) ≃ C × (C × C) where
  toFun x := (x 0,x 1,x 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv x := funext fun i => by fin_cases i <;> rfl
  right_inv p := by cases p; rfl

private def firstPairIndex (C : Type) : (Fin 3 → C) ≃ (C × C) × C :=
  (lastPairIndex C).trans (Equiv.prodAssoc C C C).symm

omit [Fintype C] [DecidableEq C] in
private theorem first_off_ports (x y : Fin 3 → C) :
    EqualOffPorts (adjacentWirePorts (0 : Fin 2)) x y ↔ x 2 = y 2 := by
  constructor
  · intro h
    apply h 2
    rintro ⟨i,hi⟩
    have impossible := congrArg Fin.val hi
    change 0 + i.val = 2 at impossible
    omega
  · intro h i outside
    fin_cases i
    · exact (outside ⟨0,rfl⟩).elim
    · exact (outside ⟨1,rfl⟩).elim
    · exact h

omit [Fintype C] [DecidableEq C] in
private theorem last_off_ports (x y : Fin 3 → C) :
    EqualOffPorts (adjacentWirePorts (1 : Fin 2)) x y ↔ x 0 = y 0 := by
  constructor
  · intro h
    apply h 0
    rintro ⟨i,hi⟩
    have impossible := congrArg Fin.val hi
    change 1 + i.val = 0 at impossible
    omega
  · intro h i outside
    fin_cases i
    · exact h
    · exact (outside ⟨0,rfl⟩).elim
    · exact (outside ⟨1,rfl⟩).elim

variable (E : Matrix (C × C) (C × C) ℂ)

local notation "S" => (E.submatrix (twoCodeIndex C) (twoCodeIndex C))
local notation "L" => (placedExchange S (0 : Fin 2))
local notation "M" => (placedExchange S (1 : Fin 2))
local notation "A" => (firstPairIndex C)
local notation "B" => (lastPairIndex C)
local notation "I" => (1 : Matrix C C ℂ)

private theorem first_pair_exchange : L = (E ⊗ₖ I).submatrix A A := by
  ext x y
  rw [placedExchange,localizeMatrix_apply,first_off_ports]
  change _ = E (x 0,x 1) (y 0,y 1) * I (x 2) (y 2)
  rw [Matrix.one_apply]
  by_cases same : x 2 = y 2 <;> simp only [same,ite_true,ite_false,mul_one,mul_zero]
  rfl

private theorem last_pair_exchange : M = (I ⊗ₖ E).submatrix B B := by
  ext x y
  rw [placedExchange,localizeMatrix_apply,last_off_ports]
  change _ = I (x 0) (y 0) * E (x 1,x 2) (y 1,y 2)
  rw [Matrix.one_apply]
  by_cases same : x 0 = y 0 <;> simp only [same,ite_true,ite_false,one_mul,zero_mul]
  rfl

private theorem self_cable_exchange : (successiveCablePassage E E).submatrix B A = L * M := by
  rw [successiveCablePassage_eq_placements, ← Matrix.submatrix_mul_equiv _ _ _ B _,
    first_pair_exchange,last_pair_exchange]
  rfl

/-- The three placements use exactly the ordered pairs `[0,1]`
and `[1,2]` of the half-braid's genuine adjacent exchanges. -/
theorem satisfiesAdjacentBraid_of_selfProbeHalfBraid (braid : ProbeHalfBraid E E E) :
    SatisfiesAdjacentBraid S := by
  have natural := (probeHalfBraid_iff_cableNatural E E E).mp braid
  unfold MatrixPassNatural at natural
  change L * M * L = M * L * M
  rw [Matrix.mul_assoc M L M,← self_cable_exchange E]
  rw [first_pair_exchange,last_pair_exchange,Matrix.submatrix_mul_equiv _ _ _ A _,
    Matrix.submatrix_mul_equiv _ _ _ B _,natural]

omit [Fintype C] in
private theorem first_pair_copy : ((coordinateCopy (C := C)) ⊗ₖ I).submatrix A (twoCodeIndex C) =
    copyFirstOfTwo := by
  ext x y
  change coordinateCopy (x 0,x 1) (y 0) * I (x 2) (y 1) =
    if x = ![y 0,y 0,y 1] then 1 else 0
  simp only [coordinateCopy,Matrix.one_apply]
  have same : x = ![y 0,y 0,y 1] ↔ (x 0,x 1) = (y 0,y 0) ∧ x 2 = y 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · intro h
      funext i
      fin_cases i
      · exact congrArg Prod.fst h.1
      · exact congrArg Prod.snd h.1
      · exact h.2
  simp only [same]
  split <;> split <;> simp_all

omit [Fintype C] in
private theorem last_pair_copy : (I ⊗ₖ (coordinateCopy (C := C))).submatrix B (twoCodeIndex C) =
    copyLastOfTwo := by
  ext x y
  change I (x 0) (y 0) * coordinateCopy (x 1,x 2) (y 1) =
    if x = ![y 0,y 1,y 1] then 1 else 0
  simp only [coordinateCopy,Matrix.one_apply]
  have same : x = ![y 0,y 1,y 1] ↔ x 0 = y 0 ∧ (x 1,x 2) = (y 1,y 1) := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · intro h
      funext i
      fin_cases i
      · exact h.1
      · exact congrArg Prod.fst h.2
      · exact congrArg Prod.snd h.2
  simp only [same]
  split <;> split <;> simp_all

/-- The exact original COPY square in the ordered three-site word. -/
theorem satisfiesCopyNaturality_of_selfProbeCopy
    (natural : MatrixPassNatural E (successiveCablePassage E E) (coordinateCopy (C := C))) :
    SatisfiesCopyNaturality S := by
  unfold MatrixPassNatural at natural
  change (L * M) * copyFirstOfTwo = copyLastOfTwo * S
  rw [← self_cable_exchange E,← first_pair_copy,← last_pair_copy,Matrix.submatrix_mul_equiv _ _ _ A _,
    Matrix.submatrix_mul_equiv _ _ _ (twoCodeIndex C) _,natural]

end SymPlGH.CopyPartition
