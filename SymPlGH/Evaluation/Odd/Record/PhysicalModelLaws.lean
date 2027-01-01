module

public import SymPlGH.Evaluation.Odd.Record.PhysicalModelDatum

/-!
# The identities of the code datum

Section 13: the code datum (`codeDatum`) satisfies all identities of a record datum
(`codeLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames CodeModel
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable (S : Type) [Fintype S] [DecidableEq S] (n : S → ℕ) (a₀ : S)

local notation "D" => codeDatum S n a₀

/-- The adjoint of the code datum is the transpose. -/
theorem codeDatum_adj {m m' : Type} (M : Matrix m m' rationalPresentation.K) : (D).adj M = M.transpose := by
  ext i j
  rfl

/-- The coproduct of the code datum is the diagonal indicator. -/
theorem codeDatum_comul (j : (D).Reg) (a b : (D).Reg) :
    (D).comul (a, b) j = if a = j ∧ b = j then 1 else 0 := rfl

/-- The product of the code datum is the diagonal indicator. -/
theorem cd_mul (i : (D).Reg) (ab : (D).Reg × (D).Reg) :
    (D).mul i ab = if ab.1 = i ∧ ab.2 = i then 1 else 0 := rfl

/-- The unit of the code datum is the constant one. -/
theorem cd_unit (i : (D).Reg) : (D).unit i = 1 := rfl

/-- The root of the code datum is the constant one. -/
theorem cd_root (i : (D).Reg) : (D).root i = 1 := rfl

/-- The slot action of the code datum is the permutation matrix of the shift. -/
theorem cd_slot (g : (D).Perms) (i j : (D).Reg) :
    (D).slotAction g i j = if j = shift i g then 1 else 0 := rfl

/-- The passage of the code datum is the swap indicator. -/
theorem cd_pass (a : Fin (D).letters) (p : Fin ((D).letterDim a) × (D).Reg) (q : (D).Reg × Fin ((D).letterDim a)) :
    (D).passage a p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl

/-- The reader of the code datum is the indicator that the slot permutation sends the reference slot
to the read value. -/
theorem cd_reader (a : Fin (D).letters) (i : Fin ((D).slots ((D).letterSort a)))
    (p p' : (D).Reg × Fin ((D).letterDim a)) :
    (D).reader a i p p' = if p = p' ∧ listOf S n p.1 a₀ i = p.2 then 1 else 0 := rfl

/-- The reading of the code datum is the indicator of the identity permutation. -/
theorem cd_reading (i : (D).Reg) : (D).reading i = if listOf S n i = 1 then 1 else 0 := rfl

/-- The conjugation of the code datum is the identity. -/
theorem cd_conj (z : ℚ) : (D).conj z = z := rfl

/-- The slot projection of the code datum is the indicator of the shifted pair. -/
theorem codeDatum_pi (g : (D).Perms) (i : (D).Reg) (a b : (D).Reg) :
    (D).pi g i (a, b) = if a = i ∧ b = shift i g then 1 else 0 := by
  simp only [RecordDatum.pi, Matrix.of_apply, cd_mul, cd_slot]
  rw [Finset.sum_eq_single i (fun t _ ht => by split_ifs <;> simp_all) (by simp)]
  split_ifs <;> simp_all

/-- Unfolding the code datum. -/
local macro "unf" : tactic => `(tactic| (try simp only [cd_mul, cd_unit, cd_root, cd_slot, cd_pass,
  cd_reader, cd_reading, cd_conj, codeDatum_comul, codeDatum_adj, Matrix.transpose_apply, codeDatum_pi,
  Matrix.of_apply, Matrix.one_apply, Matrix.kroneckerMap_apply]))

/-- Finishing a case split on indicators. -/
local macro "ind" : tactic => `(tactic| (unf; split_ifs <;> simp_all))

/-- Sums of a function vanishing off one point. -/
theorem codeSum_single {α : Type} [Fintype α] [DecidableEq α] (x : α) (f : α → ℚ) (h : ∀ t, t ≠ x → f t = 0) :
    ∑ t, f t = f x :=
  Finset.sum_eq_single x (fun t _ ht => h t ht) (by simp)

/-- The record product of the code datum is the pointwise product. -/
theorem prod_eq (z z' : (D).Reg → ℚ) (i : (D).Reg) : (D).prod z z' i = z i * z' i := by
  simp only [RecordDatum.prod]
  rw [codeSum_single i _ (fun t ht => Finset.sum_eq_zero fun u _ => by ind)]
  rw [codeSum_single i _ (fun t ht => by ind)]
  simp

/-- Summing against the reading picks the value at the identity permutation. -/
theorem reading_sum (f : Fin (Fintype.card (SlotPerm n)) → ℚ) :
    ∑ i, (if listOf S n i = 1 then (1 : ℚ) else 0) * f i = f ((listOf S n).symm 1) := by
  rw [codeSum_single ((listOf S n).symm 1) _ (fun t ht => by
    have h : ¬ listOf S n t = 1 := fun e => ht (by rw [← e]; simp)
    simp [h])]
  simp

end SymPlGH.Evaluation.Odd.Record
