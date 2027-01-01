module

public import SymPlGH.Bridge.Numeric.NumericRawRowReorderProgram
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Costed inverse row table for fixed copied blocks

The physical writer prints a base prefix followed by one fixed-size
block per selected occurrence. The generic writer keeps the base
prefix but applies one fixed permutation inside every copied block.
This standard-TM2 program prints the inverse physical row index for
each target row, using unary base and occurrence counts so the table
length is paid by the input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev N_numericFixedBlockInverseRowTable := natBitEncoding
abbrev U_numericFixedBlockInverseRowTable := unaryNatBitEncoding
abbrev LN_numericFixedBlockInverseRowTable := listBitEncoding N_numericFixedBlockInverseRowTable
abbrev NumericFixedBlockInverseRowTable.Counts := prodBitEncoding U_numericFixedBlockInverseRowTable U_numericFixedBlockInverseRowTable
open NumericFixedBlockInverseRowTable
abbrev NumericFixedBlockInverseRowTable.ClientInput := prodBitEncoding Counts N_numericFixedBlockInverseRowTable

/-- Inverse source row of one target row for a fixed local block
permutation. The out-of-range local lookup defaults to zero, but the
whole-table theorem only calls it at valid target positions. -/
noncomputable def numericFixedBlockInverseRowClient
    (blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth)) :
    Program ((ℕ × ℕ) × ℕ) ℕ ClientInput N_numericFixedBlockInverseRowTable := by
  let context : Program _ _ ClientInput Counts :=
    projectFirst Counts N_numericFixedBlockInverseRowTable
  let target : Program _ _ ClientInput N_numericFixedBlockInverseRowTable :=
    projectSecond Counts N_numericFixedBlockInverseRowTable
  let base := unaryToBinary.comp
    ((projectFirst U_numericFixedBlockInverseRowTable U_numericFixedBlockInverseRowTable).comp context)
  let width : Program _ _ ClientInput N_numericFixedBlockInverseRowTable :=
    constant ClientInput N_numericFixedBlockInverseRowTable blockWidth
  let isBase := lessThan.comp (target.fanout base)
  let displacement := subtract.comp (target.fanout base)
  let quotientRemainder := naturalDivMod.comp
    (displacement.fanout width)
  let occurrence := (projectFirst N_numericFixedBlockInverseRowTable N_numericFixedBlockInverseRowTable).comp quotientRemainder
  let localIndex := (projectSecond N_numericFixedBlockInverseRowTable N_numericFixedBlockInverseRowTable).comp quotientRemainder
  let inverseTable : Program _ _ ClientInput LN_numericFixedBlockInverseRowTable :=
    constant ClientInput LN_numericFixedBlockInverseRowTable
      (List.ofFn fun slot : Fin blockWidth => (localPerm.symm slot).val)
  let physicalLocal := (selectFramedListGetD N_numericFixedBlockInverseRowTable 0).comp
    (localIndex.fanout inverseTable)
  let physicalPrefix := multiplication.comp
    (occurrence.fanout width)
  let physicalGenerated := add.comp
    (physicalPrefix.fanout physicalLocal)
  let physical := add.comp (base.fanout physicalGenerated)
  exact (selectByBool N_numericFixedBlockInverseRowTable).comp
    (isBase.fanout (target.fanout physical))

/-- The inverse row client computes the inverse block permutation at a row. -/
@[simp] theorem numericFixedBlockInverseRowClient_run
    (blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (base occurrence target : ℕ) :
    (numericFixedBlockInverseRowClient blockWidth localPerm).run
        ((base, occurrence), target) =
      if target < base then target
      else base + ((target - base) / blockWidth) * blockWidth +
        (List.ofFn fun slot : Fin blockWidth =>
          (localPerm.symm slot).val)[(target - base) % blockWidth]?.getD 0 := by
  simp [numericFixedBlockInverseRowClient, Nat.add_assoc]

/-- Print the complete inverse physical row-index table for a base
prefix and `occurrenceCount` copied fixed blocks. -/
noncomputable def numericFixedBlockInverseRowTable
    (blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth)) :
    Program (ℕ × ℕ) (List ℕ) Counts LN_numericFixedBlockInverseRowTable := by
  let base := projectFirst U_numericFixedBlockInverseRowTable U_numericFixedBlockInverseRowTable
  let occurrence := projectSecond U_numericFixedBlockInverseRowTable U_numericFixedBlockInverseRowTable
  let width : Program _ _ Counts U_numericFixedBlockInverseRowTable :=
    constant Counts U_numericFixedBlockInverseRowTable blockWidth
  let generated := mulUnary.comp (occurrence.fanout width)
  let total := addUnary.comp (base.fanout generated)
  let targets := unaryRange.comp total
  exact (retainedWordRow
    (numericFixedBlockInverseRowClient blockWidth localPerm)).comp
      ((Program.identity Counts).fanout targets)

/-- The inverse row table lists the inverse block permutation at every row. -/
@[simp] theorem numericFixedBlockInverseRowTable_run
    (blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (base occurrenceCount : ℕ) :
    (numericFixedBlockInverseRowTable blockWidth localPerm).run
        (base, occurrenceCount) =
      (List.range (base + occurrenceCount * blockWidth)).map
        (fun target =>
          (numericFixedBlockInverseRowClient blockWidth localPerm).run
            ((base, occurrenceCount), target)) := by
  simp [numericFixedBlockInverseRowTable]

/-- The row permutation implemented by the fixed-block table: the
base prefix is fixed and each generated block applies the same local
permutation. -/
noncomputable def fixedBlockRowPerm
    (base blockCount blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth)) :
    Equiv.Perm (Fin (base + blockCount * blockWidth)) := by
  let generated : Equiv.Perm (Fin (blockCount * blockWidth)) :=
    finProdFinEquiv.symm |>.trans
      (Equiv.prodCongr (Equiv.refl _) localPerm) |>.trans
        finProdFinEquiv
  exact finSumFinEquiv.symm |>.trans
    (Equiv.sumCongr (Equiv.refl _) generated) |>.trans
      finSumFinEquiv

/-- The block row permutation fixes the base rows. -/
theorem fixedBlockRowPerm_base
    (base blockCount blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (index : Fin base) :
    fixedBlockRowPerm base blockCount blockWidth localPerm
        (Fin.castAdd _ index) = Fin.castAdd _ index := by
  simp [fixedBlockRowPerm, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]

/-- The block row permutation acts on generated rows by the local permutation. -/
theorem fixedBlockRowPerm_generated
    (base blockCount blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (block : Fin blockCount) (slot : Fin blockWidth) :
    fixedBlockRowPerm base blockCount blockWidth localPerm
        (Fin.natAdd base (finProdFinEquiv (block, slot))) =
      Fin.natAdd base
        (finProdFinEquiv (block, localPerm slot)) := by
  simp [fixedBlockRowPerm, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]

/-- The inverse row client fixes the base rows. -/
theorem numericFixedBlockInverseRowClient_base
    (base blockCount blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (index : Fin base) :
    (numericFixedBlockInverseRowClient blockWidth localPerm).run
        ((base, blockCount), index.val) = index.val := by
  rw [numericFixedBlockInverseRowClient_run]
  simp [index.isLt]

/-- The inverse row client acts on generated rows by the inverse local permutation. -/
theorem numericFixedBlockInverseRowClient_generated
    (base blockCount blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (block : Fin blockCount) (slot : Fin blockWidth) :
    (numericFixedBlockInverseRowClient blockWidth localPerm).run
      ((base, blockCount),
        (Fin.natAdd base (finProdFinEquiv (block, slot))).val) =
      (Fin.natAdd base
        (finProdFinEquiv (block, localPerm.symm slot))).val := by
  rw [numericFixedBlockInverseRowClient_run]
  simp only [Fin.val_natAdd, finProdFinEquiv_apply_val]
  have hsmall : slot.val < blockWidth := slot.isLt
  have hwidth : 0 < blockWidth := lt_of_le_of_lt (Nat.zero_le _) hsmall
  have hnot : ¬ base + (slot.val + blockWidth * block.val) < base := by omega
  simp only [hnot, ite_false, Nat.add_sub_cancel_left]
  have hdiv : (slot.val + blockWidth * block.val) / blockWidth = block.val := by
    rw [Nat.add_mul_div_left _ _ hwidth, Nat.div_eq_of_lt hsmall]
    omega
  have hmod : (slot.val + blockWidth * block.val) % blockWidth = slot.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
  rw [hdiv, hmod]
  simp [hsmall, Nat.add_comm, Nat.mul_comm, Nat.add_assoc]

/-- Every valid target-row read is the inverse of the typed
fixed-block permutation, including the base prefix and width-zero
case. -/
theorem numericFixedBlockInverseRowClient_exact
    (base blockCount blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (target : Fin (base + blockCount * blockWidth)) :
    (numericFixedBlockInverseRowClient blockWidth localPerm).run
        ((base, blockCount), target.val) =
      ((fixedBlockRowPerm base blockCount blockWidth localPerm).symm target).val := by
  obtain ⟨part, rfl⟩ := finSumFinEquiv.surjective target
  cases part with
  | inl index =>
      rw [finSumFinEquiv_apply_left]
      have hinv :
          (fixedBlockRowPerm base blockCount blockWidth localPerm).symm
            (Fin.castAdd _ index) = Fin.castAdd _ index := by
        rw [Equiv.symm_apply_eq]
        exact (fixedBlockRowPerm_base base blockCount blockWidth
          localPerm index).symm
      rw [hinv]
      exact numericFixedBlockInverseRowClient_base base blockCount
        blockWidth localPerm index
  | inr generated =>
      obtain ⟨pair, rfl⟩ := finProdFinEquiv.surjective generated
      rcases pair with ⟨block, slot⟩
      rw [finSumFinEquiv_apply_right]
      have hinv :
          (fixedBlockRowPerm base blockCount blockWidth localPerm).symm
              (Fin.natAdd base (finProdFinEquiv (block, slot))) =
            Fin.natAdd base
              (finProdFinEquiv (block, localPerm.symm slot)) := by
        rw [Equiv.symm_apply_eq]
        simpa using
          (fixedBlockRowPerm_generated base blockCount blockWidth
            localPerm block (localPerm.symm slot)).symm
      rw [hinv]
      exact numericFixedBlockInverseRowClient_generated base blockCount
        blockWidth localPerm block slot

/-- The paid table is exactly the inverse index list consumed by
`numericRawRowReorderProgram`. -/
theorem numericFixedBlockInverseRowTable_typed
    (base blockCount blockWidth : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth)) :
    (numericFixedBlockInverseRowTable blockWidth localPerm).run
        (base, blockCount) =
      List.ofFn (fun target : Fin (base + blockCount * blockWidth) =>
        ((fixedBlockRowPerm base blockCount blockWidth localPerm).symm
          target).val) := by
  rw [numericFixedBlockInverseRowTable_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simpa using numericFixedBlockInverseRowClient_exact base blockCount
      blockWidth localPerm ⟨index, by simpa using hleft⟩

/-- Transport the inverse table through a source-proved equality of
the physical row count with the fixed-block count. -/
theorem numericFixedBlockInverseRowTable_cast
    (base blockCount blockWidth length : ℕ)
    (localPerm : Equiv.Perm (Fin blockWidth))
    (hlength : length = base + blockCount * blockWidth) :
    (numericFixedBlockInverseRowTable blockWidth localPerm).run
        (base, blockCount) =
      List.ofFn (fun target : Fin length =>
        (((Fin.castOrderIso hlength).toEquiv.trans
          ((fixedBlockRowPerm base blockCount blockWidth localPerm).trans
            (Fin.castOrderIso hlength.symm).toEquiv)).symm target).val) := by
  subst length
  simpa using numericFixedBlockInverseRowTable_typed base blockCount
    blockWidth localPerm

end SymPlGH.Bridge
