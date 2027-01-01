module

public import SymPlGH.Problem.CompiledWordOwnerTape

/-!
# Keep actual word operands earlier on the compiled owner tape
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2550

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

/-- Operands of a printed operator retain the type of its original
chronological seat. -/
theorem addressed_operands_earlier {n : ℕ} (d : WordDag ℕ n) (i : ℕ) (row : AddressedWordRow)
    (read : d.addressedWord[i]? = some row) (operator : row.2.1 = true) :
    row.2.2.2.1 < i ∧ (row.2.2.1 = false → row.2.2.2.2 < i) := by
  induction d with
  | nil => cases read
  | @push n before instruction ih =>
    rw [WordDag.addressedWord_push] at read
    by_cases old : i < n
    · rw [List.getElem?_append_left (by rwa [WordDag.addressedWord_length])] at read
      exact ih read
    · have existsRead := (List.getElem?_eq_some_iff.mp read).1
      rw [List.length_append,WordDag.addressedWord_length,List.length_singleton] at existsRead
      have newest : i = n := by omega
      subst i
      have thisRow : (instruction.map Fin.val).addressedRow = row := by
        rw [List.getElem?_append_right (show before.addressedWord.length ≤
            n by simp only [WordDag.addressedWord_length, le_refl]),
          WordDag.addressedWord_length,Nat.sub_self] at read
        exact Option.some.inj read
      rw [← thisRow] at operator ⊢
      cases instruction with
      | empty => cases operator
      | letter => cases operator
      | cat left right =>
        exact ⟨left.isLt,fun _ => right.isLt⟩
      | dual child =>
        exact ⟨child.isLt,fun impossible => by cases impossible⟩

variable {Kind Binding : Type} {a w cols : ℕ}
  (kindBits : BitEncoding Kind) (bindingBits : BitEncoding Binding)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

local notation "Bundle" => Fin cols → OwnerCornerInstruction Kind a w cols
local notation "Strip" => addressedWordStripRosterProgram kindBits bindingBits kinds ports letter route

private theorem stripOwnerInstruction_child {n : ℕ} (d : WordDag ℕ n) (binding : Binding)
    (routes : List (WordBlockRoute cols)) (i : ℕ) (row : AddressedWordRow) (source : d.addressedWord[i]? = some row)
    (column : Fin cols) (port : Fin w) (child : OwnerColumn cols)
    (read : (stripColumnInstruction kindBits bindingBits kinds ports letter binding routes i row column).2 port =
        some child) :
    child.1 < i := by
  unfold stripColumnInstruction at read
  dsimp only at read
  split at read
  · rename_i operator
    have earlier := addressed_operands_earlier d i row source operator
    split at read
    · split at read
      · cases read
      · dsimp only at read
        split at read
        · exact (congrArg Prod.fst (Option.some.inj read)) ▸ earlier.1
        · cases read
    · rename_i concatenates
      have forward : row.2.2.1 = false := Bool.eq_false_of_not_eq_true concatenates
      split at read
      · cases read
      · dsimp only at read
        split at read
        · exact (congrArg Prod.fst (Option.some.inj read)) ▸ earlier.1
        · split at read
          · exact (congrArg Prod.fst (Option.some.inj read)) ▸ (earlier.2 forward)
          · cases read
  · cases read

/-- Compatibility of the actual compiled owner column dependencies
with the chronological word addresses. -/
theorem addressedWordStripRosterProgram_earlier {n : ℕ} (d : WordDag ℕ n) (binding : Binding)
    (column : Fin cols) :
    RawOwnerTapeEarlier ((Strip).run (binding,d.addressedWord,(0,column))).1 := by
  intro i bundle found c port child dep
  rw [addressedWordStripRosterProgram_run,List.getElem?_mapIdx] at found
  obtain ⟨row,source,rfl⟩ := Option.map_eq_some_iff.mp found
  exact stripOwnerInstruction_child kindBits bindingBits kinds ports letter d binding _ i row source c port child dep

/-- Appending a compiled word keeps every operand earlier on the owner tape. -/
theorem appendCompiledWordOwnerTapeProgram_earlier {n : ℕ} (d : WordDag ℕ n) (binding : Binding)
    (column : Fin cols) (prior : WordOwnerRegistry Kind a w cols)
    (previous : RawOwnerTapeEarlier prior.2) (addresses : ∀ h ∈ prior.1, h < prior.2.length) :
    RawOwnerTapeEarlier
      ((appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route column).run
        (prior,binding,d.addressedWord)).2 := by
  rw [appendCompiledWordOwnerTapeProgram_run]
  apply appendWordOwnerRowsProgram_earlier kindBits prior _ previous addresses
  intro i bundle found c port child dep
  rw [List.getElem?_drop] at found
  have earlier := addressedWordStripRosterProgram_earlier kindBits bindingBits kinds ports letter route d binding column
  have complete := earlier _ bundle found c port child dep
  omega

end SymPlGH.Record
