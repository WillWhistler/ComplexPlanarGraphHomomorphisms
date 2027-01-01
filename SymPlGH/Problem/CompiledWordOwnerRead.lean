module

public import SymPlGH.Problem.WordOwnerRegistryRead

/-!
# The actual word compiler preserves all installed owner reads
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2500

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind Binding : Type} {a w cols : ℕ}
  (kindBits : BitEncoding Kind) (bindingBits : BitEncoding Binding)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

local notation "Strip" => addressedWordStripRosterProgram kindBits bindingBits kinds ports letter route
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route

/-- The signed word update and any previously interleaved coefficients
share a single owner address space. Every occupied physical child of
the expanded column is read at its translated, original tape seat. -/
theorem appendCompiledWordOwnerTapeProgram_reads_of_letterReads {n m : ℕ} (before : WordDag ℕ n) (after : WordDag ℕ m)
    (retained : before.addressedWord <+: after.addressedWord) (oldBinding newBinding : Binding) (column : Fin cols)
    (prior : WordOwnerRegistry Kind a w cols)
    (read : prior.Reads ((Strip).run (oldBinding,before.addressedWord,(0,column))).1)
    (sameLetter : ∀ (i : ℕ) (row : AddressedWordRow) (packet : ℕ × Bool),
      before.addressedWord[i]? = some row → row.1 = some packet →
        letter.run (oldBinding,i,packet) = letter.run (newBinding,i,packet)) :
    ((Append column).run (prior,newBinding,after.addressedWord)).Reads
      ((Strip).run (newBinding,after.addressedWord,(0,column))).1 := by
  let old := ((Strip).run (oldBinding,before.addressedWord,(0,column))).1
  let now := ((Strip).run (newBinding,after.addressedWord,(0,column))).1
  obtain ⟨added,shape⟩ : old <+: now :=
    addressedWordStripRosterProgram_prefix_of_letterReads kindBits bindingBits kinds ports letter route
      before after.addressedWord retained oldBinding newBinding column sameLetter
  have earlier : RawOwnerTapeEarlier now :=
    addressedWordStripRosterProgram_earlier kindBits bindingBits kinds ports letter route after newBinding column
  rw [appendCompiledWordOwnerTapeProgram_run]
  change ((appendWordOwnerRowsProgram kindBits).run (prior,now.drop prior.1.length)).Reads now
  rw [read.count]
  change ((appendWordOwnerRowsProgram kindBits).run (prior,now.drop old.length)).Reads now
  rw [← shape,List.drop_left]
  exact appendWordOwnerRowsProgram_reads kindBits prior old added read (shape ▸ earlier)

/-- Appending a compiled word preserves all earlier owner reads. -/
theorem appendCompiledWordOwnerTapeProgram_reads {n m : ℕ} (before : WordDag ℕ n) (after : WordDag ℕ m)
    (retained : before.addressedWord <+: after.addressedWord) (binding : Binding) (column : Fin cols)
    (prior : WordOwnerRegistry Kind a w cols)
    (read : prior.Reads ((Strip).run (binding,before.addressedWord,(0,column))).1) :
    ((Append column).run (prior,binding,after.addressedWord)).Reads
      ((Strip).run (binding,after.addressedWord,(0,column))).1 :=
  appendCompiledWordOwnerTapeProgram_reads_of_letterReads kindBits bindingBits kinds ports letter route
    before after retained binding binding column prior read (fun _ _ _ _ _ => rfl)

end SymPlGH.Record
