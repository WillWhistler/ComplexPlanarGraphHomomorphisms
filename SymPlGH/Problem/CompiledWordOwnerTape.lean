module

public import SymPlGH.Problem.OwnerWordAddresses
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Extend the physical owner tape with the signed word suffix

The word compiler can read the full chronological word table, but
only the newly issued words allocate owner instructions. The saved
coefficient rows and all original assignment seats stay in place.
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

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Input" => prodBitEncoding Registry (prodBitEncoding bindingBits addressedWordBits)
local notation "BundleBits" => finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols)
local notation "Strip" => addressedWordStripRosterProgram kindBits bindingBits kinds ports letter route

attribute [local irreducible] addressedWordStripRosterProgram appendWordOwnerRowsProgram

/-- The program extending the owner tape with the signed word columns. -/
def appendCompiledWordOwnerTapeProgram (column : Fin cols) :
    Program (WordOwnerRegistry Kind a w cols × (Binding × AddressedWord))
      (WordOwnerRegistry Kind a w cols) Input Registry := by
  let prior := projectFirst Registry (prodBitEncoding bindingBits addressedWordBits)
  let data := projectSecond Registry (prodBitEncoding bindingBits addressedWordBits)
  let binding := (projectFirst bindingBits addressedWordBits).comp data
  let words := (projectSecond bindingBits addressedWordBits).comp data
  let root := constant Input (ownerColumnBits cols) (0,column)
  let roster := (Strip).comp (binding.fanout (words.fanout root))
  let rows := (projectFirst (listBitEncoding BundleBits) (ownerColumnBits cols)).comp roster
  let oldAddresses := (projectFirst (listBitEncoding natBitEncoding) (listBitEncoding BundleBits)).comp prior
  let previous := (lengthFramedList natBitEncoding).comp oldAddresses
  let suffix := (dropVariableFramedList BundleBits).comp (previous.fanout rows)
  exact (appendWordOwnerRowsProgram kindBits).comp (prior.fanout suffix)

/-- The owner tape program appends the compiled word's owners to the registry. -/
theorem appendCompiledWordOwnerTapeProgram_run (column : Fin cols) (prior : WordOwnerRegistry Kind a w cols)
    (binding : Binding) (words : AddressedWord) :
    let rows := ((Strip).run (binding,words,(0,column))).1
    (appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route column).run
        (prior, binding, words) =
      (appendWordOwnerRowsProgram kindBits).run (prior,rows.drop prior.1.length) := by
  simp only [appendCompiledWordOwnerTapeProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    constant_run,lengthFramedList_run,dropVariableFramedList_run]

/-- The owner tape grows by the number of new words. -/
theorem appendCompiledWordOwnerTapeProgram_count (column : Fin cols) (prior : WordOwnerRegistry Kind a w cols)
    (binding : Binding) (words : AddressedWord) (kept : prior.1.length ≤ words.length) :
    let written := (appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route column).run (prior,
        binding, words)
    prior.1 <+: written.1 ∧ prior.2 <+: written.2 ∧
      written.1.length = words.length ∧ written.2.length = prior.2.length+(words.length-prior.1.length) := by
  rw [appendCompiledWordOwnerTapeProgram_run,appendWordOwnerRowsProgram_run]
  dsimp only
  refine ⟨List.prefix_append _ _,List.prefix_append _ _,?_,?_⟩
  · simp only [List.length_append,List.length_mapIdx,List.length_drop,addressedWordStripRosterProgram_length]
    omega
  · simp only [List.length_append,List.length_map,List.length_drop,addressedWordStripRosterProgram_length]

end SymPlGH.Record
