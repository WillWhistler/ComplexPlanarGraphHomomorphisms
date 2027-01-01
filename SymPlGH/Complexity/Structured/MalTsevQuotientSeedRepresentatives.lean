module

public import SymPlGH.Complexity.Structured.FixedProgramTable
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Read one representative of each quotient label in a frame

The entry oracle tags each original witness once. A bounded table
selects one original row at the first occurrence of each label.
An absent label remains absent, including at arity zero.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

noncomputable section

variable {d r : ℕ} {Context : Type}

local notation "W" => listBitEncoding (finBitEncoding d)
local notation "R" => listBitEncoding W
local notation "Q" => finBitEncoding r

/-- The fixed-size table keeps the actual witness word in each slot. -/
abbrev quotientRepresentativeBits (d r : ℕ) : BitEncoding (Fin r → Option (List (Fin d))) :=
  finitePiBitEncoding fun _ => optionBitEncoding (listBitEncoding (finBitEncoding d))

/-- Label the witnesses and select the first representative of each label. -/
def quotientSeedRepresentativesProgram (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q) :
    Program (Context × List (List (Fin d))) (Fin r → Option (List (Fin d)))
      (prodBitEncoding bits R) (quotientRepresentativeBits d r) := by
  let input := prodBitEncoding bits R
  let seeds := projectSecond bits R
  let names := retainedWordRow label
  exact tableFixedPrograms input (optionBitEncoding W) fun i =>
    let first := (firstIndexFramedList Q).comp ((constant input Q i).fanout names)
    (selectOptionalFramedList W).comp (first.fanout seeds)

/-- The representative of label `i` is the first seed with that label, if any. -/
@[simp] theorem quotientSeedRepresentativesProgram_run (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (context : Context) (seeds : List (List (Fin d))) (i : Fin r) :
    (quotientSeedRepresentativesProgram bits label).run (context,seeds) i =
      seeds[(seeds.map fun word => label.run (context,word)).idxOf i]? := by
  simp [quotientSeedRepresentativesProgram]

/-- Every printed word is one of the original witnesses and its
label read is the address of the slot. -/
theorem quotientSeedRepresentativesProgram_sound (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (context : Context) (seeds : List (List (Fin d))) (i : Fin r) (word : List (Fin d))
    (out : (quotientSeedRepresentativesProgram bits label).run (context,seeds) i = some word) :
    word ∈ seeds ∧ label.run (context,word) = i := by
  let names := seeds.map fun word => label.run (context,word)
  rw [quotientSeedRepresentativesProgram_run] at out
  change seeds[names.idxOf i]? = some word at out
  obtain ⟨within,read⟩ := List.getElem?_eq_some_iff.mp out
  have at_name : names.idxOf i < names.length := by simpa [names] using within
  have exactName := List.getElem_idxOf at_name
  change (seeds.map (fun word => label.run (context,word)))[names.idxOf i] = i at exactName
  rw [List.getElem_map, read] at exactName
  exact ⟨read ▸ List.getElem_mem within,exactName⟩

/-- The represented labels are exactly the image of the supplied rows. -/
theorem quotientSeedRepresentativesProgram_complete (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (context : Context) (seeds : List (List (Fin d))) (i : Fin r)
    (existsWord : ∃ word ∈ seeds, label.run (context,word) = i) :
    ∃ word, (quotientSeedRepresentativesProgram bits label).run (context,seeds) i = some word := by
  let names := seeds.map fun word => label.run (context,word)
  have member : i ∈ names := List.mem_map.mpr existsWord
  have live : names.idxOf i < names.length := List.idxOf_lt_length_iff.mpr member
  have within : names.idxOf i < seeds.length := by simpa [names] using live
  refine ⟨seeds[names.idxOf i], ?_⟩
  rw [quotientSeedRepresentativesProgram_run, List.getElem?_eq_getElem within]

end
end SymPlGH.Complexity.Structured
