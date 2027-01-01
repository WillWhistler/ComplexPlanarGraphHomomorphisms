module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramCRTKernelCard
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithGeneratorKernelCanonicalFactors
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurRow
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical reduction of Gram rows to a fixed CRT component

The numeric Gram table is already paid by its framed input. A fixed
component machine traverses each row and writes every entry's fixed
remainder. Its shape is unchanged and its entries become canonical for
the prime-power Smith preimage counter.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicGramComponentRowsProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicGramComponentRowsProgram := listBitEncoding N_finiteNetworkCyclicGramComponentRowsProgram
abbrev FiniteNetworkCyclicGramComponentRowsProgram.NLL := listBitEncoding NL_finiteNetworkCyclicGramComponentRowsProgram
open FiniteNetworkCyclicGramComponentRowsProgram

/-- Same physical Gram rows, with each entry reduced at one fixed
component modulus. -/
def gramComponentRows (modulus : ℕ)
    (rows : List (List ℕ)) : List (List ℕ) :=
  rows.map fun row => row.map fun entry => entry % modulus

/-- Total defaulted matrix lookup commutes with component reduction,
including malformed row and column indices. -/
theorem gramComponentRows_read
    (modulus : ℕ) (_hpositive : 0 < modulus)
    (rows : List (List ℕ)) (row column : ℕ) :
    ((gramComponentRows modulus rows)[row]?.getD [])[column]?.getD 0 =
      ((rows[row]?.getD [])[column]?.getD 0) % modulus := by
  simp only [gramComponentRows, List.getElem?_map]
  cases hrow : rows[row]? with
  | none => simp [Nat.zero_mod]
  | some source =>
      simp only [Option.map_some, Option.getD_some,
        List.getElem?_map]
      cases hcolumn : source[column]? with
      | none => simp [Nat.zero_mod]
      | some value => simp

/-- Every nested list frame pays for its own scan. -/
noncomputable def gramComponentRowsProgram (modulus : ℕ) :
    Program (List (List ℕ)) (List (List ℕ)) NLL NLL :=
  mapFramedList (mapFramedList
    (fixedNaturalModuloProgram modulus))

/-- The Gram component rows program reduces the rows modulo the modulus. -/
@[simp] theorem gramComponentRowsProgram_run
    (modulus : ℕ) (rows : List (List ℕ)) :
    (gramComponentRowsProgram modulus).run rows =
      gramComponentRows modulus rows := by
  simp [gramComponentRowsProgram, gramComponentRows]

/-- A square physical source becomes a canonical square at every
positive fixed component modulus. The original entries need no
component-specific bound. -/
theorem gramComponentRows_square
    (modulus width : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hshape : rows.length = width ∧
      ∀ row ∈ rows, row.length = width) :
    PrimePowerSquareGramWord modulus width
      (gramComponentRows modulus rows) := by
  refine ⟨by simpa [gramComponentRows] using hshape.1,
    ?_⟩
  intro row hrow
  obtain ⟨source, hsource, rfl⟩ :=
    List.mem_map.mp hrow
  refine ⟨by simpa using hshape.2 source hsource,
    ?_⟩
  intro entry hentry
  obtain ⟨sourceEntry, _, rfl⟩ :=
    List.mem_map.mp hentry
  exact Nat.mod_lt sourceEntry hpositive

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
