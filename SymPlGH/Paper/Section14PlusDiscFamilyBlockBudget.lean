module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14PlusWrapBounds
public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold

/-! Size bounds for symbolic cup blocks. Each requested cut can expose one sibling
per level of the compressed word program. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- Each gap can request a cut in each copy of the string. The number of
levels is bounded by the program length, even for an out-of-range node. -/
theorem sCupBlocks_length_le (p : ℕ) (G : List ℕ) :
    (sCupBlocks Cat ws p G).length ≤ 1 + ws.length * (2 * G.length) := by
  rw [sCupBlocks, List.length_map]
  by_cases hp : p < ws.length
  · refine (refsCut_length_le Cat ws _ _ _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul hp ?_) _)
    refine (wrapCuts_length_le _ _ _).trans ?_
    rw [List.length_append, List.length_map, two_mul]
  · have he : ws.getD p .empty = .empty := by
      rw [List.getD_eq_default]
      exact Nat.le_of_not_lt hp
    rw [refsCut, he]
    split <;> simp

theorem sCupBlocks_length_le_size (p : ℕ) (G : List ℕ) :
    (sCupBlocks Cat ws p G).length ≤ 1 + programBits.size ws * (2 * G.length) :=
  (sCupBlocks_length_le Cat ws p G).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (length_le_listBitEncodingSize wordNodeBits ws)) _)

/-- A symbolic block contains just one port of the expanded program. -/
theorem sNodePort_size_le (p : ℕ) (b : Bool) :
    swBits.size [sNodePort Cat ws p b] ≤ 8 * programBits.size (Cat.plusProgram ws) + 24 := by
  have ha : (sNodePort Cat ws p b).1 < (Cat.plusProgram ws).length := by
    apply PlusCatalogue.lt_len_of_low
    unfold sNodePort
    split
    · rename_i hp
      exact PlusCatalogue.low_flatAddr p hp b
    · exact PlusCatalogue.low_empty
  have hn : natBitEncoding.size (sNodePort Cat ws p b).1 ≤ (sNodePort Cat ws p b).1 := by
    rw [natBitEncoding_size_eq_natSize]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hw : (Cat.plusProgram ws).length ≤ programBits.size (Cat.plusProgram ws) :=
    length_le_listBitEncodingSize wordNodeBits _
  simp only [swBits, sitemBits, NB, BB, lsize_singleton, prodBitEncoding_size, boolBitEncoding_size]
  omega

theorem sCupBlocks_size_le (p : ℕ) (G : List ℕ) {X : List SItem}
    (h : X ∈ sCupBlocks Cat ws p G) :
    swBits.size X ≤ 8 * programBits.size (Cat.plusProgram ws) + 24 := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
  exact sNodePort_size_le Cat ws q.1 q.2

end SymPlGH.Paper.Section14Record
