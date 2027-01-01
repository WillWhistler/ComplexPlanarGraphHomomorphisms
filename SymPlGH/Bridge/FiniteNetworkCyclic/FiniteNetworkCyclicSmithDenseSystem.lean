module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseRow

/-!
# Source-paid dense normalization of a cyclic system

The unary dimension is retained and each physically framed sparse
equation is normalized by the checked dense-row program. The output
has the original row count and one canonical coefficient per declared
variable in every row of a valid system.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Dimension plus physically framed dense coefficient rows. -/
abbrev DenseSystemWord := ℕ × List (List ℕ × ℕ)

abbrev FiniteNetworkCyclicSmithDenseSystem.N := natBitEncoding
open FiniteNetworkCyclicSmithDenseSystem
abbrev FiniteNetworkCyclicSmithDenseSystem.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithDenseSystem.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithDenseSystem.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithDenseSystem.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithDenseSystem.Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSmithDenseSystem.DenseRow := prodBitEncoding NL N
abbrev FiniteNetworkCyclicSmithDenseSystem.DenseRows := listBitEncoding DenseRow
noncomputable abbrev DenseSystemEncoding :=
  prodBitEncoding unaryNatBitEncoding DenseRows

/-- The dense form of a cyclic system. -/
def denseCyclicSystem (modulus : ℕ)
    (system : SystemWord) : DenseSystemWord :=
  (system.1, system.2.map (denseCyclicRow modulus system.1))

/-- Standard TM2 for a complete system. Each row frame pays for one
dense-row invocation and the unary dimension pays for its width. -/
noncomputable def denseCyclicSystemProgram
    (modulus : ℕ) :
    Program SystemWord DenseSystemWord
      sizedSystemEncoding DenseSystemEncoding := by
  let count : Program _ ℕ sizedSystemEncoding
      unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows
  let rows : Program _ (List NumericRow) sizedSystemEncoding Rows :=
    projectSecond unaryNatBitEncoding Rows
  let denseRows : Program _ (List (List ℕ × ℕ))
      sizedSystemEncoding DenseRows :=
    (retainedWordRow (denseCyclicRowProgram modulus)).comp
      (count.fanout rows)
  exact count.fanout denseRows

/-- The dense system program converts a sparse system into a dense one. -/
@[simp] theorem denseCyclicSystemProgram_run
    (modulus : ℕ) (system : SystemWord) :
    (denseCyclicSystemProgram modulus).run system =
      denseCyclicSystem modulus system := by
  simp [denseCyclicSystemProgram, denseCyclicSystem]
  rw [retainedWordRow_run]
  simp

/-- The dense form of a system has the same number of rows. -/
@[simp] theorem denseCyclicSystem_rowCount
    (modulus : ℕ) (system : SystemWord) :
    ((denseCyclicSystemProgram modulus).run system).2.length =
      system.2.length := by
  simp [denseCyclicSystem]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
