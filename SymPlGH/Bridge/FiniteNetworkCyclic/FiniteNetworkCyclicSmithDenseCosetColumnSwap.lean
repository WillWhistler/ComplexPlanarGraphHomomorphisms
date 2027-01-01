module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweepZero
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnForwardWordComparison
public import SymPlGH.Complexity.Structured.FramedListAttachRetained

/-!
# Source-paid column swap of a cyclic coset word

The same two source-encoded indices swap the offset coordinates and
the coordinates of every physically framed generator. The declared
dimension and generator count are copied literally.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseCosetColumnSwap := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseCosetColumnSwap := listBitEncoding N_finiteNetworkCyclicSmithDenseCosetColumnSwap
abbrev FiniteNetworkCyclicSmithDenseCosetColumnSwap.NLL := listBitEncoding NL_finiteNetworkCyclicSmithDenseCosetColumnSwap
open FiniteNetworkCyclicSmithDenseCosetColumnSwap
abbrev FiniteNetworkCyclicSmithDenseCosetColumnSwap.Control := prodBitEncoding N_finiteNetworkCyclicSmithDenseCosetColumnSwap N_finiteNetworkCyclicSmithDenseCosetColumnSwap
noncomputable abbrev Input_finiteNetworkCyclicSmithDenseCosetColumnSwap :=
  prodBitEncoding Control cosetEncoding

/-- Literal coordinate swap in the offset and all generators. -/
noncomputable def swapCosetColumns (first second : ℕ)
    (coset : CosetWord) : CosetWord :=
  (coset.1,
    (swapNatFramedList.run ((first, second), coset.2.1),
      coset.2.2.map fun generator =>
        swapNatFramedList.run ((first, second), generator)))

/-- The retained control is attached to each physical generator
before mapping the checked framed-list swap client. -/
noncomputable def swapCosetColumnsProgram :
    Program ((ℕ × ℕ) × CosetWord) CosetWord
      Input_finiteNetworkCyclicSmithDenseCosetColumnSwap cosetEncoding := by
  let control : Program _ (ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseCosetColumnSwap Control :=
    projectFirst Control cosetEncoding
  let coset : Program _ CosetWord Input_finiteNetworkCyclicSmithDenseCosetColumnSwap cosetEncoding :=
    projectSecond Control cosetEncoding
  let count : Program _ ℕ Input_finiteNetworkCyclicSmithDenseCosetColumnSwap N_finiteNetworkCyclicSmithDenseCosetColumnSwap :=
    (projectFirst N_finiteNetworkCyclicSmithDenseCosetColumnSwap (prodBitEncoding NL_finiteNetworkCyclicSmithDenseCosetColumnSwap NLL)).comp coset
  let body : Program _ (List ℕ × List (List ℕ)) Input_finiteNetworkCyclicSmithDenseCosetColumnSwap
      (prodBitEncoding NL_finiteNetworkCyclicSmithDenseCosetColumnSwap NLL) :=
    (projectSecond N_finiteNetworkCyclicSmithDenseCosetColumnSwap (prodBitEncoding NL_finiteNetworkCyclicSmithDenseCosetColumnSwap NLL)).comp coset
  let offset : Program _ (List ℕ) Input_finiteNetworkCyclicSmithDenseCosetColumnSwap NL_finiteNetworkCyclicSmithDenseCosetColumnSwap :=
    (projectFirst NL_finiteNetworkCyclicSmithDenseCosetColumnSwap NLL).comp body
  let generators : Program _ (List (List ℕ)) Input_finiteNetworkCyclicSmithDenseCosetColumnSwap NLL :=
    (projectSecond NL_finiteNetworkCyclicSmithDenseCosetColumnSwap NLL).comp body
  let changedOffset : Program _ (List ℕ) Input_finiteNetworkCyclicSmithDenseCosetColumnSwap NL_finiteNetworkCyclicSmithDenseCosetColumnSwap :=
    swapNatFramedList.comp (control.fanout offset)
  let attached : Program _ (List (List ℕ × (ℕ × ℕ))) Input_finiteNetworkCyclicSmithDenseCosetColumnSwap
      (listBitEncoding (prodBitEncoding NL_finiteNetworkCyclicSmithDenseCosetColumnSwap Control)) :=
    (attachRetainedToFramedList NL_finiteNetworkCyclicSmithDenseCosetColumnSwap Control).comp
      (generators.fanout control)
  let swapGenerator : Program (List ℕ × (ℕ × ℕ))
      (List ℕ) (prodBitEncoding NL_finiteNetworkCyclicSmithDenseCosetColumnSwap Control) NL_finiteNetworkCyclicSmithDenseCosetColumnSwap :=
    swapNatFramedList.comp (swapProduct NL_finiteNetworkCyclicSmithDenseCosetColumnSwap Control)
  let changedGenerators : Program _ (List (List ℕ)) Input_finiteNetworkCyclicSmithDenseCosetColumnSwap NLL :=
    (mapFramedList swapGenerator).comp attached
  exact count.fanout (changedOffset.fanout changedGenerators)

/-- The coset column swap program swaps two columns of a coset. -/
@[simp] theorem swapCosetColumnsProgram_run
    (first second : ℕ) (coset : CosetWord) :
    swapCosetColumnsProgram.run ((first, second), coset) =
      swapCosetColumns first second coset := by
  simp [swapCosetColumnsProgram, swapCosetColumns]

/-- In-range coordinate swaps retain every coset validity field,
including the canonical residue bounds. -/
theorem swapCosetColumns_valid
    (modulus first second : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (hfirst : first < coset.1)
    (hsecond : second < coset.1) :
    CosetValid modulus (swapCosetColumns first second coset) := by
  have hoffsetPerm := swapNatFramedList_perm first second coset.2.1
    (by rw [hvalid.2.1]; exact hfirst)
    (by rw [hvalid.2.1]; exact hsecond)
  refine ⟨hvalid.1, ?_, ?_, ?_, ?_⟩
  · exact hoffsetPerm.length_eq.trans hvalid.2.1
  · intro value hvalue
    exact hvalid.2.2.1 value (hoffsetPerm.mem_iff.mp hvalue)
  · simpa [swapCosetColumns] using hvalid.2.2.2.1
  · intro generator hgenerator
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hgenerator
    have holdValid := hvalid.2.2.2.2 old hold
    have hperm := swapNatFramedList_perm first second old
      (by rw [holdValid.1]; exact hfirst)
      (by rw [holdValid.1]; exact hsecond)
    exact ⟨hperm.length_eq.trans holdValid.1,
      fun value hvalue =>
        holdValid.2 value (hperm.mem_iff.mp hvalue)⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
