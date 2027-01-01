module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseColumnSwap

/-!
# Solution transport for a dense cyclic column swap

The physical coefficient swap is paired with the same swap of the
numeric label word. The resulting dot product is unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- At a declared coordinate, the physical word swap is the
transposition on finite positions. -/
theorem swapNatFramedList_coordinate
    (word : List ℕ) (count : ℕ)
    (hwidth : word.length = count)
    (first second index : Fin count) :
    (swapNatFramedList.run
        ((first.val, second.val), word))[index.val]?.getD 0 =
      word[(Equiv.swap first second index).val]?.getD 0 := by
  have hindex : index.val < word.length := by
    rw [hwidth]
    exact index.isLt
  have hfirst : first.val < word.length := by
    rw [hwidth]
    exact first.isLt
  have hsecond : second.val < word.length := by
    rw [hwidth]
    exact second.isLt
  rw [swapNatFramedList_run]
  by_cases hifirst : index = first
  · subst index
    simp [List.getElem?_mapIdx,
      List.getElem?_eq_getElem hfirst,
      List.getElem?_eq_getElem hsecond,
      Equiv.swap_apply_left]
  · by_cases hisecond : index = second
    · subst index
      have hne : second ≠ first := by
        simpa [eq_comm] using hifirst
      have hneVal : second.val ≠ first.val := by
        intro heq
        exact hne (Fin.ext heq)
      simp [List.getElem?_mapIdx,
        List.getElem?_eq_getElem hfirst,
        List.getElem?_eq_getElem hsecond,
        hneVal, Equiv.swap_apply_right]
    · have hfirstVal : index.val ≠ first.val := by
        intro h
        exact hifirst (Fin.ext h)
      have hsecondVal : index.val ≠ second.val := by
        intro h
        exact hisecond (Fin.ext h)
      simp [List.getElem?_mapIdx,
        List.getElem?_eq_getElem hindex,
        Equiv.swap_apply_def, hifirst, hisecond,
        hfirstVal, hsecondVal]

/-- Swapping coefficients and labels by the same finite transposition
leaves the cyclic dot product unchanged. -/
theorem denseCyclicRowValue_swapColumns
    (modulus count : ℕ)
    (first second : Fin count)
    (coefficients labels : List ℕ)
    (hcoefficients : coefficients.length = count)
    (hlabels : labels.length = count) :
    denseCyclicRowValue modulus count
        (swapNatFramedList.run
          ((first.val, second.val), coefficients)) labels =
      denseCyclicRowValue modulus count coefficients
        (swapNatFramedList.run
          ((first.val, second.val), labels)) := by
  let swap : Equiv.Perm (Fin count) :=
    Equiv.swap first second
  unfold denseCyclicRowValue
  simp_rw [swapNatFramedList_coordinate coefficients count
      hcoefficients first second,
    swapNatFramedList_coordinate labels count
      hlabels first second]
  refine Fintype.sum_equiv swap _ _ ?_
  intro index
  simp [swap, Equiv.swap_apply_self]

/-- The source-paid column swap transports numeric solutions through
the same swap of canonical variable labels. -/
theorem denseSwapColumnSystemProgram_solution_iff
    (modulus : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (first second : Fin system.1)
    (labels : List ℕ)
    (hlabels : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < modulus) :
    DenseSystemSolution modulus
        (denseSwapColumnSystemProgram.run
          ((first.val, second.val), system)) labels ↔
      DenseSystemSolution modulus system
        (swapNatFramedList.run
          ((first.val, second.val), labels)) := by
  rw [denseSwapColumnSystemProgram_run]
  have hlabelPerm := swapNatFramedList_perm first.val
    second.val labels
      (by rw [hlabels]; exact first.isLt)
      (by rw [hlabels]; exact second.isLt)
  have hlabelWidth :
      (swapNatFramedList.run
        ((first.val, second.val), labels)).length = system.1 :=
    hlabelPerm.length_eq.trans hlabels
  have hlabelBound :
      ∀ label ∈ swapNatFramedList.run
        ((first.val, second.val), labels), label < modulus := by
    intro label hlabel
    exact hbound label (hlabelPerm.mem_iff.mp hlabel)
  have htransvalid := denseSwapColumnSystem_valid modulus
    first.val second.val system hvalid first.isLt second.isLt
  have hrows :
      (∀ row ∈ (denseSwapColumnSystem
          first.val second.val system).2,
        denseCyclicRowValue modulus system.1 row.1 labels =
          (row.2 : ZMod modulus)) ↔
      (∀ row ∈ system.2,
        denseCyclicRowValue modulus system.1 row.1
          (swapNatFramedList.run
            ((first.val, second.val), labels)) =
          (row.2 : ZMod modulus)) := by
    constructor
    · intro hs row hrow
      have hnew : denseSwapColumnRow first.val second.val row ∈
          (denseSwapColumnSystem first.val second.val system).2 :=
        List.mem_map.mpr ⟨row, hrow, rfl⟩
      have heq := hs _ hnew
      have hwidth := (hvalid.2 row hrow).1
      rw [denseSwapColumnRow] at heq
      rw [denseCyclicRowValue_swapColumns modulus system.1
        first second row.1 labels hwidth hlabels] at heq
      exact heq
    · intro hs changed hchanged
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hchanged
      have heq := hs row hrow
      have hwidth := (hvalid.2 row hrow).1
      change denseCyclicRowValue modulus system.1
          (swapNatFramedList.run
            ((first.val, second.val), row.1)) labels =
            (row.2 : ZMod modulus)
      rw [denseCyclicRowValue_swapColumns modulus system.1
        first second row.1 labels hwidth hlabels]
      exact heq
  constructor
  · rintro ⟨_, _, _, heq⟩
    exact ⟨hvalid, hlabelWidth, hlabelBound, hrows.mp heq⟩
  · rintro ⟨_, _, _, heq⟩
    exact ⟨htransvalid, hlabels, hbound, hrows.mpr heq⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
