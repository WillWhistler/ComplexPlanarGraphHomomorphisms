module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseCosetColumnSwap

/-!
# Membership under the source-paid coset coordinate swap

The offset and every generator use the same finite transposition as
the dense matrix columns. A new-coordinate label word belongs to the
swapped coset exactly when its swapped word belongs to the old coset.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured

/-- The framed swap acts on a canonical cyclic vector by the finite
coordinate transposition. -/
theorem wordVector_swapNatFramedList
    (modulus count : ℕ) (word : List ℕ)
    (hwidth : word.length = count)
    (first second : Fin count) :
    wordVector modulus count
      (swapNatFramedList.run
        ((first.val, second.val), word)) =
      fun index => wordVector modulus count word
        (Equiv.swap first second index) := by
  funext index
  simpa [wordVector] using congrArg
    (fun value : ℕ => (value : ZMod modulus))
      (swapNatFramedList_coordinate word count hwidth
        first second index)

/-- Swapping a valid printed coset applies the same finite
transposition to its complete affine generator vector. -/
theorem ringCosetVector_swapCosetColumns
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (first second : Fin coset.1)
    (coefficients : List ℕ) :
    ringCosetVector modulus
      (swapCosetColumns first.val second.val coset)
        coefficients =
      fun index => ringCosetVector modulus coset coefficients
        (Equiv.swap first second index) := by
  funext index
  rw [ringCosetVector_apply, ringCosetVector_apply]
  simp only [ringCosetCoordinate, swapCosetColumns,
    List.length_map]
  have hoffset := swapNatFramedList_coordinate coset.2.1
    coset.1 hvalid.2.1 first second index
  rw [hoffset]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro generator hgenerator
  have hindex : generator < coset.2.2.length :=
    List.mem_range.mp hgenerator
  have hgenValid := hvalid.2.2.2.2 coset.2.2[generator]
    (List.getElem_mem hindex)
  have hcoordinate := swapNatFramedList_coordinate
    coset.2.2[generator] coset.1 hgenValid.1
      first second index
  simp only [List.getElem?_map, List.getElem?_eq_getElem hindex,
    Option.map_some, Option.getD_some]
  simpa using congrArg
    (fun value : ℕ =>
      ((coefficients[generator]?.getD 0 : ℕ) : ZMod modulus) *
        (value : ZMod modulus)) hcoordinate

/-- The printed coset swap and label swap represent the same
transposition of every affine coset vector. -/
theorem swapCosetColumns_contains_iff
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (first second : Fin coset.1)
    (labels : List ℕ) :
    CosetContains modulus
        (swapCosetColumns first.val second.val coset) labels ↔
      CosetContains modulus coset
        (swapNatFramedList.run
          ((first.val, second.val), labels)) := by
  let swapped := swapNatFramedList.run
    ((first.val, second.val), labels)
  have hlength : swapped.length = labels.length := by
    simp [swapped, swapNatFramedList_run]
  have hcosetCount :
      (swapCosetColumns first.val second.val coset).1 =
        coset.1 := rfl
  have hgenCount :
      (swapCosetColumns first.val second.val coset).2.2.length =
        coset.2.2.length := by simp [swapCosetColumns]
  have hnewValid := swapCosetColumns_valid modulus first.val
    second.val coset hvalid first.isLt second.isLt
  rw [cosetContains_iff_vector, cosetContains_iff_vector]
  constructor
  · rintro ⟨_, hlabels, hbound, coefficients,
      hcoeffLength, hcoeffBound, hvector⟩
    have hperm := swapNatFramedList_perm first.val second.val labels
      (by rw [hlabels]; exact first.isLt)
      (by rw [hlabels]; exact second.isLt)
    have hswapLength : swapped.length = coset.1 := by
      rw [hlength]
      exact hcosetCount ▸ hlabels
    have hswapBound : ∀ value ∈ swapped, value < modulus := by
      intro value hvalue
      exact hbound value (hperm.mem_iff.mp hvalue)
    refine ⟨hvalid, hswapLength, hswapBound,
      coefficients, ?_, hcoeffBound, ?_⟩
    · simpa [hgenCount] using hcoeffLength
    · funext index
      have hword := congrFun
        (wordVector_swapNatFramedList modulus coset.1 labels
          (hcosetCount ▸ hlabels) first second) index
      have hring := congrFun
        (ringCosetVector_swapCosetColumns modulus coset
          hvalid first second coefficients)
            (Equiv.swap first second index)
      have hnew := congrFun hvector
        (Equiv.swap first second index)
      simpa [swapped, Equiv.swap_apply_self] using
        hword.trans (hnew.trans hring)
  · rintro ⟨_, hswapped, hbound, coefficients,
      hcoeffLength, hcoeffBound, hvector⟩
    have hlabels : labels.length = coset.1 := by
      rw [← hlength]
      exact hswapped
    have hperm := swapNatFramedList_perm first.val second.val labels
      (by rw [hlabels]; exact first.isLt)
      (by rw [hlabels]; exact second.isLt)
    have hlabelBound : ∀ value ∈ labels, value < modulus := by
      intro value hvalue
      exact hbound value (hperm.mem_iff.mpr hvalue)
    refine ⟨hnewValid, ?_, hlabelBound,
      coefficients, ?_, hcoeffBound, ?_⟩
    · rw [hcosetCount]
      exact hlabels
    · simpa [hgenCount] using hcoeffLength
    · funext index
      have hword := congrFun
        (wordVector_swapNatFramedList modulus coset.1 labels
          hlabels first second)
            (Equiv.swap first second index)
      have hring := congrFun
        (ringCosetVector_swapCosetColumns modulus coset
          hvalid first second coefficients) index
      have hold := congrFun hvector
        (Equiv.swap first second index)
      have hdouble : (Equiv.swap first second)
          ((Equiv.swap first second) index) = index :=
        Equiv.swap_apply_self first second index
      rw [hdouble] at hword
      change wordVector modulus coset.1 labels index = _
      exact hword.symm.trans (hold.trans hring.symm)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
