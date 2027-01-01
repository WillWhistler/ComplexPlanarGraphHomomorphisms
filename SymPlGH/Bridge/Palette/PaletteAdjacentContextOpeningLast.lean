module

public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpening
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Palette.PaletteJuxtapositionPairing
public import SymPlGH.Core.Finite.FiniteLastPairOpening

/-!
# Physical context opening for an arbitrary final adjacent pair

At width `n+2`, close the last two opposite-shore ports and retain the
first `n` ports. The dual actual context is one free strand followed by
the supplied closing context. This module proves the precise cyclic
word and ambient pairing laws for every `n`, including zero and empty
domains.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval

variable {F : Type} [Field F] {d : ℕ}

/-- The position `n`. -/
def lastPairFirst (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩
/-- The position `n + 1`. -/
def lastPairSecond (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- The two ports of the final adjacent pair are distinct. -/
theorem lastPair_distinct (n : ℕ) :
    lastPairFirst n ≠ lastPairSecond n := by
  intro h
  have hv := congrArg Fin.val h
  simp [lastPairFirst, lastPairSecond] at hv

private theorem lastPair_survivor_val (n : ℕ) (i : Fin n) :
    ((removeTwoEquivOfDistinct
      (lastPairFirst n) (lastPairSecond n)
      (lastPair_distinct n)).symm i).val.val = i.val := by
  have hafter : afterRemovingFirst
      (lastPairFirst n) (lastPairSecond n) (lastPair_distinct n) =
      Fin.last n := by
    apply (finSuccAboveEquiv (lastPairFirst n)).injective
    simp only [afterRemovingFirst, Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [finSuccAboveEquiv_apply]
    apply Fin.ext
    change (lastPairSecond n).val =
      ((lastPairFirst n).succAbove (Fin.last n)).val
    have hle : lastPairFirst n ≤ Fin.castSucc (Fin.last n) := by
      exact le_of_eq (Fin.ext rfl)
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    rfl
  rw [removeTwoEquivOfDistinct_symm_val,
    removeTwoEquiv_symm_val]
  change ((lastPairFirst n).succAbove
    ((afterRemovingFirst (lastPairFirst n) (lastPairSecond n)
      (lastPair_distinct n)).succAbove i)).val = i.val
  rw [hafter, Fin.succAbove_last]
  have hlt : Fin.castSucc (Fin.castSucc i) < lastPairFirst n := by
    exact Fin.lt_def.mpr (by simp [lastPairFirst, i.isLt])
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
  rfl

/-- The final pair deletion leaves the first `n` shore labels in their
original order. -/
theorem deleteBoundaryWord_lastPair
    (n : ℕ) (word : Fin (n + 2) → Bool) (i : Fin n) :
    PaletteFormalBoundary.deleteBoundaryWord word
      (lastPairFirst n) (lastPairSecond n)
      (lastPair_distinct n) i =
    word (Fin.castAdd 2 i) := by
  unfold PaletteFormalBoundary.deleteBoundaryWord
  have hindex :
      ((removeTwoEquivOfDistinct
        (lastPairFirst n) (lastPairSecond n)
        (lastPair_distinct n)).symm i).val =
      Fin.castAdd 2 i :=
    Fin.ext (lastPair_survivor_val n i)
  rw [hindex]

/-- The canonical two-deletion contraction is the elementary
diagonal final-pair tensor operation. -/
theorem contractBoundaryPairTensorLinear_lastPair
    (n : ℕ)
    (value : boundaryTensor (F := F) (d := d) (n + 2)) :
    (contractBoundaryPairTensorLinear (F := F) (d := d)
      (lastPairFirst n) (lastPairSecond n)
      (lastPair_distinct n) value) =
      diagonalFinalPair n value := by
  funext outer
  change (∑ state : Domain d,
    value (extendBoundaryAssignment
      (lastPairFirst n) (lastPairSecond n)
      (outer ∘ removeTwoEquivOfDistinct
        (lastPairFirst n) (lastPairSecond n)
        (lastPair_distinct n)) state)) = _
  unfold diagonalFinalPair
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  funext port
  refine Fin.addCases (fun i => ?_) (fun j => ?_) port
  · have hfirst : Fin.castAdd 2 i ≠ lastPairFirst n := by
      intro h
      have hv := congrArg Fin.val h
      simp [lastPairFirst] at hv
      omega
    have hsecond : Fin.castAdd 2 i ≠ lastPairSecond n := by
      intro h
      have hv := congrArg Fin.val h
      simp [lastPairSecond] at hv
      omega
    let survivor :
        {old : Fin (n + 2) //
          old ≠ lastPairFirst n ∧ old ≠ lastPairSecond n} :=
      ⟨Fin.castAdd 2 i, hfirst, hsecond⟩
    have hsurvivor :
        (removeTwoEquivOfDistinct
          (lastPairFirst n) (lastPairSecond n)
          (lastPair_distinct n)).symm i = survivor := by
      apply Subtype.ext
      apply Fin.ext
      exact lastPair_survivor_val n i
    have hindex :
        removeTwoEquivOfDistinct
          (lastPairFirst n) (lastPairSecond n)
          (lastPair_distinct n) survivor = i := by
      rw [← hsurvivor]
      exact Equiv.apply_symm_apply _ _
    simp [extendBoundaryAssignment, hfirst, hsecond,
      survivor, hindex]
  · fin_cases j
    · have hport : Fin.natAdd n (0 : Fin 2) =
          lastPairFirst n := Fin.ext rfl
      calc
        extendBoundaryAssignment (lastPairFirst n) (lastPairSecond n)
            (outer ∘ removeTwoEquivOfDistinct
              (lastPairFirst n) (lastPairSecond n)
              (lastPair_distinct n)) state (Fin.natAdd n 0) =
          state := by rw [hport]; simp
        _ = Fin.append outer ![state, state] (Fin.natAdd n 0) := by
          change state = Fin.append outer ![state, state]
            (Fin.natAdd (n + 2 - 2) 0)
          simp
    · have hport : Fin.natAdd n (1 : Fin 2) =
          lastPairSecond n := Fin.ext rfl
      calc
        extendBoundaryAssignment (lastPairFirst n) (lastPairSecond n)
            (outer ∘ removeTwoEquivOfDistinct
              (lastPairFirst n) (lastPairSecond n)
              (lastPair_distinct n)) state (Fin.natAdd n 1) =
          state := by rw [hport]; simp
        _ = Fin.append outer ![state, state] (Fin.natAdd n 1) := by
          change state = Fin.append outer ![state, state]
            (Fin.natAdd (n + 2 - 2) 1)
          simp

end SymPlGH.Bridge
