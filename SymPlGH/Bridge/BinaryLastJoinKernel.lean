module

public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Diagram.Glue
public import SymPlGH.Encoding.FinRemoval

/-!
# Pure adjacent binary join kernel

The final port of an `n+2`-port tensor is joined to the first port of
an appended binary tensor. The finite-index argument identifies the
surviving boundary assignment with the original prefix and the
second binary port. This lemma has no palette or graded dependency.
-/

@[expose] public section

namespace SymPlGH.Bridge.BinaryLastJoin

open SymPlGH.Diagram
open SymPlGH.Diagram.HalfEdge

variable {d : ℕ}

theorem first_ne_second (n : ℕ) :
    (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2)) ≠
      (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

private theorem extended_assignment
    (n : ℕ) (assignment : Fin (n + 1) → Fin d)
    (surviving : Fin d) (contracted : Fin d) :
    extendBoundaryAssignment
      (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2))
      (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2))
      ((Fin.snoc assignment surviving) ∘
        Fin.cast
          (by omega : (((n + 2) + 2) - 2 = n + 2)) ∘
        SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2))
          (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2))
          (first_ne_second n))
      contracted =
        Fin.snoc (Fin.snoc (Fin.snoc assignment contracted)
          contracted) surviving := by
  classical
  let first : Fin ((n + 2) + 2) := ⟨n + 1, by omega⟩
  let second : Fin ((n + 2) + 2) := ⟨n + 2, by omega⟩
  let removal := SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
    first second (first_ne_second n)
  funext j
  by_cases hfirst : j = first
  · subst j
    simp [first, Fin.snoc, extendBoundaryAssignment]
  by_cases hsecond : j = second
  · subst j
    simp [second, first, hfirst, Fin.snoc, extendBoundaryAssignment]
  have hsurvive := extendBoundaryAssignment_surviving
    (domainCardinality := d) first second
    ((Fin.snoc assignment surviving) ∘
      Fin.cast
        (by omega : (((n + 2) + 2) - 2 = n + 2)) ∘ removal)
    contracted ⟨j, hfirst, hsecond⟩
  rw [hsurvive]
  have hjval := j.isLt
  have hfirstVal : j.val ≠ n + 1 := by
    intro h
    exact hfirst (Fin.ext (by simpa [first] using h))
  have hsecondVal : j.val ≠ n + 2 := by
    intro h
    exact hsecond (Fin.ext (by simpa [second] using h))
  have hcompress :=
    SymPlGH.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val
      first second (first_ne_second n) ⟨j, hfirst, hsecond⟩
  simp only [Function.comp_apply]
  by_cases hlast : j.val = n + 3
  · have hj : j = Fin.last (n + 2 + 1) := Fin.ext (by simpa using hlast)
    subst j
    have hcompressed :
        (Fin.cast
          (by omega : (((n + 2) + 2) - 2 = n + 2))
          (removal ⟨Fin.last (n + 2 + 1), hfirst, hsecond⟩)) =
            Fin.last (n + 1) := by
      apply Fin.ext
      change (removal ⟨Fin.last (n + 2 + 1), hfirst, hsecond⟩).val = n + 1
      rw [SymPlGH.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
      simp [SymPlGH.Encoding.IndexRemoval.compressTwo,
        SymPlGH.Encoding.IndexRemoval.removedBelow, first, second]
    rw [hcompressed]
    simp
  · have hprefix : j.val < n + 1 := by omega
    let old : Fin (n + 1) := ⟨j.val, hprefix⟩
    have hj : j = Fin.castAdd 3 old := Fin.ext rfl
    have hcompressed :
        (Fin.cast
          (by omega : (((n + 2) + 2) - 2 = n + 2))
          (removal ⟨j, hfirst, hsecond⟩)) =
            Fin.castSucc old := by
      apply Fin.ext
      change (removal ⟨j, hfirst, hsecond⟩).val = old.val
      rw [SymPlGH.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
      simp [SymPlGH.Encoding.IndexRemoval.compressTwo,
        SymPlGH.Encoding.IndexRemoval.removedBelow,
        old, first, second, Nat.not_lt.mpr (by omega : j.val ≤ n + 1),
        Nat.not_lt.mpr (by omega : j.val ≤ n + 2)]
    rw [hcompressed, hj]
    have hcast : (Fin.castAdd 3 old : Fin ((n + 2) + 2)) =
        Fin.castSucc (Fin.castSucc (Fin.castSucc old)) := Fin.ext rfl
    rw [hcast]
    simp

/-- Joining the last port of a host tensor to the first port of a binary tensor contracts the
    shared index, leaving the binary tensor's second port in its place. -/
theorem kernel {L : Type} [Field L] {n : ℕ}
    (hostValue : (Fin (n + 2) → Fin d) → L)
    (epsilonValue : (Fin 2 → Fin d) → L)
    (assignment : Fin (n + 1) → Fin d) (surviving : Fin d) :
    contractBoundaryPair
      (juxtaposeBoundaryTensor (n + 2) 2 hostValue epsilonValue)
      (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2))
      (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2))
      (((Fin.snoc assignment surviving) ∘
        Fin.cast (by omega : (((n + 2) + 2) - 2 = n + 2))) ∘
        SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          (⟨n + 1, by omega⟩ : Fin ((n + 2) + 2))
          (⟨n + 2, by omega⟩ : Fin ((n + 2) + 2))
          (first_ne_second n)) =
      ∑ contracted : Fin d,
        hostValue (Fin.snoc assignment contracted) *
          epsilonValue ![contracted, surviving] := by
  classical
  unfold contractBoundaryPair juxtaposeBoundaryTensor
  apply Finset.sum_congr rfl
  intro contracted _
  simp only [Function.comp_assoc]
  rw [extended_assignment]
  have hhostfn :
      (Fin.snoc (Fin.snoc (Fin.snoc assignment contracted) contracted)
        surviving) ∘ Fin.castAdd 2 =
          Fin.snoc assignment contracted := by
    funext i
    simp only [Function.comp_apply]
    cases i using Fin.lastCases with
    | last =>
      have hi :
          (Fin.castAdd 2 (Fin.last (n + 1)) : Fin ((n + 2) + 2)) =
            Fin.castSucc (Fin.castSucc (Fin.last (n + 1))) := Fin.ext rfl
      rw [hi]
      simp
    | cast i =>
      have hi : (Fin.castAdd 2 (Fin.castSucc i) : Fin ((n + 2) + 2)) =
          Fin.castSucc (Fin.castSucc (Fin.castSucc i)) := Fin.ext rfl
      rw [hi]
      simp
  have hepsfn :
      (Fin.snoc (Fin.snoc (Fin.snoc assignment contracted) contracted)
        surviving) ∘ Fin.natAdd (n + 2) =
          ![contracted, surviving] := by
    funext i
    simp only [Function.comp_apply]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp [Fin.snoc, Fin.natAdd]
    · simp [Fin.snoc, Fin.natAdd]
  rw [hhostfn, hepsfn]


end SymPlGH.Bridge.BinaryLastJoin
