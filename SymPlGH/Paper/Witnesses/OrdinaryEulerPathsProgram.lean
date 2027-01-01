module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgramCorrect
public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgramRead

/-!
# The paths through the odd pins in polynomial time

Pinned one-face evaluation of ordinary sheets with all odd moments zero, for the one-face theorem of
Section 48. Mark the
vertices of odd degree (`oddMarks`). The input with paths through the pin
corners (`PinnedFaceInput.pathInput`) is computed in polynomial time from the
input (`fp_pathInput_oddMarks`, and on statement words
`hasPolynomialTimeAlgorithm_pathInput_oddMarks`): the machine reads the plain
data of the input, runs the list program and writes the record of the output.

When the number of pins of odd degree is even, every pin has even degree after
the paths are drawn (`even_degree_pathInput`), and a vertex that is not pinned
keeps its degree (`degree_pathInput_of_not_pinned`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph
open SymPlGH.Bridge

variable {q : ℕ}

/-! ### The machine -/

/-- **The paths through the odd pins in polynomial time**: a polynomial-time
machine reads a pinned plane input and writes the input with paths through the
pin corners, marked at the vertices of odd degree. -/
theorem fp_pathInput_oddMarks :
    FP (pinnedBits q) (pinnedBits q) (fun input : PinnedFaceInput q => input.pathInput
        (oddMarks input)) := by
  have h := ((fp_pathsData (q := q)).comp PathsData.fp_pathRecord).comp writesWord_pinRecord
  refine h.transportOutput fun input => ?_
  change SymPlGH.Bridge.encodeAlphabetWord (pinRecordWord input.pathsData.pathRecord) =
    SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput (input.pathInput (oddMarks input)))
  rw [encodePinnedFaceInput_eq_pinRecordWord, ← input.record_pathInput]
  rfl

/-- **The paths through the odd pins in polynomial time, on statement words.** -/
theorem hasPolynomialTimeAlgorithm_pathInput_oddMarks :
    PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedFaceInput encodePinnedFaceInput
      (fun input : PinnedFaceInput q => input.pathInput (oddMarks input)) := by
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness encodePinnedFaceInput encodePinnedFaceInput_injective⟩
    (fp_pathInput_oddMarks (q := q))
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₁
    ⟨AlphabetDecodeMachine.unbitizeInputWitness encodePinnedFaceInput
        encodePinnedFaceInput_injective⟩

/-! ### Degrees after the paths -/

namespace PinnedFaceInput

variable (input : PinnedFaceInput q)

/-- The degree after the paths: the old degree and one for each end of a new
edge at the vertex. -/
theorem degree_pathInput (marked : Fin input.graph.vertices → Bool) (v : Fin input.graph.vertices) :
    (G (input.pathInput marked)).degree v = (G input).degree v +
      ((input.chordList marked).map fun j =>
        (if input.pinAt j = v then 1 else 0) + (if input.pinAt (j + 1) = v then 1 else 0)).sum := by
  have h₁ := mixedDegree_eq (input.pathInput marked) v
  rw [← h₁, ← mixedDegree_eq, GraphDegreeMachines.degree_sum, GraphDegreeMachines.degree_sum]
  simp only [GraphCode.toPlanarHomMixedCode, pathInput_graph, pathCode, List.map_append,
      List.map_map,
    List.sum_append, Function.comp_def]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp [Fin.ext_iff]

theorem sum_indicator (l : List ℕ) (hl : l.Nodup) (P : ℕ → Prop) [DecidablePred P] (a : ℕ)
    (h : ∀ j ∈ l, P j ↔ j = a) : (l.map fun j => if P j then 1 else 0).sum =
        if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.sum_cons, ih']
    by_cases hb : b = a
    · subst hb
      rw [ite_eq_left ((h b List.mem_cons_self).mpr rfl), ite_eq_right hl.1,
          ite_eq_left List.mem_cons_self]
    · rw [ite_eq_right (fun hp => hb ((h b List.mem_cons_self).mp hp))]
      by_cases ha : a ∈ l
      · rw [ite_eq_left ha, ite_eq_left (List.mem_cons_of_mem _ ha)]
      · rw [ite_eq_right ha, ite_eq_right (by simp [ha, Ne.symm hb])]

theorem pinAt_eq_iff {i j : ℕ} (hi : i < input.sortedPins.length)
    (hj : j < input.sortedPins.length) :
    input.pinAt i = input.pinAt j ↔ i = j := by
  constructor
  · intro h
    unfold pinAt at h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact (List.Nodup.getElem_inj_iff input.sortedPins_nodup).mp h
  · rintro rfl; rfl

/-- **Every pin has even degree after the paths**, when the number of pins of
odd degree is even. -/
theorem even_degree_pathInput
    (heven : ((List.range input.sortedPins.length).filter fun i => oddMarks input
        (input.pinAt i)).length
      % 2 = 0)
    (v : Fin input.graph.vertices) (hv : v ∈ input.pinnedVertices) :
    Even ((G (input.pathInput (oddMarks input))).degree v) := by
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((input.mem_sortedPins v).mpr hv)
  have hpv : input.pinAt j = v := by unfold pinAt; rw [List.getD_eq_getElem _ _ hj, hjv]
  have hlt : ∀ i ∈ input.chordList (oddMarks input), i + 1 < input.sortedPins.length :=
    fun i hi => ((input.mem_chordList _ i).mp hi).1
  have hs₁ := sum_indicator _ (input.chordList_nodup (oddMarks input))
      (fun i => input.pinAt i = v) j
    (fun i hi => by rw [← hpv]; exact input.pinAt_eq_iff (by have := hlt i hi; omega) hj)
  have hs₂ : ((input.chordList (oddMarks input)).map fun i => if input.pinAt (i + 1) =
      v then 1 else 0).sum =
      if 0 < j ∧ j - 1 ∈ input.chordList (oddMarks input) then 1 else 0 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [ite_eq_right (fun h => lt_irrefl 0 h.1)]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rw [ite_eq_right (fun h => by
        rw [← hpv] at h
        have := (input.pinAt_eq_iff (hlt i hi) hj).mp h
        omega)]
    · have := sum_indicator _ (input.chordList_nodup (oddMarks input))
          (fun i => input.pinAt (i + 1) = v)
        (j - 1) (fun i hi => by
          rw [← hpv, input.pinAt_eq_iff (hlt i hi) hj]; omega)
      rw [this]
      by_cases hm : j - 1 ∈ input.chordList (oddMarks input)
      · rw [ite_eq_left hm, ite_eq_left ⟨h0, hm⟩]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.2)]
  have hsplit : ((input.chordList (oddMarks input)).map fun i =>
      (if input.pinAt i = v then 1 else 0) + (if input.pinAt (i + 1) = v then 1 else 0)).sum =
      ((input.chordList (oddMarks input)).map fun i => if input.pinAt i = v then 1 else 0).sum +
        ((input.chordList (oddMarks input)).map fun i => if input.pinAt (i + 1) =
            v then 1 else 0).sum := by
    rw [← List.sum_map_add]
  have hc := input.chordCount_mod_two (oddMarks input) heven j hj
  rw [hpv] at hc
  rw [degree_pathInput, hsplit, hs₁, hs₂, Nat.even_iff]
  have hm : (G input).degree v % 2 = if oddMarks input v then 1 else 0 := by
    unfold oddMarks
    by_cases ho : Odd ((G input).degree v)
    · rw [decide_eq_true ho, ite_eq_left rfl]; exact Nat.odd_iff.mp ho
    · rw [decide_eq_false ho, ite_eq_right Bool.false_ne_true]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
  omega

/-- **A vertex that is not pinned keeps its degree.** -/
theorem degree_pathInput_of_not_pinned (marked : Fin input.graph.vertices → Bool)
    (v : Fin input.graph.vertices) (hv : v ∉ input.pinnedVertices) :
    (G (input.pathInput marked)).degree v = (G input).degree v := by
  rw [degree_pathInput]
  have hne : ∀ i, i < input.sortedPins.length → input.pinAt i ≠ v := fun i hi h =>
    hv (h ▸ input.pinAt_mem hi)
  rw [List.sum_eq_zero fun x hx => ?_, Nat.add_zero]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have := ((input.mem_chordList marked i).mp hi).1
  simp [hne i (by omega), hne (i + 1) this]

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
