module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSelectedPorts
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeContractionCycle
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeContractionStep

/-!
# Rotation cycles at a physical right equality row

The two consecutive right-major edges of EQ₂ join three different
physical vertex cycles when their named variables are distinct.  The
first contraction leaves the second edge non-loop.  This supplies the
actual source-side steps for the planar equality-fusion trace.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

/-- The official raw incidence code, viewed as the finite contraction
state used by the general planar Euler trace. -/
noncomputable def rawEqualityContractionState
    (code : RawCode) (rotation : Equiv.Perm (Dart code)) :
    FiniteContractionState where
  carrier := Dart code
  finite := inferInstance
  decEq := inferInstance
  system := rawPermutationSystem code rotation
  edgeCount := code.edgeCount

/-- Two ports on one left row lie in one rotation cycle. -/
theorem rawRotation_sameCycle_leftRow
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.left.length)
    (p q : Fin (code.left.get i).ports.length) :
    rotation.SameCycle
      ((code.left.get i).ports.get p, false)
      ((code.left.get i).ports.get q, false) := by
  let family := fun i : Fin code.left.length =>
    finRotate (code.left.get i).ports.length
  have hlocal : (rotateRowPorts code.left).SameCycle
      (⟨i, p⟩ : RowPort code.left) ⟨i, q⟩ :=
    sameCycle_sigmaCongrRight_of_sameFiber family i p q
      (finRotate_sameCycle p q)
  have hsum := (sameCycle_sumCongr_inl
    (rotateRowPorts code.left) (rotateRowPorts code.right)
    (⟨i, p⟩ : RowPort code.left) ⟨i, q⟩).2 hlocal
  have htransport := (sameCycle_congr
    (portsDartEquiv code hleft hright)
    (portsDartEquiv_intertwines code rotation hrotation hleft hright)
    (Sum.inl (⟨i, p⟩ : RowPort code.left))
    (Sum.inl (⟨i, q⟩ : RowPort code.left))).1 hsum
  simpa only [portsDartEquiv_inl, edgeAt] using htransport

/-- Two ports on the selected right equality row share its rotation
cycle, including when the two scope variables happen to agree. -/
theorem rawRotation_sameCycle_rightRow
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.right.length)
    (p q : Fin (code.right.get i).ports.length) :
    rotation.SameCycle
      ((code.right.get i).ports.get p, true)
      ((code.right.get i).ports.get q, true) := by
  let family := fun i : Fin code.right.length =>
    finRotate (code.right.get i).ports.length
  have hlocal : (rotateRowPorts code.right).SameCycle
      (⟨i, p⟩ : RowPort code.right) ⟨i, q⟩ :=
    sameCycle_sigmaCongrRight_of_sameFiber family i p q
      (finRotate_sameCycle p q)
  have hsum := (sameCycle_sumCongr_inr
    (rotateRowPorts code.left) (rotateRowPorts code.right)
    (⟨i, p⟩ : RowPort code.right) ⟨i, q⟩).2 hlocal
  have htransport := (sameCycle_congr
    (portsDartEquiv code hleft hright)
    (portsDartEquiv_intertwines code rotation hrotation hleft hright)
    (Sum.inr (⟨i, p⟩ : RowPort code.right))
    (Sum.inr (⟨i, q⟩ : RowPort code.right))).1 hsum
  simpa only [portsDartEquiv_inr, edgeAt] using htransport

/-- A matching rotation cannot put ports from different left rows
in the same vertex cycle. -/
theorem rawRotation_not_sameCycle_distinctLeftRows
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i j : Fin code.left.length) (hij : i ≠ j)
    (p : Fin (code.left.get i).ports.length)
    (q : Fin (code.left.get j).ports.length) :
    ¬ rotation.SameCycle
      ((code.left.get i).ports.get p, false)
      ((code.left.get j).ports.get q, false) := by
  intro hcycle
  have htransport := (sameCycle_congr
    (portsDartEquiv code hleft hright)
    (portsDartEquiv_intertwines code rotation hrotation hleft hright)
    (Sum.inl (⟨i, p⟩ : RowPort code.left))
    (Sum.inl (⟨j, q⟩ : RowPort code.left))).2
      (by simpa only [portsDartEquiv_inl, edgeAt] using hcycle)
  have hlocal := (sameCycle_sumCongr_inl
    (rotateRowPorts code.left) (rotateRowPorts code.right)
    (⟨i, p⟩ : RowPort code.left) ⟨j, q⟩).1 htransport
  exact hij (sigmaCongrRight_fst_eq_of_sameCycle
    (fun index => finRotate (code.left.get index).ports.length)
    ⟨i, p⟩ ⟨j, q⟩ hlocal)

/-- Left and right darts always belong to different vertex-rotation
cycles, independent of loops in the underlying variable graph. -/
theorem rawRotation_not_sameCycle_oppositeShores
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.left.length) (j : Fin code.right.length)
    (p : Fin (code.left.get i).ports.length)
    (q : Fin (code.right.get j).ports.length) :
    ¬ rotation.SameCycle
      ((code.left.get i).ports.get p, false)
      ((code.right.get j).ports.get q, true) := by
  intro hcycle
  have htransport := (sameCycle_congr
    (portsDartEquiv code hleft hright)
    (portsDartEquiv_intertwines code rotation hrotation hleft hright)
    (Sum.inl (⟨i, p⟩ : RowPort code.left))
    (Sum.inr (⟨j, q⟩ : RowPort code.right))).2
      (by simpa only [portsDartEquiv_inl, portsDartEquiv_inr,
        edgeAt] using hcycle)
  exact not_sameCycle_sumCongr_inl_inr
    (rotateRowPorts code.left) (rotateRowPorts code.right)
      ⟨i, p⟩ ⟨j, q⟩ htransport

/-- The actual selected EQ₂ row supplies the three-cycle incidence
pattern used by two successive non-loop contractions. -/
theorem FixedLanguageRawPlanarIncidenceSource.selected_equality_cycle_pattern
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hne : first ≠ second)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val])
    (rotation : Equiv.Perm (Dart input.val.2))
    (hrotation : RotationMatches input.val.2 rotation) :
    ∃ (e₀ e₁ : Fin input.val.2.edgeCount),
      e₀.val = input.val.1.scopePrefixCount selected ∧
      e₁.val = input.val.1.scopePrefixCount selected + 1 ∧
      e₀ ≠ e₁ ∧
      ¬ rotation.SameCycle (e₀, false) (e₀, true) ∧
      rotation.SameCycle (e₁, true) (e₀, true) ∧
      ¬ rotation.SameCycle (e₁, false) (e₀, false) ∧
      ¬ rotation.SameCycle (e₁, false) (e₀, true) := by
  let raw := input.val.2
  let firstRow : Fin raw.left.length :=
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
  let secondRow : Fin raw.left.length :=
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩
  let eqRow : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  obtain ⟨e₀, he₀, hleft₀⟩ :=
    input.selected_equality_first_left_edge P language selected first second hscope
  obtain ⟨e₁, he₁, hleft₁⟩ :=
    input.selected_equality_second_left_edge P language selected first second hscope
  have hdiff : e₀ ≠ e₁ := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hrows :
      (raw.right.get eqRow).ports.map Fin.val =
        [input.val.1.scopePrefixCount selected,
          input.val.1.scopePrefixCount selected + 1] :=
    input.selected_equality_right_ports P language selected first second hscope
  have hright₀ : e₀ ∈ (raw.right.get eqRow).ports := by
    have hv : e₀.val ∈ (raw.right.get eqRow).ports.map Fin.val := by
      rw [hrows, he₀]
      simp
    obtain ⟨edge, hmem, hedge⟩ := List.mem_map.mp hv
    have : edge = e₀ := Fin.ext hedge
    simpa only [this] using hmem
  have hright₁ : e₁ ∈ (raw.right.get eqRow).ports := by
    have hv : e₁.val ∈ (raw.right.get eqRow).ports.map Fin.val := by
      rw [hrows, he₁]
      simp
    obtain ⟨edge, hmem, hedge⟩ := List.mem_map.mp hv
    have : edge = e₁ := Fin.ext hedge
    simpa only [this] using hmem
  obtain ⟨left₀, hleft₀get⟩ := List.mem_iff_get.mp hleft₀
  obtain ⟨left₁, hleft₁get⟩ := List.mem_iff_get.mp hleft₁
  obtain ⟨right₀, hright₀get⟩ := List.mem_iff_get.mp hright₀
  obtain ⟨right₁, hright₁get⟩ := List.mem_iff_get.mp hright₁
  have hleft₀get' : (raw.left.get firstRow).ports.get left₀ = e₀ := by
    simpa only [raw, firstRow] using hleft₀get
  have hleft₁get' : (raw.left.get secondRow).ports.get left₁ = e₁ := by
    simpa only [raw, secondRow] using hleft₁get
  have hcounts := input.incidence_counts P language
  have hrowsNe : firstRow ≠ secondRow := by
    intro h
    apply hne
    apply Fin.ext
    simpa only [firstRow, secondRow] using congrArg Fin.val h
  refine ⟨e₀, e₁, he₀, he₁, hdiff, ?_, ?_, ?_, ?_⟩
  · have h := rawRotation_not_sameCycle_oppositeShores raw rotation
      hrotation hcounts.1 hcounts.2 firstRow eqRow left₀ right₀
    simpa only [hleft₀get', hright₀get] using h
  · have h := rawRotation_sameCycle_rightRow raw rotation
      hrotation hcounts.1 hcounts.2 eqRow right₁ right₀
    simpa only [hright₁get, hright₀get] using h
  · have h := rawRotation_not_sameCycle_distinctLeftRows raw rotation
      hrotation hcounts.1 hcounts.2 secondRow firstRow
      hrowsNe.symm left₁ left₀
    simpa only [hleft₁get', hleft₀get'] using h
  · have h := rawRotation_not_sameCycle_oppositeShores raw rotation
      hrotation hcounts.1 hcounts.2 secondRow eqRow left₁ right₀
    simpa only [hleft₁get', hright₀get] using h

/-- In the distinct-variable case, both physical EQ₂ incidence
edges contract without forming a loop.  The terminal survivor system
has exactly two fewer edges; its identification with the printed
variable-fusion `RawCode` is a separate row-splice equation. -/
theorem FixedLanguageRawPlanarIncidenceSource.selectedEquality_twoContractions
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hne : first ≠ second)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val])
    (rotation : Equiv.Perm (Dart input.val.2))
    (hrotation : RotationMatches input.val.2 rotation) :
    ∃ (e₀ e₁ : Fin input.val.2.edgeCount)
      (hd : (e₀, false) ≠ (e₀, true))
      (middle far : PairSurvivor (e₀, false) (e₀, true))
      (hmf : middle ≠ far),
      e₀.val = input.val.1.scopePrefixCount selected ∧
      e₁.val = input.val.1.scopePrefixCount selected + 1 ∧
      middle.val = (e₁, true) ∧ far.val = (e₁, false) ∧
      (rawEqualityContractionState input.val.2 rotation).ContractsTo
        ((rawEqualityContractionState input.val.2 rotation).contractNonloopEdgeState
          (e₀, false) (e₀, true) hd) ∧
      ((rawEqualityContractionState input.val.2 rotation).contractNonloopEdgeState
          (e₀, false) (e₀, true) hd).ContractsTo
        (((rawEqualityContractionState input.val.2 rotation).contractNonloopEdgeState
          (e₀, false) (e₀, true) hd).contractNonloopEdgeState middle far hmf) := by
  obtain ⟨e₀, e₁, he₀, he₁, hdiff, hfirst, hmiddle,
    hfarFirst, hfarSecond⟩ :=
    input.selected_equality_cycle_pattern P language selected first second
      hne hscope rotation hrotation
  have hd : (e₀, false) ≠ (e₀, true) := by simp
  let middle : PairSurvivor (e₀, false) (e₀, true) :=
    ⟨(e₁, true), by simp [hdiff.symm], by simp [hdiff.symm]⟩
  let far : PairSurvivor (e₀, false) (e₀, true) :=
    ⟨(e₁, false), by simp [hdiff.symm], by simp [hdiff.symm]⟩
  have hmf : middle ≠ far := by
    intro h
    have hv := congrArg (fun p : PairSurvivor (e₀, false) (e₀, true) =>
      p.val.2) h
    cases hv
  let before := rawEqualityContractionState input.val.2 rotation
  let after₀ := before.contractNonloopEdgeState
    (e₀, false) (e₀, true) hd
  let _ := before.finite
  let _ := before.decEq
  have hinvolutive : Function.Involutive before.system.right := by
    intro ⟨edge, bit⟩
    cases bit <;> rfl
  have hpositive : 0 < before.edgeCount := by
    change 0 < input.val.2.edgeCount
    exact Nat.zero_lt_of_lt e₀.isLt
  have hstep₀ : before.ContractsTo after₀ := by
    apply before.contractsTo_contractNonloopEdgeState
      (e₀, false) (e₀, true) hd
    · rfl
    · exact hinvolutive
    · exact hfirst
    · exact hpositive
  let _ := after₀.finite
  let _ := after₀.decEq
  have hpair₁ : after₀.system.right middle = far := by
    apply Subtype.ext
    change (erasePair before.system.right (e₀, false) (e₀, true)
      hd middle).val = far.val
    rw [erasePair_paired_apply_val before.system.right
      (e₀, false) (e₀, true) hd rfl hinvolutive middle]
    rfl
  have hinvolutive₁ : Function.Involutive after₀.system.right := by
    change Function.Involutive
      (erasePair before.system.right (e₀, false) (e₀, true) hd)
    exact erasePair_paired_involutive before.system.right
      (e₀, false) (e₀, true) hd rfl hinvolutive
  have hseparate₁ : ¬ after₀.system.left.SameCycle middle far := by
    apply before.system.contractNonloopEdge_not_sameCycle_of_selectedThirdCycle
      (e₀, false) (e₀, true) hd hfirst middle far
    · exact Or.inr hmiddle
    · exact hfarFirst
    · exact hfarSecond
  have hpositive₁ : 0 < after₀.edgeCount := by
    change 0 < input.val.2.edgeCount - 1
    have he₁bound := e₁.isLt
    omega
  have hstep₁ : after₀.ContractsTo
      (after₀.contractNonloopEdgeState middle far hmf) := by
    apply after₀.contractsTo_contractNonloopEdgeState
      middle far hmf hpair₁ hinvolutive₁ hseparate₁ hpositive₁
  exact ⟨e₀, e₁, hd, middle, far, hmf,
    he₀, he₁, rfl, rfl, hstep₀, hstep₁⟩

end SymPlGH.Bridge
