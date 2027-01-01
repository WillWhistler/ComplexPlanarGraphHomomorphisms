module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDartSurvivor
public import SymPlGH.Source.Permutation.PermutationLoopEdgeDeletionPlanarity

/-!
# The repeated-variable EQ₂ edge becomes a loop

For a selected equality row `[v,v]`, the first incidence edge joins
the variable and equality cycles.  Its second incidence edge then has
both darts in the joined cycle.  This is the physical distinction from
the two-nonloop trace used for distinct variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- A surviving edge whose ends lie in the two selected old vertex
cycles becomes a loop after the first nonloop contraction. -/
theorem PermutationSystem.contractNonloopEdge_sameCycle_of_endpointCycles
    {α : Type*} [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) (hd : first ≠ second)
    (hsep : ¬ system.left.SameCycle first second)
    (left right : PairSurvivor first second)
    (hleft : system.left.SameCycle left.val first)
    (hright : system.left.SameCycle right.val second) :
    (system.contractNonloopEdge first second hd).left.SameCycle
      left right := by
  let joined := Equiv.swap (system.left first) (system.left second) *
    system.left
  have hfirstNext : system.left.SameCycle first (system.left first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have hsecondNext : system.left.SameCycle second (system.left second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hsepNext :
      ¬ system.left.SameCycle (system.left first) (system.left second) := by
    intro hsame
    exact hsep (hfirstNext.trans (hsame.trans hsecondNext.symm))
  have hjoin : joined.SameCycle
      (system.left first) (system.left second) :=
    sameCycle_swap_mul_of_not_sameCycle hsepNext
  have hleftJoined : joined.SameCycle left.val (system.left first) :=
    sameCycle_swap_mul_of_sameCycle_of_not_sameCycle hsepNext
      (hleft.trans hfirstNext)
  have hrightJoined : joined.SameCycle right.val (system.left second) :=
    sameCycle_swap_mul_of_sameCycle_of_not_sameCycle hsepNext
      (hright.trans hsecondNext)
  apply (sameCycle_erasePair_iff joined first second hd left right).2
  exact hleftJoined.trans (hjoin.trans hrightJoined.symm)

set_option linter.style.haveILetI false in
/-- One nonloop contraction followed by erasure of a loop remains
planar at the level of finite permutation systems. -/
theorem rightEquality_contractThenEraseLoop_planarEuler
    {α : Type*} [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) (hd : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfixed : ∀ point, system.right point ≠ point)
    (hsep : ¬ system.left.SameCycle first second)
    (far middle : PairSurvivor first second) (hfm : far ≠ middle)
    (hpair₁ : (system.contractNonloopEdge first second hd).right far = middle)
    (hloop : (system.contractNonloopEdge first second hd).left.SameCycle
      far middle)
    (hplane : system.planarEulerMeasure = 0) :
    ((system.contractNonloopEdge first second hd).erasePairedEdge
      far middle hfm).planarEulerMeasure = 0 := by
  letI : LinearOrder α :=
    LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have hcard := card_pairSurvivor_add_two first second hd
  obtain ⟨half, heven⟩ :=
    FinitePairing.even_card_of_involutive_fixedPointFree
      system.right hinvolutive hfixed
  have hedge :
      Fintype.card (PairSurvivor first second) / 2 + 1 =
        Fintype.card α / 2 := by
    omega
  have hfirst :
      (system.contractNonloopEdge first second hd).planarEulerMeasure = 0 := by
    exact (system.contractNonloopEdge_planarEuler_iff
      first second hd hpair hinvolutive hsep
      (Fintype.card α / 2)
      (Fintype.card (PairSurvivor first second) / 2) hedge).2 hplane
  have hinvolutive₁ : Function.Involutive
      (system.contractNonloopEdge first second hd).right :=
    erasePair_paired_involutive system.right first second hd hpair hinvolutive
  have hfixed₁ : ∀ point,
      (system.contractNonloopEdge first second hd).right point ≠ point :=
    erasePair_paired_fixedPointFree system.right first second hd hpair
      hinvolutive hfixed
  exact PermutationSystem.erasePairedLoop_planarEuler
    (system.contractNonloopEdge first second hd) far middle hfm hpair₁
      hinvolutive₁ hfixed₁ hloop hfirst

/-- The two selected physical edges hit the same variable cycle in
the self-equality case and the same right equality cycle in their
original ordered positions. -/
theorem FixedLanguageRawPlanarIncidenceSource.selectedEquality_selfLoopPattern
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (rotation : Equiv.Perm (Dart input.val.2))
    (hrotation : RotationMatches input.val.2 rotation) :
    ∃ e₀ e₁ : Fin input.val.2.edgeCount,
      e₀.val = input.val.1.scopePrefixCount selected ∧
      e₁.val = input.val.1.scopePrefixCount selected + 1 ∧
      e₀ ≠ e₁ ∧
      ¬ rotation.SameCycle (e₀, false) (e₀, true) ∧
      rotation.SameCycle (e₁, false) (e₀, false) ∧
      rotation.SameCycle (e₁, true) (e₀, true) := by
  let raw := input.val.2
  let leftRow : Fin raw.left.length :=
    ⟨vertex.val, by rw [(input.rowCounts P language).1]; exact vertex.isLt⟩
  let eqRow : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  obtain ⟨e₀, he₀, hleft₀⟩ :=
    input.selected_equality_first_left_edge P language selected vertex vertex hscope
  obtain ⟨e₁, he₁, hleft₁⟩ :=
    input.selected_equality_second_left_edge P language selected vertex vertex hscope
  have hdiff : e₀ ≠ e₁ := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hrows :
      (raw.right.get eqRow).ports.map Fin.val =
        [input.val.1.scopePrefixCount selected,
          input.val.1.scopePrefixCount selected + 1] :=
    input.selected_equality_right_ports P language
      selected vertex vertex hscope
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
  have hleft₀get' : (raw.left.get leftRow).ports.get left₀ = e₀ := by
    simpa only [raw, leftRow] using hleft₀get
  have hleft₁get' : (raw.left.get leftRow).ports.get left₁ = e₁ := by
    simpa only [raw, leftRow] using hleft₁get
  have hcounts := input.incidence_counts P language
  refine ⟨e₀, e₁, he₀, he₁, hdiff, ?_, ?_, ?_⟩
  · have h := rawRotation_not_sameCycle_oppositeShores raw rotation
      hrotation hcounts.1 hcounts.2 leftRow eqRow left₀ right₀
    simpa only [hleft₀get', hright₀get] using h
  · have h := rawRotation_sameCycle_leftRow raw rotation
      hrotation hcounts.1 hcounts.2 leftRow left₁ left₀
    simpa only [hleft₁get', hleft₀get'] using h
  · have h := rawRotation_sameCycle_rightRow raw rotation
      hrotation hcounts.1 hcounts.2 eqRow right₁ right₀
    simpa only [hright₁get, hright₀get] using h

/-- After contracting the first incidence of `[v,v]`, the second
physical incidence is a loop, regardless of other loops or repeated
variable occurrences elsewhere in the source code. -/
theorem FixedLanguageRawPlanarIncidenceSource.selectedEquality_secondIsLoop
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (rotation : Equiv.Perm (Dart input.val.2))
    (hrotation : RotationMatches input.val.2 rotation) :
    ∃ (e₀ e₁ : Fin input.val.2.edgeCount)
      (hd : (e₀, false) ≠ (e₀, true))
      (far middle : PairSurvivor (e₀, false) (e₀, true)),
      e₀.val = input.val.1.scopePrefixCount selected ∧
      e₁.val = input.val.1.scopePrefixCount selected + 1 ∧
      far.val = (e₁, false) ∧ middle.val = (e₁, true) ∧
      ¬ rotation.SameCycle (e₀, false) (e₀, true) ∧
      ((rawPermutationSystem input.val.2 rotation).contractNonloopEdge
        (e₀, false) (e₀, true) hd).left.SameCycle
          far middle := by
  obtain ⟨e₀, e₁, he₀, he₁, hdiff, hsep, hleft, hright⟩ :=
    input.selectedEquality_selfLoopPattern P language selected vertex
      hscope rotation hrotation
  have hd : (e₀, false) ≠ (e₀, true) := by simp
  let far : PairSurvivor (e₀, false) (e₀, true) :=
    ⟨(e₁, false), by simp [hdiff.symm], by simp [hdiff.symm]⟩
  let middle : PairSurvivor (e₀, false) (e₀, true) :=
    ⟨(e₁, true), by simp [hdiff.symm], by simp [hdiff.symm]⟩
  refine ⟨e₀, e₁, hd, far, middle, he₀, he₁, rfl, rfl, hsep, ?_⟩
  exact PermutationSystem.contractNonloopEdge_sameCycle_of_endpointCycles
    (rawPermutationSystem input.val.2 rotation)
      (e₀, false) (e₀, true) hd hsep far middle hleft hright

end SymPlGH.Bridge
