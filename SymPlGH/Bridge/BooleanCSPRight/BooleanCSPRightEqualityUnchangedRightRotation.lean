module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySurvivorArity

/-!
# Cyclic order on unchanged right rows after EQ₂ deletion

The selected binary equality row alone owns its two consecutive physical
edge IDs. Every other right row therefore keeps its complete cyclic port
order under the survivor renaming, including nullary rows and repeated
signature labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A right row other than the selected one contains neither deleted edge. -/
theorem rightEqualityOtherRightRow_noSelected
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected other : Fin base.right.length)
    (hne : other ≠ selected)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (hports : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (edge : Fin base.edgeCount)
    (hedge : edge ∈ (base.right.get other).ports) :
    edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1 := by
  have hdis := rawRightRows_disjoint_of_rightMajor base
    hword other selected hne
  have hfirst : (⟨blockStart, by omega⟩ : Fin base.edgeCount) ∈
      (base.right.get selected).ports := by
    have hval : blockStart ∈
        (base.right.get selected).ports.map Fin.val := by
      rw [hports]
      simp
    obtain ⟨found, hmem, hv⟩ := List.mem_map.mp hval
    have heq : found = ⟨blockStart, by omega⟩ := Fin.ext hv
    simpa only [heq] using hmem
  have hsecond : (⟨blockStart + 1, hbinary⟩ : Fin base.edgeCount) ∈
      (base.right.get selected).ports := by
    have hval : blockStart + 1 ∈
        (base.right.get selected).ports.map Fin.val := by
      rw [hports]
      simp
    obtain ⟨found, hmem, hv⟩ := List.mem_map.mp hval
    have heq : found = ⟨blockStart + 1, hbinary⟩ := Fin.ext hv
    simpa only [heq] using hmem
  constructor
  · intro hv
    have heq : edge = ⟨blockStart, by omega⟩ := Fin.ext hv
    exact (List.disjoint_left.mp hdis) hedge (heq ▸ hfirst)
  · intro hv
    have heq : edge = ⟨blockStart + 1, hbinary⟩ := Fin.ext hv
    exact (List.disjoint_left.mp hdis) hedge (heq ▸ hsecond)

/-- Filtering a row with no selected edge simply shifts each edge ID,
with every original local port position preserved. -/
theorem rightEqualitySurvivingPorts_val_of_noSelected
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount))
    (hports : ∀ edge ∈ ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1) :
    (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports).map
        Fin.val =
      ports.map (fun edge =>
        if edge.val < blockStart then edge.val else edge.val - 2) := by
  induction ports with
  | nil => rfl
  | cons edge rest ih =>
      have hedge := hports edge (by simp)
      have hrest : ∀ e ∈ rest,
          e.val ≠ blockStart ∧ e.val ≠ blockStart + 1 := by
        intro e he
        exact hports e (by simp [he])
      have hhead : rightEqualitySurvivingPort edgeCount blockStart
          hbinary edge =
          some (rightEqualityNewEdge edgeCount blockStart hbinary
            ⟨edge, hedge⟩) := by
        simp [rightEqualitySurvivingPort, hedge]
      simp only [rightEqualitySurvivingPorts, List.filterMap_cons,
        hhead, List.map_cons]
      have htail :
          List.map Fin.val
              (List.filterMap
                (rightEqualitySurvivingPort edgeCount blockStart hbinary) rest) =
            rest.map (fun e =>
              if e.val < blockStart then e.val else e.val - 2) := by
        exact ih hrest
      rw [htail]
      simp [rightEqualityNewEdge]

end SymPlGH.Bridge
