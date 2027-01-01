module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityUnchangedRightRotation
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSelectedPorts
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityTerminalCarrier

/-!
# Cyclic order on other variable rows after right EQ₂ deletion

Unit left incidence makes the two selected edge occurrences unique.
Every variable row other than their owners keeps the same cyclic
successor under the canonical survivor edge numbering.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Complete unit incidence makes distinct physical rows edge-disjoint,
including equal labels and zero-port rows. -/
theorem rawRows_disjoint_of_unitIncidence
    {edgeCount : ℕ} (rows : List (Row edgeCount))
    (hcount : ∀ edge : Fin edgeCount, (sidePorts rows).count edge = 1)
    (first second : Fin rows.length) (hne : first ≠ second) :
    List.Disjoint (rows.get first).ports (rows.get second).ports := by
  have hnodup : (sidePorts rows).Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => hcount edge)
  have hpair : (rows.map Row.ports).Pairwise List.Disjoint := by
    have h := (List.nodup_flatten).mp
      (show (rows.map Row.ports).flatten.Nodup by
        simpa [sidePorts, List.flatMap_def] using hnodup)
    exact h.2
  have hfirst : first.val < (rows.map Row.ports).length := by simp
  have hsecond : second.val < (rows.map Row.ports).length := by simp
  by_cases hlt : first.val < second.val
  · have hdis := hpair.rel_get_of_lt
      (a := (⟨first.val, hfirst⟩ : Fin (rows.map Row.ports).length))
      (b := (⟨second.val, hsecond⟩ : Fin (rows.map Row.ports).length))
      (show (⟨first.val, hfirst⟩ : Fin (rows.map Row.ports).length) <
        ⟨second.val, hsecond⟩ by simpa using hlt)
    simpa [List.get_eq_getElem] using hdis
  · have hlt' : second.val < first.val := by
      have hv : first.val ≠ second.val := fun heq => hne (Fin.ext heq)
      omega
    have hdis := hpair.rel_get_of_lt
      (a := (⟨second.val, hsecond⟩ : Fin (rows.map Row.ports).length))
      (b := (⟨first.val, hfirst⟩ : Fin (rows.map Row.ports).length))
      (show (⟨second.val, hsecond⟩ : Fin (rows.map Row.ports).length) <
        ⟨first.val, hfirst⟩ by simpa using hlt')
    simpa [List.get_eq_getElem] using hdis.symm

/-- A row other than the owner of either selected edge contains
neither edge. This also applies when both owners are the same row. -/
theorem rightEqualityOtherLeftRow_noSelected
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (first second other : Fin base.left.length)
    (hotherFirst : other ≠ first) (hotherSecond : other ≠ second)
    (hcount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get first).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get second).ports)
    (edge : Fin base.edgeCount)
    (hedge : edge ∈ (base.left.get other).ports) :
    edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1 := by
  have hdisFirst := rawRows_disjoint_of_unitIncidence base.left
    hcount other first hotherFirst
  have hdisSecond := rawRows_disjoint_of_unitIncidence base.left
    hcount other second hotherSecond
  constructor
  · intro hv
    have heq : edge = rightEqualityFirstEdge base.edgeCount
        blockStart hbinary := Fin.ext hv
    exact (List.disjoint_left.mp hdisFirst) hedge (heq ▸ hfirst)
  · intro hv
    have heq : edge = rightEqualitySecondEdge base.edgeCount
        blockStart hbinary := Fin.ext hv
    exact (List.disjoint_left.mp hdisSecond) hedge (heq ▸ hsecond)

end SymPlGH.Bridge
