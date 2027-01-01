module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityTerminalUntouchedSuccessor
/-!
# Exact unchanged-port transport under EQ₂ edge numbering

For any row avoiding the selected edge pair, filtering preserves every
local port position. This identifies the printed edge at that position
with the original edge's canonical survivor number.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The printed port in an unaffected row is the exact survivor-edge
image of the original port at the same local index. -/
theorem rightEqualitySurvivingRow_port_of_noSelected
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (row : Row edgeCount)
    (hports : ∀ edge ∈ row.ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1)
    (port : Fin row.ports.length)
    (hlen : (rightEqualitySurvivingRow edgeCount blockStart hbinary row).ports.length =
      row.ports.length) :
    let old := row.ports.get port
    let new := rightEqualitySurvivingRow edgeCount blockStart hbinary row
    new.ports.get (Fin.cast hlen.symm port) =
      rightEqualityNewEdge edgeCount blockStart hbinary
        ⟨old, hports old (List.get_mem row.ports port)⟩ := by
  dsimp
  let old := row.ports.get port
  let new := rightEqualitySurvivingRow edgeCount blockStart hbinary row
  have hword := rightEqualitySurvivingPorts_val_of_noSelected
    edgeCount blockStart hbinary row.ports hports
  have hlookup := congrArg (fun xs : List ℕ => xs[port.val]?) hword
  simp only [List.getElem?_map] at hlookup
  have hnewBound : port.val < new.ports.length := by
    rw [hlen]
    exact port.isLt
  change Option.map Fin.val new.ports[port.val]? =
    Option.map (fun edge : Fin edgeCount =>
      if edge.val < blockStart then edge.val else edge.val - 2)
      row.ports[port.val]? at hlookup
  rw [List.getElem?_eq_getElem hnewBound,
    List.getElem?_eq_getElem port.isLt] at hlookup
  have hvalue := Option.some.inj hlookup
  apply Fin.ext
  change (new.ports.get (Fin.cast hlen.symm port)).val =
    (rightEqualityNewEdge edgeCount blockStart hbinary
      ⟨old, hports old (List.get_mem row.ports port)⟩).val
  simpa [old, new, Fin.cast, rightEqualityNewEdge,
    List.get_eq_getElem] using hvalue

/-- Reading the original edge back from an unchanged printed row
recovers the exact old port, even across the selected block boundary. -/
theorem rightEqualitySurvivingRow_oldPort_of_noSelected
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (row : Row edgeCount)
    (hports : ∀ edge ∈ row.ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1)
    (port : Fin row.ports.length)
    (hlen : (rightEqualitySurvivingRow edgeCount blockStart hbinary row).ports.length =
      row.ports.length) :
    rightEqualityOldEdge edgeCount blockStart hbinary
        ((rightEqualitySurvivingRow edgeCount blockStart hbinary row).ports.get
          (Fin.cast hlen.symm port)) = row.ports.get port := by
  rw [rightEqualitySurvivingRow_port_of_noSelected
    edgeCount blockStart hbinary row hports port hlen]
  exact congrArg Subtype.val
    ((rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary).right_inv
      ⟨row.ports.get port, hports _ (List.get_mem row.ports port)⟩)

/-- Exact cyclic successor, read through the inverse edge-numbering
map, on any unchanged physical row. -/
theorem rightEqualitySurvivingRow_oldNextPort_of_noSelected
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (row : Row edgeCount)
    (hports : ∀ edge ∈ row.ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1)
    (port : Fin row.ports.length)
    (hlen : (rightEqualitySurvivingRow edgeCount blockStart hbinary row).ports.length =
      row.ports.length) :
    rightEqualityOldEdge edgeCount blockStart hbinary
        ((rightEqualitySurvivingRow edgeCount blockStart hbinary row).nextPort
          (Fin.cast hlen.symm port)) = row.nextPort port := by
  let next : Fin row.ports.length :=
    ⟨(port.val + 1) % row.ports.length,
      Nat.mod_lt _ (Nat.zero_lt_of_lt port.isLt)⟩
  have h := rightEqualitySurvivingRow_oldPort_of_noSelected
    edgeCount blockStart hbinary row hports next hlen
  simp only [Row.nextPort, List.get_eq_getElem, Fin.cast,
    Fin.val_mk, hlen] at *
  simpa only [Row.nextPort, List.get_eq_getElem, Fin.cast,
    Fin.val_mk, next] using h

end SymPlGH.Bridge
