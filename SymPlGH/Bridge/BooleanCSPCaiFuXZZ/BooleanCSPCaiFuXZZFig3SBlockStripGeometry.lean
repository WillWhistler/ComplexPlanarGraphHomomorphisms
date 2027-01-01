module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockZeroPlane

/-!
# Integer strip coordinates for every capped XZZ block length

The first device occupies height 2..8. Each additional swapped Fig. 3
device occupies the next six units, sharing the previous right pair
as its left pair. The cap hubs stay outside the strip at x = ±5 and
the two terminals at x = ±6. These coordinate and bound lemmas are
the induction data for an all-length straight-line certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.IntegerStraightDrawing

/-- A single swapped Fig. 3 device, turned into a vertical strip. -/
def xzzFig3SwappedStripPoint
    (v : (Bool × Fin 2) ⊕ Fin 10) : Point :=
  let p := xzzFig3Point (xzzFourSwapVertex v)
  (p.2, p.1 + 5)

/-- Translate a point by an integral number of vertical units. -/
def xzzFig3ShiftUp (height : ℤ) (p : Point) : Point :=
  (p.1, p.2 + height)

/-- Explicit point of every four-terminal vertex in the recursive
anchored device chain. The successor's seam is the old right pair. -/
def xzzFig3MainStripPoint :
    (n : ℕ) →
      ((Bool × Fin 2) ⊕ XZZFig3MainInternal n) → Point
  | 0, v => xzzFig3SwappedStripPoint v
  | n + 1, .inl (false, port) =>
      xzzFig3MainStripPoint n (.inl (false, port))
  | n + 1, .inl (true, port) =>
      xzzFig3ShiftUp (6 * (n + 1))
        (xzzFig3SwappedStripPoint (.inl (true, port)))
  | n + 1, .inr (.inl port) =>
      xzzFig3MainStripPoint n (.inl (true, port))
  | n + 1, .inr (.inr (.inl old)) =>
      xzzFig3MainStripPoint n (.inr old)
  | n + 1, .inr (.inr (.inr new)) =>
      xzzFig3ShiftUp (6 * (n + 1))
        (xzzFig3SwappedStripPoint (.inr new))

/-- The literal capped two-terminal graph, with hubs in the exterior
x-tracks and exposed leaves on the common lower boundary. -/
def xzzFig3SBlockStripPoint (n : ℕ) :
    Bool ⊕ XZZCapInternal (XZZFig3MainInternal n) → Point
  | .inl false => (6, 0)
  | .inl true => (-6, 0)
  | .inr (.inl old) => xzzFig3MainStripPoint n old
  | .inr (.inr false) => (5, 5 + 3 * n)
  | .inr (.inr true) => (-5, 5 + 3 * n)

private theorem xzzFig3SwappedStripPoint_bounds
    (v : (Bool × Fin 2) ⊕ Fin 10) :
    -3 ≤ (xzzFig3SwappedStripPoint v).1 ∧
      (xzzFig3SwappedStripPoint v).1 ≤ 3 ∧
      2 ≤ (xzzFig3SwappedStripPoint v).2 ∧
      (xzzFig3SwappedStripPoint v).2 ≤ 8 := by
  fin_cases v <;> decide +kernel

private theorem xzzFig3SwappedStripPoint_left (port : Fin 2) :
    xzzFig3SwappedStripPoint (.inl (false, port)) =
      (if port = 0 then 3 else -3, 2) := by
  fin_cases port <;> decide +kernel

private theorem xzzFig3SwappedStripPoint_right (port : Fin 2) :
    xzzFig3SwappedStripPoint (.inl (true, port)) =
      (if port = 0 then 3 else -3, 8) := by
  fin_cases port <;> decide +kernel

private theorem xzzFig3SwappedStripPoint_internal_height (i : Fin 10) :
    2 < (xzzFig3SwappedStripPoint (.inr i)).2 ∧
      (xzzFig3SwappedStripPoint (.inr i)).2 < 8 := by
  fin_cases i <;> decide +kernel

/-- Every four-terminal chain vertex stays in the fixed-width strip
and in the height interval dictated by its literal device count. -/
theorem xzzFig3MainStripPoint_bounds (n : ℕ)
    (v : (Bool × Fin 2) ⊕ XZZFig3MainInternal n) :
    -3 ≤ (xzzFig3MainStripPoint n v).1 ∧
      (xzzFig3MainStripPoint n v).1 ≤ 3 ∧
      2 ≤ (xzzFig3MainStripPoint n v).2 ∧
      (xzzFig3MainStripPoint n v).2 ≤ 8 + 6 * n := by
  induction n with
  | zero =>
      simpa [xzzFig3MainStripPoint] using
        xzzFig3SwappedStripPoint_bounds v
  | succ n ih =>
      cases v with
      | inl pair =>
          rcases pair with ⟨side, port⟩
          cases side with
          | false =>
              have h := ih (.inl (false, port))
              simp only [xzzFig3MainStripPoint]
              omega
          | true =>
              have h := xzzFig3SwappedStripPoint_bounds
                (.inl (true, port))
              simp only [xzzFig3MainStripPoint, xzzFig3ShiftUp]
              omega
      | inr inner =>
          cases inner with
          | inl port =>
              have h := ih (.inl (true, port))
              simp only [xzzFig3MainStripPoint]
              omega
          | inr device =>
              cases device with
              | inl old =>
                  have h := ih (.inr old)
                  simp only [xzzFig3MainStripPoint]
                  omega
              | inr new =>
                  have h := xzzFig3SwappedStripPoint_bounds (.inr new)
                  simp only [xzzFig3MainStripPoint, xzzFig3ShiftUp]
                  omega

/-- The left pair stays at height two while the right pair advances
six units with each appended device. -/
theorem xzzFig3MainStripPoint_corners (n : ℕ) (port : Fin 2) :
    xzzFig3MainStripPoint n (.inl (false, port)) =
      (if port = 0 then 3 else -3, 2) ∧
    xzzFig3MainStripPoint n (.inl (true, port)) =
      (if port = 0 then 3 else -3, 8 + 6 * (n : ℤ)) := by
  induction n with
  | zero =>
      exact ⟨xzzFig3SwappedStripPoint_left port,
        xzzFig3SwappedStripPoint_right port⟩
  | succ n ih =>
      constructor
      · exact ih.1
      · simp [xzzFig3MainStripPoint, xzzFig3ShiftUp,
          xzzFig3SwappedStripPoint_right]

/-- The old right pair and the new device's left pair have identical
coordinates at the series seam, for every chain length. -/
theorem xzzFig3MainStripPoint_seam (n : ℕ) (port : Fin 2) :
    xzzFig3MainStripPoint n (.inl (true, port)) =
      xzzFig3ShiftUp (6 * (n + 1))
        (xzzFig3SwappedStripPoint (.inl (false, port))) := by
  rw [(xzzFig3MainStripPoint_corners n port).2,
    xzzFig3SwappedStripPoint_left]
  simp [xzzFig3ShiftUp]
  omega

/-- No private vertex of a four-terminal chain lies on either outer
height line. Its top seam consists only of the named right pair. -/
theorem xzzFig3MainStripPoint_internal_height (n : ℕ)
    (i : XZZFig3MainInternal n) :
    2 < (xzzFig3MainStripPoint n (.inr i)).2 ∧
      (xzzFig3MainStripPoint n (.inr i)).2 < 8 + 6 * n := by
  induction n with
  | zero =>
      exact xzzFig3SwappedStripPoint_internal_height i
  | succ n ih =>
      cases i with
      | inl port =>
          rw [xzzFig3MainStripPoint]
          have h := (xzzFig3MainStripPoint_corners n port).2
          rw [h]
          omega
      | inr device =>
          cases device with
          | inl old =>
              have h := ih old
              simpa only [xzzFig3MainStripPoint] using
                And.intro h.1 (by omega)
          | inr new =>
              have h := xzzFig3SwappedStripPoint_internal_height new
              simp only [xzzFig3MainStripPoint, xzzFig3ShiftUp]
              omega

/-- All points in the capped strip lie in the closed upper half-plane;
the only points at height zero are the two exposed terminals. -/
theorem xzzFig3SBlockStripPoint_nonneg (n : ℕ)
    (v : Bool ⊕ XZZCapInternal (XZZFig3MainInternal n)) :
    0 ≤ (xzzFig3SBlockStripPoint n v).2 := by
  cases v with
  | inl side => cases side <;> simp [xzzFig3SBlockStripPoint]
  | inr part =>
      cases part with
      | inl old =>
          have h := (xzzFig3MainStripPoint_bounds n old).2.2.1
          simpa only [xzzFig3SBlockStripPoint] using le_trans (by omega : 0 ≤ (2 : ℤ)) h
      | inr side => cases side <;> simp [xzzFig3SBlockStripPoint] <;> omega

/-- An all-length crossing-free certificate for these explicit points
automatically puts both degree-one terminals on the same outer face.
The remaining geometric task is precisely constructing that certificate. -/
theorem xzzFig3SBlock_planarEdgeGadget_of_straightCertificate
    (n : ℕ)
    (certificate : Certificate (xzzFig3SBlock n)
      (xzzFig3SBlockStripPoint n)) :
    TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock n) := by
  let drawing := IntegerStraightDrawing.drawing certificate
  have hupper (p : Plane) (hp : p ∈ drawing.support) : 0 ≤ p.2 := by
    rcases hp with hp | hp
    · rcases hp with ⟨v, rfl⟩
      change 0 ≤ ((xzzFig3SBlockStripPoint n v).2 : ℝ)
      exact_mod_cast xzzFig3SBlockStripPoint_nonneg n v
    · rcases Set.mem_iUnion.mp hp with ⟨e, he⟩
      rcases he with ⟨t, rfl⟩
      have hs : 0 ≤
          ((xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src e)).2 : ℝ) :=
        by exact_mod_cast xzzFig3SBlockStripPoint_nonneg n _
      have hd : 0 ≤
          ((xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst e)).2 : ℝ) :=
        by exact_mod_cast xzzFig3SBlockStripPoint_nonneg n _
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.property.2]
      change 0 ≤
        (1 - (t : ℝ)) *
          ((xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src e)).2 : ℝ) +
        (t : ℝ) *
          ((xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst e)).2 : ℝ)
      exact add_nonneg (mul_nonneg ht1 hs) (mul_nonneg ht0 hd)
  refine ⟨drawing, ?_⟩
  apply drawing.outerCofacial_of_upperHalfPlane hupper (.inl false) (.inl true)
  · simp [drawing, IntegerStraightDrawing.drawing,
      IntegerStraightDrawing.toPlane, xzzFig3SBlockStripPoint]
  · simp [drawing, IntegerStraightDrawing.drawing,
      IntegerStraightDrawing.toPlane, xzzFig3SBlockStripPoint]

end SymPlGH.Bridge
