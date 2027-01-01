module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossingSites

/-!
# Signed matchings of the complete boundary chords

A selected chord pays the corresponding upper-triangular matrix entry.
Every site with both of its chords selected contributes one minus sign.
The finite degree condition retains precisely the ports of the principal
Pfaffian and also makes sense when that set has odd size.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

/-- The number of selected chords with an endpoint at this original port. -/
def chordDegree (selected : Finset (BoundaryChord n)) (port : Fin n) : ℕ :=
  (selected.filter (fun chord => chord.val.1 = port ∨ chord.val.2 = port)).card

/-- Exactly one selected chord ends at each retained vertex. -/
def ChordPerfect (active : Finset (Fin n)) (selected : Finset (BoundaryChord n)) : Prop :=
  ∀ port, chordDegree selected port = if port ∈ active then 1 else 0

/-- Only sites where both original chords occur contribute a sign. -/
def selectedCrossingSites (selected : Finset (BoundaryChord n)) : Finset (BoundaryCrossing n) :=
  let := Fintype.ofFinite (BoundaryCrossing n)
  Finset.univ.filter (fun site => site.val.1 ∈ selected ∧ site.val.2 ∈ selected)

@[simp]
theorem mem_selectedCrossingSites (selected : Finset (BoundaryChord n)) (site : BoundaryCrossing n) :
    site ∈ selectedCrossingSites selected ↔ site.val.1 ∈ selected ∧ site.val.2 ∈ selected := by
  simp [selectedCrossingSites]

/-- The original chords' crossing-signed matching sum. The use of all
edge sets allows zero weights and retains the empty matching term. -/
def crossingSignedChordSum {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K) (active : Finset (Fin n)) : K :=
  let := Fintype.ofFinite (BoundaryChord n)
  ∑ selected : Finset (BoundaryChord n),
    if ChordPerfect active selected then
      (-1 : K) ^ (selectedCrossingSites selected).card *
        ∏ chord ∈ selected, matrix chord.val.1 chord.val.2
    else 0

end
end SymPlGH.Bridge.CaiGorenstein
