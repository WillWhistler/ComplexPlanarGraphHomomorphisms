module

public import SymPlGH.Bridge.Challenge.ChallengeSemantics
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured

/-!
# The public planar Holant code as a fixed-language nonplanar CSP code

The variables are the original edges. The constraint language is the
two fixed palette lists concatenated in left-then-right order. This
translation keeps nullary vertices, isolated edges, repeated edge
indices, and every local port order. Planarity is irrelevant to the
target CSP syntax.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} {d : ℕ}

/-- Both shores in one fixed CSP language, with distinct label blocks. -/
def paletteCSP (palette : Palette K d) : WeightedLanguage K d :=
  languageOfList (palette.left ++ palette.right)

/-- Shift a right-shore label into the second block of the CSP language. -/
def rightCSPConstraint (palette : Palette K d) {e : ℕ}
    (row : Row e) : RawConstraint :=
  { label := palette.left.length + row.label
    scope := row.ports.map Fin.val }

/-- The literal fixed-language CSP code of a public bipartite code. -/
def rawCSPOfCode (palette : Palette K d) (code : RawCode) : RawInstance :=
  { variableCount := code.edgeCount
    constraints := code.left.map rawConstraintOfRow ++
      code.right.map (rightCSPConstraint palette) }

/-- The CSP of a code has one variable per edge. -/
@[simp] theorem rawCSPOfCode_variableCount
    (palette : Palette K d) (code : RawCode) :
    (rawCSPOfCode palette code).variableCount = code.edgeCount := rfl

/-- The CSP of a code has the left rows followed by the right rows as constraints. -/
@[simp] theorem rawCSPOfCode_constraints
    (palette : Palette K d) (code : RawCode) :
    (rawCSPOfCode palette code).constraints =
      code.left.map rawConstraintOfRow ++
        code.right.map (rightCSPConstraint palette) := rfl

/-- A valid left row retains its arity and edge bounds in the first
fixed-language block. -/
theorem leftCSPConstraint_wellFormed
    (palette : Palette K d) {e : ℕ} (row : Row e)
    (hrow : row.Valid palette.left) :
    (rawConstraintOfRow row).WellFormed
      (paletteCSP palette).toIndexedArityFamily e := by
  obtain ⟨hlabel, harity⟩ := hrow
  refine ⟨?_, ?_, ?_⟩
  · simp only [rawConstraintOfRow, paletteCSP, languageOfList,
      List.length_append]
    omega
  · simpa [rawConstraintOfRow, paletteCSP, languageOfList,
      List.get_eq_getElem, List.getElem_append_left hlabel] using harity
  · intro value hmem
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hmem
    exact edge.isLt

/-- A valid right row retains its arity and edge bounds in the second
fixed-language block. -/
theorem rightCSPConstraint_wellFormed
    (palette : Palette K d) {e : ℕ} (row : Row e)
    (hrow : row.Valid palette.right) :
    (rightCSPConstraint palette row).WellFormed
      (paletteCSP palette).toIndexedArityFamily e := by
  obtain ⟨hlabel, harity⟩ := hrow
  refine ⟨?_, ?_, ?_⟩
  · simp only [rightCSPConstraint, paletteCSP, languageOfList,
      List.length_append]
    omega
  · simpa [rightCSPConstraint, paletteCSP, languageOfList,
      List.get_eq_getElem,
      List.getElem_append_right (by omega :
        palette.left.length ≤ palette.left.length + row.label)] using harity
  · intro value hmem
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hmem
    exact edge.isLt

/-- Any valid public Holant code becomes a valid instance of one
fixed nonplanar CSP language. -/
theorem rawCSPOfCode_wellFormed
    (palette : Palette K d) (code : RawCode)
    (hwell : code.WellFormed palette) :
    (rawCSPOfCode palette code).WellFormed
      (paletteCSP palette).toIndexedArityFamily := by
  constructor
  intro item hmem
  rcases List.mem_append.mp hmem with hleft | hright
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hleft
    exact leftCSPConstraint_wellFormed palette row (hwell.1 row hrow)
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hright
    exact rightCSPConstraint_wellFormed palette row (hwell.2.1 row hrow)

end SymPlGH.Bridge
