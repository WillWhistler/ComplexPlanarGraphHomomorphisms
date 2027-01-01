module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinFoldProgram
public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerJoin

/-!
# Exact colour law for a physical signal-join fold

The numeric writer fixes one dart carrier throughout its sequence of
vertex-corner joins. Provided the two selected vertices are distinct at
each step, the final proper colourings are exactly the initial proper
colourings satisfying the listed equalities. This is a count statement
about the actual printed rotation tables, with no multiplicity factor.
The separate planarity obligation for the later joins is stated in the
source-paid fold module.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldColour


open SymPlGH.Source
open SymPlGH.Problem
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringHalfMatrixSchedule
open scoped Classical

/-- Express one fixed-carrier colour table on the current map's dart type. -/
def stateColour {n : ℕ} (state : FixedDartMap n)
    (colour : Fin n → Fin 3) :
    Fin state.val.dartCount → Fin 3 :=
  fun dart => colour (Fin.cast state.property dart)

/-- The precise orbit resource for a list of physical corner joins.
It records distinct current vertices, independently of the face
certificate used to establish planarity. -/
def SignalJoinOrbitSeparated {n : ℕ}
    (state : FixedDartMap n) :
    List (Fin n × Fin n) → Prop
  | [] => True
  | site :: rest =>
      ∃ hwell : state.val.WellFormed,
        ¬ (state.val.rotationPermutation hwell).SameCycle
            (Fin.cast state.property.symm site.1)
            (Fin.cast state.property.symm site.2) ∧
          SignalJoinOrbitSeparated (state.join site) rest

private theorem stateColour_site {n : ℕ}
    (state : FixedDartMap n) (site : Fin n × Fin n)
    (colour : Fin n → Fin 3) :
    stateColour state colour
        (Fin.cast state.property.symm site.1) = colour site.1 ∧
      stateColour state colour
        (Fin.cast state.property.symm site.2) = colour site.2 := by
  constructor <;> simp [stateColour]

/-- A physical corner join contributes precisely one equality on the
original fixed dart numbering. -/
theorem proper_join_iff {n : ℕ}
    (state : FixedDartMap n) (site : Fin n × Fin n)
    (colour : Fin n → Fin 3)
    (hwell : state.val.WellFormed)
    (hseparate :
      ¬ (state.val.rotationPermutation hwell).SameCycle
          (Fin.cast state.property.symm site.1)
          (Fin.cast state.property.symm site.2)) :
    ProperThreeColouring (state.join site).val
        (stateColour (state.join site) colour) ↔
      ProperThreeColouring state.val (stateColour state colour) ∧
        colour site.1 = colour site.2 := by
  have hstep := properThreeColouring_joinVertexCorners_iff
    state.val hwell
    (Fin.cast state.property.symm site.1)
    (Fin.cast state.property.symm site.2)
    hseparate (stateColour state colour)
  have hsite := stateColour_site state site colour
  have hcolour :
      stateColour (state.join site) colour =
        stateColour state colour := by
    funext dart
    rfl
  rw [hcolour]
  simpa only [FixedDartMap.join, hsite.1, hsite.2] using hstep

/-- A certified join sequence filters initial colourings by exactly
the original dart-pair equalities. Each surviving colouring has one
final extension because the dart carrier never changes. -/
theorem proper_joinFold_iff {n : ℕ}
    (state : FixedDartMap n) (sites : List (Fin n × Fin n))
    (hseparate : SignalJoinOrbitSeparated state sites)
    (colour : Fin n → Fin 3) :
    ProperThreeColouring (state.joinFold sites).val
        (stateColour (state.joinFold sites) colour) ↔
      ProperThreeColouring state.val (stateColour state colour) ∧
        ∀ site ∈ sites, colour site.1 = colour site.2 := by
  induction sites generalizing state with
  | nil => simp [FixedDartMap.joinFold]
  | cons site rest ih =>
      obtain ⟨hwell, hstep, hrest⟩ := hseparate
      change ProperThreeColouring
          ((state.join site).joinFold rest).val
          (stateColour ((state.join site).joinFold rest) colour) ↔ _
      rw [ih (state.join site) hrest]
      rw [proper_join_iff state site colour hwell hstep]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

end SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldColour
