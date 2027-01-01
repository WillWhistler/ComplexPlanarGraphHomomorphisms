module

public import SymPlGH.Statement.Defs
public import SymPlGH.Core.Finite.FiniteGroupRootedGaugeEquiv

/-!
# Group-labelled darts for an official bipartite instance

An official edge carries one domain state on both shores. For a group
domain, encode that state on its left dart and its inverse on its
right dart. This is an equivalence between official assignments and
inverse-labelled dart pairs. The right-shore local table must decode
the inverse before applying the original signature.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core

variable {G : Type} [Group G]

/-- The official edge assignment as inverse-labelled bipartite darts. -/
def officialGroupDartLabels {d : ℕ}
    (code : RawCode) (states : Fin d ≃ G)
    (assignment : Fin code.edgeCount → Fin d) :
    RankedRootedTree.PairedLabels
      (flipDart (code := code)) G :=
  ⟨fun dart =>
      match dart.2 with
      | false => states (assignment dart.1)
      | true => (states (assignment dart.1))⁻¹,
    by
      rintro ⟨edge, side⟩
      cases side <;> simp [flipDart]⟩

/-- Decode the official edge state from its left dart. -/
def officialAssignmentOfGroupDarts {d : ℕ}
    (code : RawCode) (states : Fin d ≃ G)
    (labels : RankedRootedTree.PairedLabels
      (flipDart (code := code)) G) :
    Fin code.edgeCount → Fin d :=
  fun edge => states.symm (labels.1 (edge, false))

/-- Passing from an assignment to group dart labels and back recovers it. -/
@[simp] theorem official_assignment_of_group_dart_labels
    {d : ℕ} (code : RawCode) (states : Fin d ≃ G)
    (assignment : Fin code.edgeCount → Fin d) :
    officialAssignmentOfGroupDarts code states
      (officialGroupDartLabels code states assignment) =
        assignment := by
  funext edge
  simp [officialAssignmentOfGroupDarts,
    officialGroupDartLabels]

/-- Passing from group dart labels to an assignment and back recovers them. -/
@[simp] theorem officialGroupDartLabels_ofAssignment
    {d : ℕ} (code : RawCode) (states : Fin d ≃ G)
    (labels : RankedRootedTree.PairedLabels
      (flipDart (code := code)) G) :
    officialGroupDartLabels code states
      (officialAssignmentOfGroupDarts code states labels) =
        labels := by
  apply Subtype.ext
  funext dart
  rcases dart with ⟨edge, side⟩
  cases side with
  | false =>
      simp [officialGroupDartLabels,
        officialAssignmentOfGroupDarts]
  | true =>
      have hpair := labels.2 (edge, false)
      simpa [officialGroupDartLabels,
        officialAssignmentOfGroupDarts, flipDart]
        using hpair.symm

/-- Decode one oriented group label as the official state seen on
that shore. The right shore reverses its label first. -/
def officialStateFromGroupDart {d : ℕ}
    (states : Fin d ≃ G) (shore : Bool) (value : G) :
    Fin d :=
  match shore with
  | false => states.symm value
  | true => states.symm value⁻¹

/-- A signature table on an ordered group word. The right-shore
entries are decoded after inversion. -/
def officialGroupSignatureTable
    {K : Type} {d : ℕ}
    (signature : Signature K d)
    (states : Fin d ≃ G) (shore : Bool)
    (word : Fin signature.arity → G) : K :=
  signature.table (fun port =>
    officialStateFromGroupDart states shore (word port))

noncomputable instance pairedOfficialDartLabelsFintype
    (code : RawCode) [Fintype G] :
    Fintype (RankedRootedTree.PairedLabels
      (flipDart (code := code)) G) := by
  classical
  unfold RankedRootedTree.PairedLabels
  infer_instance

end SymPlGH.Bridge
