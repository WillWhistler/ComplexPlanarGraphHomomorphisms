module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyTensor
public import SymPlGH.Bridge.ActualBoundarySubstitution
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTargetCode

/-!
# Temporary direct copy labels over a fixed finite right palette

The public incidence code has one high-arity copy row per source
variable. These rows are first represented by temporary left labels,
one per variable; all constraint and marker labels already belong to
the fixed right palette. The fixed three-label spider later eliminates
the temporary copy labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]
    (problem : WeightedInstance K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette K 2)

/-- Source-palette labels for all right-side constraint rows and
the variable marker leaves. Copy labels are supplied separately by
the three fixed Boolean copy resource. -/
structure BooleanCSPFixedRightResource where
  copy : BooleanFiniteCopyResource palette
  constraintLabel : problem.Constraint → Fin palette.right.length
  constraintArity : ∀ c : problem.Constraint,
    (palette.right.get (constraintLabel c)).arity = problem.arity c
  constraintTable : ∀ c : problem.Constraint,
    ∀ states : Fin (problem.arity c) → Fin 2,
      (palette.right.get (constraintLabel c)).table
        (fun i => states (Fin.cast (constraintArity c) i)) =
          problem.signature c states
  markerLabel : Fin palette.right.length
  markerArity : (palette.right.get markerLabel).arity = 1
  markerTable : ∀ states : Fin 1 → Fin 2,
    (palette.right.get markerLabel).table
      (fun i => states (Fin.cast markerArity i)) = 1

/-- One temporary high-arity copy signature for each source variable.
These are input-specific labels, not part of the fixed target palette. -/
noncomputable def booleanDirectCopySignatures :
    List (Statement.Signature K 2) :=
  List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
    let v := numbering.variableIndex.symm row
    { arity := booleanLeftArity problem v
      table := booleanLeftSignature problem
        (numbering.copyPortOrder problem) v }

/-- There is one direct copy signature per variable. -/
@[simp] theorem booleanDirectCopySignatures_length :
    (booleanDirectCopySignatures problem numbering).length =
      Fintype.card problem.Variable := by
  simp [booleanDirectCopySignatures]

/-- The temporary copy label at a numbered variable vertex. -/
noncomputable def booleanTemporaryCopyLabel (v : problem.Variable) :
    Fin ((palette.extend
      (booleanDirectCopySignatures problem numbering) []).left.length) :=
  ⟨palette.left.length + (numbering.variableIndex v).val, by
    simp only [Palette.extend, List.length_append,
      booleanDirectCopySignatures_length]
    have h := (numbering.variableIndex v).isLt
    omega⟩

/-- In the extended palette, the temporary copy label of variable `v` names the signature with the
    left arity of `v` and the left signature of `v` in copy port order. -/
theorem boolean_temporary_copy_signature (v : problem.Variable) :
    ((palette.extend
      (booleanDirectCopySignatures problem numbering) []).left.get
        (booleanTemporaryCopyLabel problem numbering palette v)) =
      { arity := booleanLeftArity problem v
        table := booleanLeftSignature problem
          (numbering.copyPortOrder problem) v } := by
  simp [booleanTemporaryCopyLabel, booleanDirectCopySignatures,
    Palette.extend, List.get_eq_getElem,
    List.getElem_append_right, Equiv.symm_apply_apply]
  rw [Equiv.symm_apply_apply]

omit [Field K] in
theorem signatureTable_cast_of_eq
    (first second : Statement.Signature K 2)
    (h : first = second)
    (states : Fin second.arity → Fin 2) :
    first.table (fun i => states (Fin.cast
      (congrArg Statement.Signature.arity h) i)) =
      second.table states := by
  cases h
  rfl

omit [Field K] in
theorem BooleanCSPFixedCopyPalette.signatureTable_cast_of_eq_with_arity
    (first second : Statement.Signature K 2)
    (h : first = second) (arity : ℕ)
    (hsecond : second.arity = arity)
    (states : Fin arity → Fin 2) :
    first.table (fun i => states (Fin.cast
      ((congrArg Statement.Signature.arity h).trans hsecond) i)) =
      second.table (fun i => states (Fin.cast hsecond i)) := by
  cases h
  rfl
open BooleanCSPFixedCopyPalette

omit [Field K] in
theorem rightGet_extended
    (newLeft : List (Statement.Signature K 2))
    (index : Fin palette.right.length) :
    ((palette.extend newLeft []).right.get
      (Fin.cast (by simp [Palette.extend]) index)) =
      palette.right.get index := by
  simp [Palette.extend, List.get_eq_getElem, Fin.cast]

/-- The temporary extension has a literal direct-row palette resource.
Every constraint and marker row still uses an original fixed right
label; only variable copy rows use input-specific temporary labels. -/
noncomputable def BooleanCSPFixedRightResource.direct
    (right : BooleanCSPFixedRightResource problem palette) :
    BooleanCSPDirectPaletteResource problem
      (numbering.copyPortOrder problem)
      (palette.extend (booleanDirectCopySignatures problem numbering) []) where
  copyLabel := booleanTemporaryCopyLabel problem numbering palette
  copyArity := fun v => congrArg Statement.Signature.arity
    (boolean_temporary_copy_signature problem numbering palette v)
  copyTable := by
    intro v states
    exact signatureTable_cast_of_eq
      _ _ (boolean_temporary_copy_signature problem numbering palette v) states
  constraintLabel := fun c =>
    Fin.cast (by simp [Palette.extend]) (right.constraintLabel c)
  constraintArity := by
    intro c
    exact (congrArg Statement.Signature.arity
      (rightGet_extended palette _ (right.constraintLabel c))).trans
        (right.constraintArity c)
  constraintTable := by
    intro c states
    exact (signatureTable_cast_of_eq_with_arity _ _
      (rightGet_extended palette _ (right.constraintLabel c))
      (problem.arity c) (right.constraintArity c) states).trans
        (right.constraintTable c states)
  markerLabel := Fin.cast (by simp [Palette.extend]) right.markerLabel
  markerArity := by
    exact (congrArg Statement.Signature.arity
      (rightGet_extended palette _ right.markerLabel)).trans
        right.markerArity
  markerTable := by
    intro states
    exact (signatureTable_cast_of_eq_with_arity _ _
      (rightGet_extended palette _ right.markerLabel)
      1 right.markerArity states).trans
        (right.markerTable states)

end SymPlGH.Bridge
