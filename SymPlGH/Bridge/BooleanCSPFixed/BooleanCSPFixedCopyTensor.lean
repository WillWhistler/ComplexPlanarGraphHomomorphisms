module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceCopyOrder
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpider
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
/-!
# Fixed-palette copy tensor for a numbered Boolean CSP incidence vertex

The planar spider has one boundary port per literal occurrence and one
marker port.  The supplied incidence numbering chooses the same width
and places the marker at the last copy port.  This module identifies the
spider's exact boundary value with the direct incidence copy tensor.
Repeated variable occurrences remain distinct ports.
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
    (resource : BooleanFiniteCopyResource palette)

/-- The number of literal occurrence ports at one variable vertex. -/
noncomputable def booleanCopyDegree (v : problem.Variable) : ℕ :=
  Fintype.card {port : BooleanOccurrencePort problem //
    port.variable problem = v}

omit [Field K] in
theorem copy_width (v : problem.Variable) :
    booleanCopyDegree problem v + 1 = booleanLeftArity problem v := by
  simp [booleanCopyDegree, booleanLeftArity, BooleanCopySlot, add_comm]

/-- The spider is an actual planar boundary gadget over the three
fixed copy labels. Its public port count matches the direct variable
row, and all external ports are on the right shore. -/
noncomputable def fixedCopyBoundary (v : problem.Variable) :
    PaletteFormalBoundary palette
      (fun _ : Fin (booleanLeftArity problem v) => true) :=
  ((spider palette resource (booleanCopyDegree problem v)).castPortCount
    (copy_width problem v)).relabelColour (by funext i; rfl)

private theorem copyWidth_last_marker (v : problem.Variable) :
    Fin.cast (copy_width problem v)
      (Fin.last (booleanCopyDegree problem v)) =
      (numbering.copyPortOrder problem v) (Sum.inl ()) := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_last]
  exact (numbering.copyPortOrder_marker_val problem v).symm

private theorem all_copy_slots_iff (v : problem.Variable)
    (assignment : Fin (booleanLeftArity problem v) → Fin 2) :
    (∀ index : Fin (booleanCopyDegree problem v + 1),
      assignment (Fin.cast (copy_width problem v) index) =
        assignment (Fin.cast (copy_width problem v)
          (Fin.last (booleanCopyDegree problem v)))) ↔
      ∀ occurrence : {port : BooleanOccurrencePort problem //
          port.variable problem = v},
        assignment ((numbering.copyPortOrder problem v)
          (Sum.inr occurrence)) =
        assignment ((numbering.copyPortOrder problem v)
          (Sum.inl ())) := by
  rw [copyWidth_last_marker problem numbering v]
  constructor
  · intro hall occurrence
    let index : Fin (booleanCopyDegree problem v + 1) :=
      Fin.cast (copy_width problem v).symm
        ((numbering.copyPortOrder problem v) (Sum.inr occurrence))
    have h := hall index
    have hcast : Fin.cast (copy_width problem v) index =
        (numbering.copyPortOrder problem v) (Sum.inr occurrence) := Fin.ext rfl
    rw [hcast] at h
    exact h
  · intro hcopy index
    let port : Fin (booleanLeftArity problem v) :=
      Fin.cast (copy_width problem v) index
    have hport := (numbering.copyPortOrder problem v).apply_symm_apply port
    cases hslot : (numbering.copyPortOrder problem v).symm port with
    | inl marker =>
        cases marker
        have heq : port =
            (numbering.copyPortOrder problem v) (Sum.inl ()) := by
          rw [hslot] at hport
          exact hport.symm
        simp [port, heq]
    | inr occurrence =>
        have heq : port =
            (numbering.copyPortOrder problem v) (Sum.inr occurrence) := by
          rw [hslot] at hport
          exact hport.symm
        simpa only [port, heq] using hcopy occurrence

/-- The fixed three-label planar copy gadget exactly realizes the
direct incidence copy signature at every Boolean assignment. -/
theorem fixedCopyBoundary_value (v : problem.Variable)
    (assignment : Fin (booleanLeftArity problem v) → Fin 2) :
    (fixedCopyBoundary problem palette resource v).sourceValue assignment =
      booleanLeftSignature problem
        (numbering.copyPortOrder problem) v assignment := by
  unfold fixedCopyBoundary
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [PaletteFormalBoundary.sourceValue_castPortCount]
  change (spider palette resource (booleanCopyDegree problem v)).sourceValue
      (assignment ∘ Fin.cast (copy_width problem v)) = _
  rw [spider_value]
  unfold booleanLeftSignature
  have hiff := all_copy_slots_iff problem numbering v assignment
  by_cases hcopy : ∀ occurrence : {port : BooleanOccurrencePort problem //
      port.variable problem = v},
      assignment ((numbering.copyPortOrder problem v) (Sum.inr occurrence)) =
        assignment ((numbering.copyPortOrder problem v) (Sum.inl ()))
  · have hall := hiff.mpr hcopy
    simp only [Function.comp_apply, ite_eq_left hall, ite_eq_left hcopy]
  · have hall := fun h => hcopy (hiff.mp h)
    simp only [Function.comp_apply, ite_eq_right hall, ite_eq_right hcopy]

private theorem copyCondition_iff_pairwise (v : problem.Variable)
    (assignment : Fin (booleanLeftArity problem v) → Fin 2) :
    (∀ occurrence : {port : BooleanOccurrencePort problem //
        port.variable problem = v},
      assignment ((numbering.copyPortOrder problem v) (Sum.inr occurrence)) =
        assignment ((numbering.copyPortOrder problem v) (Sum.inl ()))) ↔
      ∀ first second : Fin (booleanLeftArity problem v),
        assignment first = assignment second := by
  constructor
  · intro hcopy first second
    have hall := (all_copy_slots_iff problem numbering v assignment).mpr hcopy
    let firstIndex : Fin (booleanCopyDegree problem v + 1) :=
      Fin.cast (copy_width problem v).symm first
    let secondIndex : Fin (booleanCopyDegree problem v + 1) :=
      Fin.cast (copy_width problem v).symm second
    have hfirst := hall firstIndex
    have hsecond := hall secondIndex
    have hfirstCast : Fin.cast (copy_width problem v) firstIndex = first := Fin.ext rfl
    have hsecondCast : Fin.cast (copy_width problem v) secondIndex = second := Fin.ext rfl
    rw [hfirstCast] at hfirst
    rw [hsecondCast] at hsecond
    exact hfirst.trans hsecond.symm
  · intro hall occurrence
    exact hall _ _

/-- Reversing the physical boundary order leaves an equality tensor
unchanged. This is the exact orientation law needed by the generic
planar vertex-substitution machine. -/
theorem booleanLeftSignature_reverse (v : problem.Variable)
    (assignment : Fin (booleanLeftArity problem v) → Fin 2) :
    booleanLeftSignature problem
      (numbering.copyPortOrder problem) v
      (assignment ∘ Fin.revPerm) =
    booleanLeftSignature problem
      (numbering.copyPortOrder problem) v assignment := by
  unfold booleanLeftSignature
  have hpair :
      (∀ first second : Fin (booleanLeftArity problem v),
        assignment (Fin.revPerm first) = assignment (Fin.revPerm second)) ↔
      (∀ first second : Fin (booleanLeftArity problem v),
        assignment first = assignment second) := by
    constructor
    · intro hall first second
      have h := hall (Fin.revPerm first) (Fin.revPerm second)
      simpa [Fin.revPerm_apply, Fin.rev_rev] using h
    · intro hall first second
      exact hall _ _
  have hcondition :=
    (copyCondition_iff_pairwise problem numbering v
      (assignment ∘ Fin.revPerm)).trans
      (hpair.trans
        (copyCondition_iff_pairwise problem numbering v assignment).symm)
  by_cases hcopy : ∀ occurrence : {port : BooleanOccurrencePort problem //
      port.variable problem = v},
      assignment ((numbering.copyPortOrder problem v) (Sum.inr occurrence)) =
        assignment ((numbering.copyPortOrder problem v) (Sum.inl ()))
  · have hreverse := hcondition.mpr hcopy
    simp only [ite_eq_left hreverse, ite_eq_left hcopy]
  · have hreverse := fun h => hcopy (hcondition.mp h)
    simp only [ite_eq_right hreverse, ite_eq_right hcopy]

end SymPlGH.Bridge
