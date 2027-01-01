module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCaiChenCommonOperation
public import SymPlGH.Problem.CaiChenClass.CaiChenClassCoPrefixType

/-!
# Preservation of physically named row-ray fibres

The phase-Gram relation supplies a common preserving Mal'tsev
operation for nonzero pairs on one projective ray. Any numeric label
that names exactly those rays cuts out a preserved class fibre.
No class-frame or class-query machine is assumed here.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Problem
open SymPlGH.Core

/-- A numeric class fibre is one fixed-representative slice of the
nonzero row-ray relation. Its preservation follows from preservation
of that relation; the selected representative is one of the three
input rows in the closure test. -/
theorem rayLabelFiber_preserves
    {d n : ℕ} (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hpair : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P f))
    (label : (Fin n → Fin d) → Fin d)
    (hlabel : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
      (label first = label second ↔
        projectiveRay P.K (nonplanarRowVector f first) =
          projectiveRay P.K
            (nonplanarRowVector f second)))
    (classId : Fin d) :
    PreservesRelation operation
      (LabelledClassFiber
        (fun row => nonplanarRowVector f row ≠ 0)
        label classId) := by
  intro first second third hfirst hsecond hthird
  let fixed : (Fin n → Fin d) → Prop :=
    fun row => NonplanarNonzeroRowRayRelation P f
      (Fin.append row first)
  have hfixed (row : Fin n → Fin d) :
      fixed row ↔
        nonplanarRowVector f row ≠ 0 ∧
        projectiveRay P.K (nonplanarRowVector f row) =
          projectiveRay P.K
            (nonplanarRowVector f first) := by
    have hleft : Fin.append row first ∘ Fin.castAdd n = row := by
      funext i
      exact Fin.append_left row first i
    have hright : Fin.append row first ∘ Fin.natAdd n =
        first := by
      funext i
      exact Fin.append_right row first i
    simp [fixed, NonplanarNonzeroRowRayRelation,
      hleft, hright]
  have hclass (row : Fin n → Fin d) :
      LabelledClassFiber
          (fun row => nonplanarRowVector f row ≠ 0)
          label classId row ↔ fixed row := by
    constructor
    · rintro ⟨hnonzero, hname⟩
      apply (hfixed row).2
      exact ⟨hnonzero,
        (hlabel row first hnonzero hfirst.1).1
          (hname.trans hfirst.2.symm)⟩
    · intro hrow
      obtain ⟨hnonzero, hray⟩ :=
        (hfixed row).1 hrow
      exact ⟨hnonzero,
        ((hlabel row first hnonzero hfirst.1).2
          hray).trans hfirst.2⟩
  have hpreservesFixed : PreservesRelation
      operation fixed :=
    nonzeroRowRayClass_preserved_of_common P f
      operation hmalTsev hpair first
  exact (hclass _).2
    (hpreservesFixed first second third
      ((hclass first).1 hfirst)
      ((hclass second).1 hsecond)
      ((hclass third).1 hthird))

end SymPlGH.Problem.CaiChen
