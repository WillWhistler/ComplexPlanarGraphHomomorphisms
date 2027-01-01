module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedAlignment
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCapacity
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackNonterminal

/-!
# Exact depth through weighted adaptive returns

Weighted alignment gives the same one-coordinate child-parent prefix
relation as the physical scheduler. It therefore preserves the
exact stack-depth invariant when a child returns or an entered frame
finalizes, without a total numeric class-label function.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- Popping one weighted-aligned child restores the parent's exact
physical call depth. -/
theorem physicalTypeStackPopReturnProgram_preserves_depthExact_adaptive
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f registry nextValues (top :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (top :: rest))
    (row : List (Fin d)) :
    IsDepthExactPhysicalTypeStack
      ((physicalTypeStackPopReturnProgram d).run
        (top :: rest, row)) := by
  cases rest with
  | nil =>
      simp [physicalTypeStackPopReturnProgram_run,
        physicalTypeStackReturnProgram_run,
        IsDepthExactPhysicalTypeStack]
  | cons parent tail =>
      have hparentLength :=
        alignedAdaptivePhysicalStack_adjacent_length
          P f registry nextValues top parent tail
          haligned
      simp only [physicalTypeStackPopReturnProgram_run,
        physicalTypeStackReturnProgram_run,
        List.drop_one, List.tail_cons,
        IsDepthExactPhysicalTypeStack,
        physicalTypeStackFrameWithReturned,
        List.length_cons] at hdepth ⊢
      omega

/-- Exact depth survives weighted finalization and its parent-row
return. -/
theorem physicalTypeStackFinalizeProgram_preserves_depthExact_adaptive
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f registry nextValues (top :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (top :: rest))
    (cache : List (List (List (Fin d)))) :
    IsDepthExactPhysicalTypeStack
      ((physicalTypeStackFinalizeProgram d).run
        (top :: rest, cache)).2.1 := by
  simpa [physicalTypeStackFinalizeProgram_run,
    physicalTypeStackPopReturnProgram_run] using
      physicalTypeStackPopReturnProgram_preserves_depthExact_adaptive
        P f registry nextValues top rest
        haligned hdepth
        ((typeUnionProgram d).run top.2.2.2)

/-- Weighted finalization also preserves nonterminality of every
remaining entered ancestor. -/
theorem physicalTypeStackFinalizeProgram_preserves_nonterminal_adaptive
    {d : ℕ} (n : ℕ)
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      n (top :: rest)) :
    AreEnteredPhysicalFramesNonterminal n
      ((physicalTypeStackFinalizeProgram d).run
        (top :: rest, cache)).2.1 := by
  simpa [physicalTypeStackFinalizeProgram_run,
    physicalTypeStackPopReturnProgram_run] using
      physicalTypeStackPopReturnProgram_preserves_nonterminal
        (top :: rest)
        ((typeUnionProgram d).run top.2.2.2)
        hnonterminal

end SymPlGH.Problem.CaiChen
