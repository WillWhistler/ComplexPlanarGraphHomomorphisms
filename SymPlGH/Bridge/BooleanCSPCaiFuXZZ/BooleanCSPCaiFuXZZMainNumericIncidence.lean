module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZMainNumericStep

/-! Ordered edge interpretation of the paid Fig. 3 main-chain step. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

private def xzzFig3MainPair (n : ℕ) (edge : XZZFig3MainEdges n) :
    ℕ × ℕ :=
  ((xzzFig3MainVertexIndex n ((xzzFig3MainPart n).src edge)).val,
    (xzzFig3MainVertexIndex n ((xzzFig3MainPart n).dst edge)).val)

private theorem xzzFig3MainPair_succ_old (n : ℕ)
    (edge : XZZFig3MainEdges n) :
    xzzFig3MainPair (n + 1) (.inl edge) =
      let pair := xzzFig3MainPair n edge
      (xzzMainStepOldVertex pair.1,
        xzzMainStepOldVertex pair.2) := by
  simp only [xzzFig3MainPair, xzzFig3MainPart,
    xzzFourIteratedGraph, xzzFourSeries,
    xzzFig3MainStep_oldVertex]

private theorem xzzFig3MainPair_succ_new (n : ℕ)
    (edge : Fin 18) :
    xzzFig3MainPair (n + 1) (.inr edge) =
      (xzzMainStepNewVertex (14 + 12 * n)
          (xzzFig3SrcIndex edge).val,
        xzzMainStepNewVertex (14 + 12 * n)
          (xzzFig3DstIndex edge).val) := by
  simp only [xzzFig3MainPair, xzzFig3MainPart,
    xzzFourIteratedGraph, xzzFourSeries,
    xzzFourSwapDevice, xzzFig3Device,
    Function.comp_apply, xzzFig3MainStep_newVertex]

/-- The source-paid append operation prints precisely the semantic
main-chain graph, including its ordered edge occurrences. -/
theorem xzzMainStepNumericCode_eq_semantic (n : ℕ) :
    xzzMainStepNumericCode (xzzFig3MainNumericCode n) =
      xzzFig3MainNumericCode (n + 1) := by
  unfold xzzMainStepNumericCode xzzFig3MainNumericCode
  congr 1
  change (List.ofFn (fun ordinal : Fin (19 + 18 * n) =>
      xzzFig3MainPair n ((xzzFig3MainEdgeIndex n).symm ordinal))).map
      (fun pair => (xzzMainStepOldVertex pair.1,
        xzzMainStepOldVertex pair.2)) ++
      List.ofFn (fun edge : Fin 18 =>
        (xzzMainStepNewVertex (14 + 12 * n) (xzzFig3SrcIndex edge).val,
          xzzMainStepNewVertex (14 + 12 * n) (xzzFig3DstIndex edge).val)) =
      List.ofFn (fun ordinal : Fin (19 + 18 * (n + 1)) =>
        xzzFig3MainPair (n + 1)
          ((xzzFig3MainEdgeIndex (n + 1)).symm ordinal))
  rw [← List.ofFn_comp', ← List.ofFn_fin_append]
  congr 1
  funext ordinal
  refine Fin.addCases (fun old => ?_) (fun new => ?_) ordinal
  · have hindex :
        ((xzzFig3MainEdgeIndex (n + 1)).symm
          (Fin.castAdd 18 old)) =
          .inl ((xzzFig3MainEdgeIndex n).symm old) := by
      apply (xzzFig3MainEdgeIndex (n + 1)).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      rw [xzzFig3MainEdgeIndex_succ_old]
      simp
    simpa only [Fin.append_left, hindex] using
      (xzzFig3MainPair_succ_old n
        ((xzzFig3MainEdgeIndex n).symm old)).symm
  · have hindex :
        ((xzzFig3MainEdgeIndex (n + 1)).symm
          (Fin.natAdd (19 + 18 * n) new)) = .inr new := by
      apply (xzzFig3MainEdgeIndex (n + 1)).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      rw [xzzFig3MainEdgeIndex_succ_new]
      simp
    simpa only [Fin.append_right, hindex] using
      (xzzFig3MainPair_succ_new n new).symm

end SymPlGH.Bridge
