module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTraceRead
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamGraph
public import SymPlGH.Problem.BlackFace.BlackFaceScaledTrace

/-!
# Recover the original trace scaling from native wire traces

Each original face has one cap per visit. The scale
decoder accepts the same scale for the product and counit.
Over all faces this contributes one cap scale per original edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

private theorem well :
    (publicBlockFaceMap input).WellFormed :=
  let g := input.toOrdinaryInput
  (g.val.computedMap_isPlanar (Classical.choose g.property) (Classical.choose_spec g.property)).1

private abbrev width := checkerboardNativeFaceWidth input seed

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false)) (leaf : R.PortCurrent)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + if j = 0 then leaf else -leaf))
    (scale : P.field.K)
    (read : ∀ x y : Fin l, cap.tensor ![.inl x,.inl y] = scale * (if x = y then 1 else 0))
    (basis : Domain d ≃ Fin l × Fin l)

end SymPlGH.Record
