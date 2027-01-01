module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafPlaneFromRotation

/-!
# Planarity of the exceptional-site unary-leaf incidence code

The literal encoded RawCode is the selected marker surgery on its
base planar incidence map. Ordinary constraints retain their rows;
selected exceptional ports receive one right unary leaf each.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- The explicit selected-leaf RawCode is planar for any planar base
code with complete incidence. -/
theorem caiFuMixedSelectedLeafCode_isPlane
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1) :
    (caiFuMixedSelectedLeafCode code base exceptionalLabel).IsPlane :=
  caiFuMixedSelectedLeafCode_isPlane_of_left
    code base exceptionalLabel hleft hright hplane
    htargetLeft htargetRight
    (caiFuMixedSelectedLeafLeftRotation_all
      code base exceptionalLabel hleft hright hplane
      htargetLeft htargetRight)

/-- The certified mixed source provides every incidence and plane
hypothesis for the literal exceptional-site RawCode. -/
theorem caiFuMixedSelectedLeafCode_sourceIsPlane
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      P.palette.right.length).IsPlane := by
  let code := input.val.1
  let base := input.val.2
  have hinc := input.incidence_counts P
    (caiFuCor76MixedLanguage P table)
  have hnew := caiFuMixedSelectedLeafCode_sourceIncidence
    P table input
  exact caiFuMixedSelectedLeafCode_isPlane
    code base P.palette.right.length
    hinc.1 hinc.2
    (input.code_is_plane P
      (caiFuCor76MixedLanguage P table))
    hnew.1 hnew.2.1

end SymPlGH.Bridge
