module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRawRoundtrip
/-!
# Physical rotation acceptance after one pair chord

The two fresh scope IDs are inserted once, into the named distinct
variable rows. Old IDs retain their row membership. The source scope
scan and the enlarged raw code's unit left incidence imply acceptance
of the standard physical rotation checker.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

private theorem physicalRotationIds_eq_flatten
    (rows : List (List ℕ)) :
    (nestedFramedPositions rows).map (fun triple => triple.2.2) =
      rows.flatten := by
  rw [nestedFramedPositions, List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_mapIdx]
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp

private theorem rawLeftRows_flatten (raw : RawCode) :
    (raw.left.map (fun row => row.ports.map Fin.val)).flatten =
      (sidePorts raw.left).map Fin.val := by
  simp [sidePorts, List.flatMap_def, List.map_flatten, List.map_map,
    Function.comp_def]

end SymPlGH.Bridge
