module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOneSignature
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordCanonicalMap
public import SymPlGH.Source.Map.MapPairChordGenericPlanarity

/-!
# Physical same-face binary double-one insertion

The one named right binary resource is attached by the repository's
literal two-edge pair path. Its two selected old left corners must
be distinct and lie on one face. This module isolates the complete
planarity certificate from the separate scalar and XOR value law.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Source

/-- The generic pair-chord RawCode is planar when the two named old
left corners are on one face of the original canonical incidence map. -/
theorem caiFuPairChordRawCode_isPlane
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (sites : PairChordSelectedRows base)
    (hsameFace :
      let host := toMapCode base (canonicalRotation base hleft hright)
      (host.facePermutation
        ((isPlane_iff_canonicalMapIsPlanar_of_incidence
          base hleft hright).mp hplane).1).SameCycle
        (host.rotation (sites.secondCorner
          (canonicalRotation base hleft hright)))
        (host.rotation (sites.firstCorner
          (canonicalRotation base hleft hright)))) :
    sites.rawCode.IsPlane := by
  apply (isPlane_iff_canonicalMapIsPlanar_of_incidence
    sites.rawCode (sites.leftIncidence hleft)
      (sites.rightIncidence hright)).mpr
  rw [sites.rawCanonicalMap_eq_joinedCanonical hleft hright]
  let host := toMapCode base (canonicalRotation base hleft hright)
  change (host.pairChordJoinedMap
    (sites.firstCorner (canonicalRotation base hleft hright))
    (sites.secondCorner (canonicalRotation base hleft hright))).IsPlanar
  exact host.pairChordJoinedMap_isPlanar
    ((isPlane_iff_canonicalMapIsPlanar_of_incidence
      base hleft hright).mp hplane)
    (sites.firstCorner (canonicalRotation base hleft hright))
    (sites.secondCorner (canonicalRotation base hleft hright))
    (sites.firstCorner_ne_secondCorner
      (canonicalRotation base hleft hright) hleft).symm
    hsameFace

/-- Change only the new right binary row's label to the final label
of an explicitly enlarged fixed right language. Old rows do not
contain the two fresh edge IDs. -/
noncomputable def caiFuDoubleOnePairChordCode
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) : RawCode := by
  classical
  exact
  sites.rawCode.mapRowLabels (fun row => row.label)
    (fun row =>
      if row.ports =
        [pairChordFirstEdge base, pairChordSecondEdge base]
      then binaryLabel else row.label)

/-- No old right row can be mistaken for the newly inserted binary
row when its label is changed. -/
theorem caiFuPairChordOldRightPorts_ne_fresh
    (base : RawCode) (row : Row base.edgeCount) :
    row.ports.map (pairChordOldEdge base) ≠
      [pairChordFirstEdge base, pairChordSecondEdge base] := by
  intro heq
  have hmem : pairChordFirstEdge base ∈
      row.ports.map (pairChordOldEdge base) := by
    rw [heq]
    simp
  obtain ⟨edge, _, himage⟩ := List.mem_map.mp hmem
  have hval := congrArg Fin.val himage
  simp [pairChordOldEdge, pairChordFirstEdge] at hval
  omega

/-- The new code appends exactly one labelled right binary row;
all old right rows preserve their labels and port order. -/
theorem caiFuDoubleOnePairChordCode_right
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) :
    (caiFuDoubleOnePairChordCode base sites binaryLabel).right =
      base.right.map (Row.mapEdges (pairChordOldEdge base)) ++
        [{ label := binaryLabel,
           ports := [pairChordFirstEdge base,
             pairChordSecondEdge base] }] := by
  classical
  simp [caiFuDoubleOnePairChordCode, PairChordSelectedRows.rawCode,
    RawCode.mapRowLabels, List.map_append, List.map_map,
    Function.comp_def, Row.mapEdges, Row.mapLabel,
    caiFuPairChordOldRightPorts_ne_fresh]

/-- Inserting the double-one pair chord keeps the left rows of the selected base code. -/
theorem caiFuDoubleOnePairChordCode_left
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) :
    (caiFuDoubleOnePairChordCode base sites binaryLabel).left =
      sites.rawCode.left := by
  classical
  simp [caiFuDoubleOnePairChordCode, RawCode.mapRowLabels,
    Row.mapLabel]
  rfl

end SymPlGH.Bridge
