module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafLeftRotation

/-!
# Canonical planar map for the Cai–Fu unary-leaf rewrite

The explicit encoded incidence code has the same complete rotation
and pairing tables as the map obtained by attaching one leaf at each
old left dart. Thus its canonical rotation is planar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- Both complete numeric rotation tables agree, including old and
new darts on both shores. -/
theorem caiFuCor76LeafSchedule_rotationMatches
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1 =
    (markerMapNumericTables
      ((caiFuCor76LeafSchedule base).build base.edgeCount
        (caiFuCor76BaseMap base hleft hright))).1 := by
  apply List.ext_getElem
  · simpa only [markerMapNumericTables, List.length_ofFn] using
      caiFuCor76LeafSchedule_dartCount base hleft hright
  · intro index htargetIndex hbuiltIndex
    have hbound : index <
        (base.edgeCount + base.edgeCount) * 2 := by
      simpa [markerMapNumericTables, caiFuCor76TargetMap,
        caiFuCor76LeafGeometryCode, caiFuCor76LeafCode] using
          htargetIndex
    let edge : Fin (caiFuCor76LeafGeometryCode base).edgeCount :=
      ⟨index / 2, by
        change index / 2 < base.edgeCount + base.edgeCount
        omega⟩
    have hopt :
        (markerMapNumericTables
          (caiFuCor76TargetMap base hleft hright)).1[index]? =
        (markerMapNumericTables
          ((caiFuCor76LeafSchedule base).build base.edgeCount
            (caiFuCor76BaseMap base hleft hright))).1[index]? := by
      by_cases heven : index % 2 = 0
      · have hindex : index = 2 * edge.val := by
          dsimp [edge]
          omega
        rw [hindex]
        exact caiFuCor76LeafLeftRotation_all
          base hleft hright hplane edge
      · have hindex : index = 2 * edge.val + 1 := by
          dsimp [edge]
          omega
        rw [hindex]
        exact caiFuCor76LeafRightRotation_all
          base hleft hright hplane edge
    rw [List.getElem?_eq_getElem htargetIndex,
      List.getElem?_eq_getElem hbuiltIndex] at hopt
    exact Option.some.inj hopt

/-- The canonical map of the explicit encoded incidence code is
literally the map produced by the certified sequence of leaf surgeries. -/
theorem caiFuCor76LeafCode_canonicalMap_eq_schedule
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    caiFuCor76TargetMap base hleft hright =
      (caiFuCor76LeafSchedule base).build base.edgeCount
        (caiFuCor76BaseMap base hleft hright) := by
  apply mapCode_eq_of_markerMapNumericTables
  · exact caiFuCor76LeafSchedule_dartCount base hleft hright
  · apply Prod.ext
    · exact caiFuCor76LeafSchedule_rotationMatches
        base hleft hright hplane
    · exact caiFuCor76LeafSchedule_pairingMatches
        base hleft hright

/-- The explicit unary-leaf incidence code is planar whenever the
source incidence code is planar. -/
theorem caiFuCor76LeafGeometryCode_isPlane
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    (caiFuCor76LeafGeometryCode base).IsPlane := by
  let target := caiFuCor76LeafGeometryCode base
  let targetLeft := caiFuCor76LeafCode_leftIncidence
    base (fun _ => 0) hleft
  let targetRight := caiFuCor76LeafCode_rightIncidence
    base (fun _ => 0) hright
  apply (isPlane_iff_canonicalMapIsPlanar_of_incidence
    target targetLeft targetRight).mpr
  rw [show toMapCode target
      (canonicalRotation target targetLeft targetRight) =
        caiFuCor76TargetMap base hleft hright from rfl]
  rw [caiFuCor76LeafCode_canonicalMap_eq_schedule
    base hleft hright hplane]
  exact caiFuCor76LeafSchedule_builtIsPlanar
    base hleft hright hplane

/-- The actual physical numeric CSP rewrite together with the
explicit enlarged incidence code is a certified fixed-language
planar source. This is the source representation used by the encoded
TM2 query. -/
theorem caiFuCor76LeafCodeForSource_valid
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
    (table : (Fin 3 → Fin 2) → P.K) (imaginary : P.K)
    (choice : Fin 3 → Fin 4) :
    RawPlanarIncidenceValid P
      (caiFuCor76TargetLanguage table imaginary)
      (caiFuCor76PhysicalRawRewrite choice input.val.1,
        caiFuCor76LeafCodeForSource input.val) := by
  let base := input.val.2
  let target := caiFuCor76LeafCodeForSource input.val
  have hinc := input.incidence_counts P
    (caiFuCor76ExceptionalLanguage (K := P.K))
  have htargetInc :
      (∀ edge : Fin target.edgeCount,
        (sidePorts target.left).count edge = 1) ∧
      (∀ edge : Fin target.edgeCount,
        (sidePorts target.right).count edge = 1) := by
    exact ⟨caiFuCor76LeafCode_leftIncidence
      base (fun _ => 0) hinc.1,
      caiFuCor76LeafCode_rightIncidence
        base (fun _ => 0) hinc.2⟩
  have hzero := caiFuCor76LeafCodeForSource_zeroLabels P input
  exact rawPlanarIncidenceValid_of_rightMajor P
    (caiFuCor76TargetLanguage table imaginary)
    (caiFuCor76PhysicalRawRewrite choice input.val.1)
    (caiFuCor76PhysicalRawRewrite_wellFormed
      table imaginary choice input.val.1 input.property.wellFormed)
    target htargetInc.1 htargetInc.2 hzero.1 hzero.2
    (caiFuCor76LeafCode_sourceRightMajor P input (fun _ => 0))
    (caiFuCor76LeafCode_sourceRightPortLengths
      P input choice (fun _ => 0))
    (caiFuCor76LeafCodeForSource_rotationAccepted
      P input choice)
    (caiFuCor76LeafGeometryCode_isPlane
      base hinc.1 hinc.2
        (input.code_is_plane P
          (caiFuCor76ExceptionalLanguage (K := P.K))))

end SymPlGH.Bridge
