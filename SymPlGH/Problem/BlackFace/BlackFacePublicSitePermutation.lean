module

public import SymPlGH.Problem.BlackFace.BlackFacePublicSiteRows
public import SymPlGH.Source.Map.MapPermutations

/-!
# Physical successor in each printed site row

The numbered site row follows the inverse public rotation. The
black angle at a dart lies between that dart and the next site
dart in the printed order, which is the opposite of its previous
dart in the corresponding face walk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement
open SymPlGH.Source
open SymPlGH.Medial PlanarHom.PlanarityLRRealization PlanarHom.PlanarityLRConstraints
open PlanarHom.RadialPotts.Assembly

private theorem formPerm_numberedReverse
    {V E A : Type*} {G : PlanarHom.MultiGraph V E}
    [DecidableEq (PlanarHom.MultiGraph.Kasteleyn.Dart E)] [DecidableEq A]
    (rows : RotationRows G) (number : PlanarHom.MultiGraph.Kasteleyn.Dart E ≃ A)
    (v : V) (d : A) (host : (G.dartPair (number.symm d)).1 = v) :
    ((rows.row v).reverse.map number).formPerm d = (number.permCongr rows.rotation).symm d := by
  let packed := number.symm d
  have inOriginal : packed ∈ rows.row v := (rows.mem v packed).mpr host
  have named : number packed = d := number.apply_symm_apply d
  have read := map_formPerm_apply number number.injective _
    (List.nodup_reverse.mpr (rows.nodup v)) (List.mem_reverse.mpr inOriginal)
  have inverse : (rows.row v).reverse.formPerm packed = rows.rotation.symm packed := by
    rw [List.formPerm_reverse,← host]
    rfl
  change ((rows.row v).reverse.map number).formPerm d = number (rows.rotation.symm packed)
  rw [← named,read,inverse]

set_option maxHeartbeats 650000 in
/-- The actual printed site order follows the inverse public rotation
at each dart incident with that original site. -/
theorem publicSiteDartRow_formPerm (input : PlaneGraphInput) (v : Fin input.val.vertices)
    (well : (publicBoundaryDiscMap input).WellFormed) (d : Fin (publicBoundaryDiscMap input).dartCount)
    (host : publicBoundaryDiscHost input d = v) :
    (publicSiteDartRow input v).formPerm d =
      ((publicBoundaryDiscMap input).rotationPermutation well).symm d := by
  let g := input.val.toPlanarHomMixedCode
  let valid := input.val.toPlanarHomMixedCode_valid (Classical.choose input.property)
  let rows := directRotationRows g valid (decideAligned g).2
  let number : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length) ≃
      Fin (publicBoundaryDiscMap input).dartCount := dartIndexEquiv g.edges.length
  let publicRotation := (publicBoundaryDiscMap input).rotationPermutation well
  have conjugated : publicRotation = number.permCongr rows.rotation := Equiv.ext (fun _ => rfl)
  have printed : publicSiteDartRow input v = (rows.row v).reverse.map number := rfl
  change (publicSiteDartRow input v).formPerm d = publicRotation.symm d
  exact (congrArg (fun row : List (Fin (publicBoundaryDiscMap input).dartCount) => row.formPerm d) printed).trans
    ((formPerm_numberedReverse rows number v d host).trans
      (congrArg (fun r : Equiv.Perm (Fin (publicBoundaryDiscMap input).dartCount) => r.symm d) conjugated.symm))

end SymPlGH.Record
