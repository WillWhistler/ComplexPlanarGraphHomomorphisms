module

public import SymPlGH.Core.PhaseExponentReplacementHom
public import PlanarHom.ProductCompatibility

/-!
# Product interpolation from a homomorphism on nonzero entries

The zero positions of a source table need no multiplicative lift.
On its nonzero positions, a lift into a subgroup of units followed by
a group homomorphism supplies the product-collision condition used by
fixed-language interpolation.
-/

@[expose] public section

namespace SymPlGH

variable {I K : Type} [Field K]

/-- A supported group homomorphism gives product maps. -/
theorem hasProductMaps_of_supportedGroupHom
    (A B : I → K) (G : Subgroup Kˣ)
    (entry : I → G)
    (hentry : ∀ i, A i ≠ 0 → ((entry i).val : K) = A i)
    (image : G →* Kˣ)
    (himage : ∀ i, A i ≠ 0 → ((image (entry i) : Kˣ) : K) = B i) :
    PlanarHom.ProductCompatibility.HasProductMaps A B := by
  apply PlanarHom.ProductCompatibility.hasProductMaps_of_compatible
  intro xs ys hlen hxs hys hsource
  have hsourceProd (word : List I)
      (hnz : ∀ i ∈ word, A i ≠ 0) :
      ((word.map entry).prod.val : K) = (word.map A).prod := by
    rw [subgroupUnitListProd_val]
    apply congrArg List.prod
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i hi
    exact hentry i (hnz i hi)
  have hgroup : (xs.map entry).prod = (ys.map entry).prod := by
    apply Subtype.ext
    apply Units.val_injective
    exact (hsourceProd xs hxs).trans
      (hsource.trans (hsourceProd ys hys).symm)
  have htargetProd (word : List I)
      (hnz : ∀ i ∈ word, A i ≠ 0) :
      ((image (word.map entry).prod : Kˣ) : K) =
        (word.map B).prod := by
    rw [map_list_prod, unitListProd_val]
    apply congrArg List.prod
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i hi
    exact himage i (hnz i hi)
  calc
    (xs.map B).prod = ((image (xs.map entry).prod : Kˣ) : K) :=
      (htargetProd xs hxs).symm
    _ = ((image (ys.map entry).prod : Kˣ) : K) := by rw [hgroup]
    _ = (ys.map B).prod := htargetProd ys hys

end SymPlGH
