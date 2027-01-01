module

public import SymPlGH.Problem.Planar.PlanarThreeColouringPrismPhysicalCoreMap
public import SymPlGH.Problem.Planar.PlanarThreeColouringFacePairDuplicator
public import SymPlGH.Source.Map.MapDisjointSumJoin
public import SymPlGH.Source.Map.MapVertexCornerJoin

/-!
# Full physical prism with two dark frame-pair sectors

The 306-dart two-converter core has one dark ordered pair on its outer
face. A 24-dart three-pair wheel is attached at that pair with reversed
wheel port order: core black joins wheel port `2`, and core gray joins
wheel port `0`. The remaining two wheel pairs become two distinct dark
outer-face resources, matching Figure 17's left and bottom sectors.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- The first join of a face-pair duplicator to the prism core. -/
def prismFullFirstJoin : MapCode :=
  (prismPhysicalCoreCode.disjointSum facePairDuplicatorCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨110, by decide⟩ : Fin 306)))
    (finSumFinEquiv (Sum.inr (⟨1, by decide⟩ : Fin 24)))

/-- The first join of the full prism is plane. -/
theorem prismFullFirstJoin_isPlane : prismFullFirstJoin.IsPlane := by
  exact prismPhysicalCoreCode.disjointSum_joinVertexCorners_isPlane
    facePairDuplicatorCode prismPhysicalCoreCode_isPlane
      facePairDuplicatorCode_isPlane
        ⟨110, by decide⟩ ⟨1, by decide⟩

/-- Second, identify the gray vertices at core site `62` and wheel
site `11`; these sites target the same remaining face after the first
attachment. No edge or dart is added. -/
def prismPhysicalFullCode : MapCode :=
  prismFullFirstJoin.joinVertexCorners
    ⟨62, by decide⟩ ⟨317, by decide⟩

set_option maxHeartbeats 500000 in
/-- The two sites of the second join lie at different vertices. -/
theorem prismPhysicalFullSecond_sites_separate :
    ¬(prismFullFirstJoin.rotationPermutation
      prismFullFirstJoin_isPlane.1).SameCycle
        (⟨62, by decide⟩ : Fin prismFullFirstJoin.dartCount)
          ⟨317, by decide⟩ := by
  decide

/-- The full prism map has 330 darts. -/
theorem prismPhysicalFullCode_dartCount :
    prismPhysicalFullCode.dartCount = 330 := by rfl

/-- The full prism map is plane. -/
theorem prismPhysicalFullCode_isPlane :
    prismPhysicalFullCode.IsPlane := by
  apply prismFullFirstJoin.joinVertexCorners_isPlane
    prismFullFirstJoin_isPlane
      ⟨62, by decide⟩ ⟨317, by decide⟩
  · exact prismPhysicalFullSecond_sites_separate
  · decide

end SymPlGH.Problem
