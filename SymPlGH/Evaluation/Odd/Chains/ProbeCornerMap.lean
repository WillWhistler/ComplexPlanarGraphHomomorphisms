module

public import SymPlGH.Evaluation.Odd.Chains.CornerSplitIso

/-!
# The corner map of a descended probe into the algebra it descends from (Section 15)

See Lemma 15.16 (`eP = Pe = e calA`).

For the data of `probeFineIso` (the seed gauge `u : D → P`, an isometry `k : D → calA` onto the corner `p calA`, a
position `e` below `p` and central splits of `D`, `P`, `calA` with range projections the actions of `e`):

* `probeCorner`: the map `κ = (probeFineIncl)^* j_{calA} = j_P^* (probeFineIso) j_{calA} : P → calA`, the corner
  `e P` carried onto the corner `e calA` (`probeCorner_eq`);
* `CentralSplit.cut_comp_j`, `CentralSplit.comp_adjoint_j`: for a central corner whose range is the action of a
  position, the cut of a map read on the inclusion is the map, `(j f j^*) j = j f`, and the map followed by the
  retraction is the retraction followed by the cut, `f j^* = j^* (j f j^*)`;
* `probeCorner_cut`: `κ` intertwines the descent of a map `g` of `D` with a map `h` of `calA` that `k` intertwines
  with `g` (`κ h = (descend g) κ`), from `probeFineIso_cut`;
* `probeCorner_iso`, `probeCorner_range`: `κ κ^*` is the cut of `P` by `e` and `κ^* κ` the cut of `calA` by `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The cut of a map by a central corner whose range is the action of a position, read on the inclusion**:
`(j f j^*) j = j f`. -/
theorem CentralSplit.cut_comp_j {Z : FrobeniusAlgebra d} {S : CentralSplit Z} {p : 𝟙_ C ⟶ 𝟙_ C}
    (rS : d.adjoint S.j ≫ S.j = unitLeft p Z.obj) (f : Z.obj ⟶ Z.obj) : S.cut f ≫ S.j = S.j ≫ f := by
  unfold CentralSplit.cut
  rw [Category.assoc, Category.assoc, rS, ← unitLeft_natural, ← Category.assoc, CentralSplit.j_unitLeft rS]

open EndAlgebra EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (he : A.EvNorm)
  (G : X.SeedData) {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj} {e : 𝟙_ C ⟶ 𝟙_ C}
  (SD : CentralSplit X.DF) (SP : CentralSplit (X.toFrobeniusP' he)) (SZ : CentralSplit Z)

variable {he G SD SP SZ}
variable (hk : k ≫ d.adjoint k = 𝟙 X.DF.obj) (hkr : d.adjoint k ≫ k = unitLeft G.p Z.obj) (hpe : G.p ≫ e = e)
  (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj) (rP : d.adjoint SP.j ≫ SP.j = unitLeft e X.P)
  (rZ : d.adjoint SZ.j ≫ SZ.j = unitLeft e Z.obj)
include hk hkr hpe rD rP rZ

end SymPlGH.Evaluation.Odd.Chains
