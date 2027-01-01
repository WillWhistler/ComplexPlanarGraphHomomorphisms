module

public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.SeedCurry

/-!
# The seed of the corner at a position (in the proof of Lemma 15.16)

See Lemma 15.16 (the seed `v : K → W`, an isometry of bimodules), and Lemma 15.16 and its proof
(`M := pW`; the normalised seed
`p v : pK → pWp` lies in the corner, and `c_p` fixes the seed line).

For a position `p` and the cut wire `M = pW`, split from `W` by an isometry `ι : M → W` with range
projection the left action of `p`:

* `unitLeft_unit`: on the unit, the left action of `p` is `p`;
* `position_M_supp`: `p` acts on `M` as the identity on the left;
* `position_v_norm`, `position_v_supp`: the cut seed `v ι^*` of an isometric seed `v` of `W`
  satisfies `(v ι^*)(v ι^*)^* = p` and `p (v ι^*) = v ι^*`;
* `positionSplit_unitRight`: the corner `p calA` is supported on the right by `p`;
* `SeedData.ofPositions`: the seed data of the descended probe from the cut seed, its rank-one
  state (`EndAlgebra.seedState`) and the fixing of that state by the S-host (Proof Step 4).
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

/-- Left action of a unit endomorphism on the unit object is the endomorphism itself. -/
theorem unitLeft_unit (p : 𝟙_ C ⟶ 𝟙_ C) : unitLeft p (𝟙_ C) = p := by
  unfold unitLeft
  rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **`p` is the identity on the cut wire.** -/
theorem position_M_supp (p : 𝟙_ C ⟶ 𝟙_ C) {W M : C} (ι : M ⟶ W) (iso : ι ≫ d.adjoint ι = 𝟙 M)
    (range : d.adjoint ι ≫ ι = unitLeft p W) : unitLeft p M = 𝟙 M := by
  calc unitLeft p M = unitLeft p M ≫ ι ≫ d.adjoint ι := by rw [iso, Category.comp_id]
    _ = ι ≫ (d.adjoint ι ≫ ι) ≫ d.adjoint ι := by
        rw [← Category.assoc, unitLeft_natural, range, Category.assoc]
    _ = 𝟙 M := by rw [← Category.assoc, ← Category.assoc, iso, Category.id_comp, iso]

/-- For an isometric seed and an inclusion with range the position, the cut seed has norm the
    position. -/
theorem position_v_norm (p : 𝟙_ C ⟶ 𝟙_ C) {W M : C} (ι : M ⟶ W)
    (range : d.adjoint ι ≫ ι = unitLeft p W) (v : 𝟙_ C ⟶ W) (hv : v ≫ d.adjoint v = 𝟙 _) :
    (v ≫ d.adjoint ι) ≫ d.adjoint (v ≫ d.adjoint ι) = p := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc (d.adjoint ι), range,
    ← Category.assoc, ← unitLeft_natural, Category.assoc, hv, Category.comp_id, unitLeft_unit]

/-- The cut seed is supported on the position. -/
theorem position_v_supp (p : 𝟙_ C ⟶ 𝟙_ C) {W M : C} (ι : M ⟶ W) (iso : ι ≫ d.adjoint ι = 𝟙 M)
    (range : d.adjoint ι ≫ ι = unitLeft p W) (v : 𝟙_ C ⟶ W) :
    p ≫ v ≫ d.adjoint ι = v ≫ d.adjoint ι := by
  conv_lhs => rw [← unitLeft_unit p, ← Category.assoc, unitLeft_natural, ← range]
  simp only [Category.assoc]
  rw [iso, Category.comp_id]

/-- **The corner `p calA` is supported on the right by `p`.** -/
theorem positionSplit_unitRight (Z : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hp : UnitCommutes p Z.obj) {E : C} (j : E ⟶ Z.obj) (iso : j ≫ d.adjoint j = 𝟙 E)
    (range : d.adjoint j ≫ j = unitLeft p Z.obj) : unitRight p E = 𝟙 E := by
  calc unitRight p E = unitRight p E ≫ j ≫ d.adjoint j := by rw [iso, Category.comp_id]
    _ = j ≫ (d.adjoint j ≫ j) ≫ d.adjoint j := by
        rw [← Category.assoc, unitRight_natural, ← unitLeft_eq_unitRight hp, range,
          Category.assoc]
    _ = 𝟙 E := by rw [← Category.assoc, ← Category.assoc, iso, Category.id_comp, iso]

/-- **The seed data at a position** (in the proof of Lemma 15.16): the cut seed `v ι^*` of an isometric
seed `v` of `W`, its rank-one state, fixed by the S-host. -/
def EndAlgebra.FrobeniusProbe.SeedData.ofPositions {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake}
    (X : A.FrobeniusProbe hl hs) (p : 𝟙_ C ⟶ 𝟙_ C) {W : C} (ι : A.M ⟶ W)
    (iso : ι ≫ d.adjoint ι = 𝟙 A.M) (range : d.adjoint ι ≫ ι = unitLeft p W)
    (v : 𝟙_ C ⟶ W) (hv : v ≫ d.adjoint v = 𝟙 _)
    (fixed : EndAlgebra.FixesState X.c (A.seedState (v ≫ d.adjoint ι)))
    (D_supp : unitRight p X.DF.obj = 𝟙 X.DF.obj) : X.SeedData where
  p := p
  v := v ≫ d.adjoint ι
  sv := A.seedState (v ≫ d.adjoint ι)
  v_norm := position_v_norm p ι range v hv
  v_supp := position_v_supp p ι iso range v
  sv_act := EndAlgebra.stateAct_seedState _ hs
  sv_fixed := fixed
  D_supp := D_supp

end SymPlGH.Evaluation.Odd.Chains
