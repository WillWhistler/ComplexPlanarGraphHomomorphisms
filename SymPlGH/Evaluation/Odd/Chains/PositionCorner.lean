module

public import SymPlGH.Evaluation.Odd.Chains.PassageCornerProbe
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge

/-!
# The S-host corner at a position of the reference (in the proof of Lemma 15.16)

See Lemma 15.16 and its proof (`F(Z_R)` is the sum over the right positions `j` of the `E_(z^R_j)`, since the
off-diagonal right labels vanish on `F(Z_R)`, `z^R` being central in `N'` and `z_c` central in `calA`; and the
`p`-corner of `F(c^S)` is a passage of `P_p := p calA` through `E_p`), with Theorem 15.11.

The positions are endomorphisms `p` of the unit, acting on an object `X` on the left
(`unitLeft p X`) and on the right (`unitRight p X`). In every monoidal category the left action on
the right factor of `X ⊗ Y` is the right action on the left factor (`whiskerLeft_unitLeft`), the
left action on `X ⊗ Y` is the left action on `X` (`unitLeft_whiskerRight`), and every map commutes
with the actions (`unitLeft_natural`). Hence, for a position `p` that commutes with two Frobenius
algebras `Z` (the host `F(Z_R)`) and `calA` (`UnitCommutes`):

* the range of `p` on a Frobenius algebra is a central corner (`positionSplit`): a special dagger
  Frobenius algebra `p calA` with the compressed product (`positionSplit_kmul`, `_kunit`);
* every passage `c` of `Z` through `calA` commutes with the two corner projections
  (`position_commZ`, `position_commD`): no separate naturality of the host for the positions is
  needed;
* `HostCorner.ofPositions`: the S-host corner data from the host `Z`, the splitting `s` of its
  `p`-corner onto `E = M Mᵛ` (multiplicative and unital), the passage `c` with its product and unit
  squares for `Z` and for `calA`, and a splitting `k` of `p calA`.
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

section Monoidal

/-- **The left action on the right factor is the right action on the left factor.** -/
theorem whiskerLeft_unitLeft (z : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    X ◁ unitLeft z Y = unitRight z X ▷ Y := by
  simp only [unitLeft, unitRight, whiskerLeft_comp, comp_whiskerRight]
  monoidal

/-- **The left action on a tensor product is the left action on its left factor.** -/
theorem unitLeft_whiskerRight (z : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    unitLeft z X ▷ Y = unitLeft z (X ⊗ Y) := by
  simp only [unitLeft, comp_whiskerRight]
  monoidal

/-- A unit endomorphism commuting with `X` acts equally on the left and the right of `X`. -/
theorem unitLeft_eq_unitRight {z : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : UnitCommutes z X) :
    unitLeft z X = unitRight z X := h

end Monoidal

/-- **The range of a commuting position on a Frobenius algebra is a central corner.** -/
def positionSplit (Z : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C) (hp : UnitCommutes p Z.obj) {E : C}
    (j : E ⟶ Z.obj) (iso : j ≫ d.adjoint j = 𝟙 E) (range : d.adjoint j ≫ j = unitLeft p Z.obj) :
    CentralSplit Z where
  E := E
  j := j
  iso := iso
  central_left := by
    rw [range, unitLeft_whiskerRight, unitLeft_natural]
  central_right := by
    rw [range, whiskerLeft_unitLeft, ← unitLeft_eq_unitRight hp, unitLeft_whiskerRight,
      unitLeft_natural]

/-- The isometry `j` onto the corner at `p` carries the corner multiplication to the multiplication
    of `Z`. -/
theorem positionSplit_kmul (Z : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C) (hp : UnitCommutes p Z.obj)
    {E : C} (j : E ⟶ Z.obj) (iso : j ≫ d.adjoint j = 𝟙 E)
    (range : d.adjoint j ≫ j = unitLeft p Z.obj) :
    (j ▷ E) ≫ (Z.obj ◁ j) ≫ Z.mul = (positionSplit Z p hp j iso range).retract.alg.mul ≫ j := by
  change _ = ((j ▷ E) ≫ (Z.obj ◁ j) ≫ Z.mul ≫ d.adjoint j) ≫ j
  have hjp : j ≫ (d.adjoint j ≫ j) = j := by rw [← Category.assoc, iso, Category.id_comp]
  have c := (positionSplit Z p hp j iso range).central_left
  change ((d.adjoint j ≫ j) ▷ Z.obj) ≫ Z.mul = Z.mul ≫ (d.adjoint j ≫ j) at c
  simp only [Category.assoc]
  rw [← c]
  conv_rhs => rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, hjp]

/-- The unit of the corner at `p`, followed by `j`, is the unit of `Z` cut by the range projection
    of `j`. -/
theorem positionSplit_kunit (Z : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C) (hp : UnitCommutes p Z.obj)
    {E : C} (j : E ⟶ Z.obj) (iso : j ≫ d.adjoint j = 𝟙 E)
    (range : d.adjoint j ≫ j = unitLeft p Z.obj) :
    (positionSplit Z p hp j iso range).retract.alg.unit ≫ j = Z.unit ≫ (d.adjoint j ≫ j) := by
  change (Z.unit ≫ d.adjoint j) ≫ j = _
  rw [Category.assoc]

/-- **A passage commutes with the position on the passing object** (commD). -/
theorem position_commD {Zh D' : C} (c : Zh ⊗ D' ⟶ D' ⊗ Zh) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hZ : UnitCommutes p Zh) {π : D' ⟶ D'} (hπ : π = unitLeft p D') :
    (Zh ◁ π) ≫ c = c ≫ (π ▷ Zh) := by
  rw [hπ, whiskerLeft_unitLeft, ← unitLeft_eq_unitRight hZ, unitLeft_whiskerRight,
    unitLeft_whiskerRight, unitLeft_natural]

/-- **A passage commutes with the position on the passed object** (commZ). -/
theorem position_commZ {Zh D' : C} (c : Zh ⊗ D' ⟶ D' ⊗ Zh) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hD : UnitCommutes p D') {π : Zh ⟶ Zh} (hπ : π = unitLeft p Zh) :
    (π ▷ D') ≫ c = c ≫ (D' ◁ π) := by
  rw [hπ, whiskerLeft_unitLeft, ← unitLeft_eq_unitRight hD, unitLeft_whiskerRight,
    unitLeft_whiskerRight, unitLeft_natural]

/-- **The S-host corner data at a position** (in the proof of Lemma 15.16): the host `Z = F(Z_R)` and
the probe algebra `calA = F(D_L)`, both commuting with the position `p`; the isometry `s` of
`E = M Mᵛ` onto the `p`-corner of `Z`, multiplicative and unital; the passage `c` of `Z` through
`calA` with its product and unit squares for both algebras; an isometry `k` onto `p calA`. -/
def HostCorner.ofPositions (A : EndAlgebra d) (Z : FrobeniusAlgebra d) (cA : FrobeniusAlgebra d)
    (p : 𝟙_ C ⟶ 𝟙_ C) (hpZ : UnitCommutes p Z.obj) (hpA : UnitCommutes p cA.obj)
    (s : A.M ⊗ A.Md ⟶ Z.obj) (sr : s ≫ d.adjoint s = 𝟙 _)
    (srange : d.adjoint s ≫ s = unitLeft p Z.obj)
    (smul : (s ▷ (A.M ⊗ A.Md)) ≫ (Z.obj ◁ s) ≫ Z.mul = A.mul ≫ s)
    (sunit : Z.unit ≫ d.adjoint s = A.unit)
    (c : Passage d Z.obj cA.obj) (c_mul : c.MulNatural Z) (c_unit : c.UnitFlip Z)
    (c_Dmul : (Z.obj ◁ cA.mul) ≫ c.map = (α_ Z.obj cA.obj cA.obj).inv ≫ (c.map ▷ cA.obj) ≫
      (α_ cA.obj Z.obj cA.obj).hom ≫ (cA.obj ◁ c.map) ≫ (α_ cA.obj cA.obj Z.obj).inv ≫
        (cA.mul ▷ Z.obj))
    (c_Dunit : (ρ_ Z.obj).inv ≫ (Z.obj ◁ cA.unit) ≫ c.map = (λ_ Z.obj).inv ≫ (cA.unit ▷ Z.obj))
    {E : C} (k : E ⟶ cA.obj) (kiso : k ≫ d.adjoint k = 𝟙 E)
    (krange : d.adjoint k ≫ k = unitLeft p cA.obj) : HostCorner A where
  Z := Z
  s := s
  sr := sr
  cl := (positionSplit Z p hpZ s sr srange).central_left
  cr := (positionSplit Z p hpZ s sr srange).central_right
  smul := smul
  sunit := sunit
  D' := cA.obj
  c := c
  c_mul := c_mul
  c_unit := c_unit
  DF := (positionSplit cA p hpA k kiso krange).retract.alg
  k := k
  kiso := kiso
  commZ := position_commZ c.map p hpA srange
  commD := position_commD c.map p hpZ krange
  mD' := cA.mul
  uD' := cA.unit
  kmul := positionSplit_kmul cA p hpA k kiso krange
  kunit := positionSplit_kunit cA p hpA k kiso krange
  c_Dmul := c_Dmul
  c_Dunit := c_Dunit

end SymPlGH.Evaluation.Odd.Chains
