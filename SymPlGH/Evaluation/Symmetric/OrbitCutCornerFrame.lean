module

public import SymPlGH.Evaluation.Symmetric.OrbitCutCornerFermion
public import SymPlGH.Evaluation.Symmetric.CornerCompressMaps
public import SymPlGH.Evaluation.Symmetric.FermionSuperPointsSplit
public import SymPlGH.Evaluation.Symmetric.LabelIsometry
public import SymPlGH.Evaluation.Symmetric.OrbitCutLength
public import SymPlGH.Evaluation.Symmetric.FermionMovePointFree
public import SymPlGH.Evaluation.Symmetric.FermionNeutralCutLift
public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterCount

/-!
# Super points at the corner of the selected unit point

See Lemma 17.16. The corner `K′` of the
pointed cut category at the selected unit point has a scalar-simple unit (`orbitCutCorner_unit_scalarSimple`). Arrows
of `K′` with zero square vanish (`orbitCutCorner_faithful`, from the labels of the pointed cut category); squares of
arrows out of the unit of `K′` are nonnegative, read at the selected point through a roster cut
(`orbitCutCorner_unit_pos`), and so are those out of the compressed fermion, through its unitary square. The
compressed fermion has no points (`cornerFermion_point_eq_zero`). So the compression of a sector resolved by the unit
and the fermion, included isometrically into an object whose product and unit it absorbs, carries super points of the
compressed object resolving the compressed range projection, for the compressed product and unit
(`exists_cornerSuperPoints`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Words

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal
attribute [local instance] Corner.monoidal

local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DK" => Corner.dagger (d := Dq) (o := orbitCutPoint S)

/-- The fact `UnitProj (Dq) (orbitCutPoint S)`. -/
local instance orbitCutCornerFrameFact : Fact (UnitProj (Dq) (orbitCutPoint S)) := orbitCutPoint_fact S

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

include squares in
/-- **Arrows of the corner with zero square vanish.** -/
theorem orbitCutCorner_faithful {Y Z : OrbitCutCorner S} (g : Y ⟶ Z) (hg : g ≫ (DK).adjoint g = 0) : g = 0 := by
  let := S.finiteLabels
  obtain ⟨-, Lab, -, -, ⟨P⟩⟩ := orbitCut_pointedLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point squares
  apply ObjectProperty.hom_ext
  exact P.eq_zero_of_comp_adjoint g.hom (congrArg (fun k => k.hom) hg)

include squares in
/-- **Squares of arrows out of the unit of the corner are nonnegative**: read at the selected point through a
roster cut. -/
theorem orbitCutCorner_unit_pos (Y : OrbitCutCorner S) (g : 𝟙_ (OrbitCutCorner S) ⟶ Y) (c : ℂ)
    (hg : g ≫ (DK).adjoint g = c • 𝟙 _) : 0 ≤ c.re := by
  let := S.finiteLabels
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  obtain ⟨r, hr⟩ := Ordinary.Palette.exists_rosterLeftPoint_base S
  obtain ⟨t, ht, he⟩ := orbitCutRead_square_left S squares r
    ((DOC).adjoint (unitι (orbitCutPoint S)) ≫ g.hom)
  have hu := unitι_square_underlying g c hg
  change (completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point).read (DaggerKaroubi.underlying _ (((DOC).adjoint (unitι (orbitCutPoint S)) ≫
      g.hom) ≫ (DOC).adjoint ((DOC).adjoint (unitι (orbitCutPoint S)) ≫ g.hom))) r.1.as.val = t at he
  have hr' : r.1.as.val = ⟨S.point, MulAction.mem_orbit_self S.point⟩ := hr
  rw [hu, map_smul, hr'] at he
  have hc : c = (t : ℂ) := by
    have h1 := UnitPointChart.read_point (completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) ⟨S.point, MulAction.mem_orbit_self S.point⟩
      ⟨S.point, MulAction.mem_orbit_self S.point⟩
    simp only [↓reduceIte] at h1
    change c • (completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point).read (orbitCutPoint S) ⟨S.point, MulAction.mem_orbit_self S.point⟩ = (t : ℂ) at he
    rw [orbitCutPoint, h1, smul_eq_mul, mul_one] at he
    exact he
  rw [hc, Complex.ofReal_re]
  exact ht

/-- **The compressed fermion has no points.** -/
theorem cornerFermion_point_eq_zero {squares' : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}
    (cf : CutFermion S squares') (g : 𝟙_ (OrbitCutCorner S) ⟶ cornerFermion S cf) : g = 0 := by
  have hk : (DOC).adjoint (unitι (orbitCutPoint S)) ≫ g.hom ≫ cmpι (orbitCutPoint S) cf.obj = 0 :=
    cf.move.point_eq_zero _
  apply ObjectProperty.hom_ext
  exact eq_zero_of_conj_isometries (unitι (orbitCutPoint S)) (cmpι (orbitCutPoint S) cf.obj) g.hom unitι_iso
    (cmpι_iso _) hk

/-- The compressed unit of the pointed cut category is the unit of the corner. -/
def cmpUnitIso : cmp (orbitCutPoint S) (𝟙_ (OC)) ≅ 𝟙_ (OrbitCutCorner S) where
  hom := cmpUnitMap (d := Dq) (orbitCutPoint S)
  inv := (DK).adjoint (cmpUnitMap (d := Dq) (orbitCutPoint S))
  hom_inv_id := (cmpUnitMap_unitary (d := Dq) (o := orbitCutPoint S)).1
  inv_hom_id := (cmpUnitMap_unitary (d := Dq) (o := orbitCutPoint S)).2

/-- The compressed labels of a sector resolved by the unit and the fermion. -/
def cornerLabelIso (cf : CutFermion S squares) : ∀ b : Bool,
    cmp (orbitCutPoint S) (if b then cf.obj else 𝟙_ (OC)) ≅
      (if b then cornerFermion S cf else 𝟙_ (OrbitCutCorner S))
  | true => Iso.refl _
  | false => cmpUnitIso S

include squares in
/-- **Super points at the corner of the selected unit point** (Lemma 17.16): a sector `N` of the
pointed cut category resolved by the unit and a braided fermion, included isometrically by `ι` into an object `W`
whose product `μ` and unit `η` it absorbs, compresses to a sector carrying super points of the compressed object,
resolving the compressed range projection, for the compressed product and unit; every point of the compressed range
is a scalar combination of them. -/
theorem exists_cornerSuperPoints (cf : CutFermion S squares) (hb : cf.Braided) {NO W : OC}
    (rO : FiniteResolution (fun b : Bool => if b then cf.obj else 𝟙_ (OC)) NO)
    (ι : NO ⟶ W) (hι : ι ≫ (DOC).adjoint ι = 𝟙 NO) (μ : W ⊗ W ⟶ W) (η : 𝟙_ (OC) ⟶ W)
    (hmul : (ι ⊗ₘ ι) ≫ μ ≫ (DOC).adjoint ι ≫ ι = (ι ⊗ₘ ι) ≫ μ) (hunit : η ≫ (DOC).adjoint ι ≫ ι = η) :
    ∃ (m m' : ℕ) (U : Fin m → (𝟙_ (OrbitCutCorner S) ⟶ cmp (orbitCutPoint S) W))
      (V : Fin m' → (cornerFermion S cf ⟶ cmp (orbitCutPoint S) W))
      (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
      SuperPoints (DK) (cornerFermionSquare S cf hb)
        ((DK).adjoint (cmpMap (orbitCutPoint S) ι) ≫ cmpMap (orbitCutPoint S) ι) U V
        (cmpMul (orbitCutPoint S) μ) (cmpUnit (orbitCutPoint S) η) M e ∧
      (∀ x : 𝟙_ (OrbitCutCorner S) ⟶ cmp (orbitCutPoint S) W,
        x ≫ (DK).adjoint (cmpMap (orbitCutPoint S) ι) ≫ cmpMap (orbitCutPoint S) ι = x →
          ∃ a : Fin m → ℂ, x = ∑ k, a k • U k) ∧
      (∀ y : cornerFermion S cf ⟶ cmp (orbitCutPoint S) W,
        y ≫ (DK).adjoint (cmpMap (orbitCutPoint S) ι) ≫ cmpMap (orbitCutPoint S) ι = y →
          ∃ b : Fin m' → ℂ, y = ∑ k, b k • V k) := by
  have hA := orbitCutCorner_unit_scalarSimple S
  have hB : ScalarSimple (cornerFermion S cf) := InvertibleLabel.scalarSimple_of_tensorInverse
    ⟨cornerFermion S cf, cornerFermionSquare S cf hb, cornerFermionSquare S cf hb⟩ hA
  have hAB := cornerFermion_point_eq_zero S cf
  have hBA : ∀ g : cornerFermion S cf ⟶ 𝟙_ (OrbitCutCorner S), g = 0 :=
    eq_zero_of_adjoint_pointFree (DK) hAB
  have posA := orbitCutCorner_unit_pos S squares
  have rc := finiteResolution_cmp rO (cornerLabelIso S squares cf)
  exact exists_superPoints_of_resolution hA hB hAB hBA posA
    (fun Y g hg => orbitCutCorner_faithful S squares g hg)
    (pos_of_square (cornerFermionSquare S cf hb) (cornerFermionSquare_unitary S cf hb) posA)
    (fun Y g hg => orbitCutCorner_faithful S squares g hg) (cornerFermionSquare S cf hb) rc
    (cmpMap (orbitCutPoint S) ι) (cmpMap_isometry hι) (cmpMul (orbitCutPoint S) μ)
    (cmpUnit (orbitCutPoint S) η) (cmpMul_absorb ι μ hmul) (cmpUnit_absorb ι η hunit)

end SymPlGH.Evaluation.Symmetric
