module

public import SymPlGH.Evaluation.Symmetric.CompletedOrbitInstances
public import SymPlGH.Evaluation.Symmetric.PositiveLabels
public import SymPlGH.Literature.CompactOpeningCompletedCutGroupoid
public import SymPlGH.Literature.CompactOpeningFiniteOrbitPresentation
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Decision.Spaces.Fibres.Ranges

/-!
# The pointed labels of a selected orbit

Lemma 17.16: the pointed presentation of the selected orbit. On
the projection completion of the orbit quotient of a completed palette, the cuts of the chosen
representatives of the finite cut groupoid (`rosterObj`) are pointed labels
(`orbitCut_pointedLabels`): their endomorphisms are scalars (`cut_corner`), nonzero arrows between
two of them identify them (`completedOrbitCutGroupoid_eq_of_nonzero` with
`Arrow.endpoints_of_nonzero`), the squares `u ≫ u†` of arrows out of them are nonnegative multiples
of the identity (`nonnegative_cut_square`, summed over the points of the orbit) and vanish only for
`u = 0` (`completedOrbit_adjointSquare_eq_zero`), the Hom spaces are finite dimensional
(`completedOrbit_finiteDimensionalHom`), and every object is a retract of a finite sum of them
(`completedOrbitCutRoster_resolution`). The orthonormal resolutions are then those of
`PositiveLabels.pointed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
noncomputable local instance orbitLabelsCompletedMonoidal : MonoidalCategory N.Completed :=
  N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitLabelsCompletedPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitLabelsCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
  {A : Type*} [Group A] [Finite A] (L : A → N.Completed) (labelInverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))
  (y : completedUnitSpectrum N) [resolve : HasFiniteLabelResolutions N L]

local notation "J" => completedOrbitIdeal N D dagger L labelInverse unitIso tensorIso y
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "action" => completedUnitAction N D dagger L labelInverse unitIso tensorIso
local notation "chart" => completedOrbitUnitPointChart N D dagger L labelInverse unitIso tensorIso y
local notation "Dq" => completedOrbitMonoidalDagger N D dagger L labelInverse unitIso tensorIso y
local notation "Lq" => completedOrbitCutLabels N D dagger L labelInverse unitIso tensorIso y

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance orbitLabelsCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `O`. -/
local instance orbitLabelsMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is additive in each variable. -/
local instance orbitLabelsPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance orbitLabelsLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `Karoubi (O)`. -/
local instance orbitLabelsKaroubiMonoidal : MonoidalCategory (Karoubi (O)) :=
  IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance orbitLabelsKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance orbitLabelsKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance orbitLabelsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) :=
  karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitLabelsProjectionMonoidal :
    (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- **The pointed cut category of a selected orbit**: the projection completion of the orbit
quotient with its dagger. -/
abbrev OrbitCut : Type _ := DaggerKaroubi (Dq).toComplexDagger

/-- The dagger of the pointed cut category. -/
abbrev orbitCutDagger : MonoidalDagger (OrbitCut N D dagger L labelInverse unitIso tensorIso y) :=
  DaggerKaroubi.monoidalDagger (Dq)

/-- The cut of a roster class as a projection. -/
def orbitRosterObj :
    letI := (action)
    (Lq).ArrowRoster (chart) → OrbitCut N D dagger L labelInverse unitIso tensorIso y := fun r =>
  letI := (action)
  ⟨(Lq).rosterObj (chart) r, (chart).cut_adjoint (Dq)
    (completedOrbitUnitPointChart_star N D dagger L labelInverse unitIso tensorIso y) _ _⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **The roster cuts are positive labels of the pointed cut category.** -/
def orbitPositiveLabels
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g) :
    letI := (action)
    PositiveLabels (orbitCutDagger N D dagger L labelInverse unitIso tensorIso y)
      ((Lq).ArrowRoster (chart)) := by
  letI := (action)
  let : Fintype (MulAction.orbit A y) := (Set.finite_range (fun a : A => a • y)).fintype
  have starRead := completedOrbitUnitPointChart_star N D dagger L labelInverse unitIso tensorIso y
  let invLab : ∀ r : (Lq).ArrowRoster (chart),
      TensorInverse ((q).obj (L ((Lq).representative (chart) r.2.2).label)) := fun r =>
    completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y (labelInverse _)
  have finO : ∀ X Y : O, FiniteDimensional ℂ (X ⟶ Y) :=
    completedOrbit_finiteDimensionalHom N D dagger L labelInverse unitIso tensorIso y
  refine
    { obj := orbitRosterObj N D dagger L labelInverse unitIso tensorIso y
      scalar := fun r f => ?_
      off := fun {r r'} ne f => ?_
      id_ne := fun r h => ?_
      positive := fun r W u => ?_
      definite := fun r W u h => ?_
      finite := fun r W => SymPlGH.Decision.Spaces.Fibres.range_finiteDimensional _ finO _ _
      resolution := fun W => ?_ }
  · -- endomorphisms of a roster cut are scalars
    obtain ⟨c, hc, _⟩ := (chart).cut_corner (invLab r) r.2.1.as.val f.hom.f
    exact ⟨c, DaggerKaroubi.underlying_injective _ (f.hom.comm.symm.trans hc)⟩
  · -- no arrows between distinct roster cuts
    by_contra live
    apply ne
    obtain ⟨x, z, a⟩ := r
    obtain ⟨x', z', b⟩ := r'
    have liveF : f.hom.f ≠ 0 := fun h => live (DaggerKaroubi.underlying_injective _ h)
    obtain ⟨ex, ez⟩ := PointCutLabels.Arrow.endpoints_of_nonzero (Lq) (chart)
      ((Lq).representative (chart) a) ((Lq).representative (chart) b) f.hom liveF
    have ex' : x = x' := CategoryTheory.Quotient.ext (PointCutLabels.Point.ext ex)
    have ez' : z = z' := CategoryTheory.Quotient.ext (PointCutLabels.Point.ext ez)
    subst ex' ez'
    have hab := completedOrbitCutGroupoid_eq_of_nonzero N D dagger L labelInverse unitIso tensorIso y
      (a := a) (b := b) f.hom liveF
    subst hab
    rfl
  · -- identities are nonzero
    apply (chart).cut_ne_zero (invLab r) r.2.1.as.val
    exact congrArg (fun g => DaggerKaroubi.underlying _ g) h
  · -- positivity: sum the point cuts of the target
    let X0 := (q).obj (L ((Lq).representative (chart) r.2.2).label)
    let p0 : X0 ⟶ X0 := (chart).cut X0 r.2.1.as.val
    let f : X0 ⟶ W.obj.X := u.hom.f
    have pf : p0 ≫ f = f := Karoubi.p_comp u.hom
    have each : ∀ z : MulAction.orbit A y, ∃ s : ℝ, 0 ≤ s ∧
        (f ≫ (chart).cut W.obj.X z) ≫ (Dq).adjoint (f ≫ (chart).cut W.obj.X z) = (s : ℂ) • p0 :=
      fun z => (chart).nonnegative_cut_square (Dq) starRead (invLab r) r.2.1.as.val z
        (f ≫ (chart).cut W.obj.X z)
        (by
          simp only [Category.assoc, (chart).cut_idempotent]
          rw [← Category.assoc, pf])
        (completedOrbit_adjointSquare_of_endomorphismSquare N D dagger L labelInverse unitIso tensorIso y
          squares _)
    choose s hs he using each
    refine ⟨∑ z, s z, Finset.sum_nonneg fun z _ => hs z, DaggerKaroubi.underlying_injective _ ?_⟩
    change f ≫ (Dq).adjoint f = ((∑ z, s z : ℝ) : ℂ) • p0
    have split : f ≫ (Dq).adjoint f =
        ∑ z, (f ≫ (chart).cut W.obj.X z) ≫ (Dq).adjoint (f ≫ (chart).cut W.obj.X z) := by
      calc f ≫ (Dq).adjoint f = f ≫ (∑ z, (chart).cut W.obj.X z) ≫ (Dq).adjoint f := by
            rw [(chart).cut_sum, Category.id_comp]
        _ = _ := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [(Dq).adjoint_comp, (chart).cut_adjoint (Dq) starRead, Category.assoc,
            ← Category.assoc ((chart).cut W.obj.X z) ((chart).cut W.obj.X z), (chart).cut_idempotent]
    rw [split, Finset.sum_congr rfl fun z _ => he z, ← Finset.sum_smul]
    push_cast
    rfl
  · -- definiteness
    apply DaggerKaroubi.underlying_injective _
    exact completedOrbit_adjointSquare_eq_zero N D dagger L labelInverse unitIso tensorIso y
      (labelInverse _) u.hom.f (congrArg (fun g => DaggerKaroubi.underlying _ g) h)
  · -- resolutions through the roster
    obtain ⟨n, j, p, e, total⟩ :=
      completedOrbitCutRoster_resolution N D dagger L labelInverse unitIso tensorIso y W.obj
    refine ⟨n, j, fun i => ObjectProperty.homMk (p i), fun i => ObjectProperty.homMk (e i), ?_⟩
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.id_hom, ← total]
    exact (Functor.map_sum (projectionProperty (Dq).toComplexDagger).ι _ _).trans rfl

/-- **The pointed presentation of a selected orbit** (Lemma 17.16): the pointed cut category
has finite-dimensional Hom spaces and finitely many pointed labels, the cuts of the roster of its
finite cut groupoid. -/
theorem orbitCut_pointedLabels
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g) :
    (∀ X Y : OrbitCut N D dagger L labelInverse unitIso tensorIso y, FiniteDimensional ℂ (X ⟶ Y)) ∧
      ∃ (Lab : Type) (_ : Fintype Lab) (_ : DecidableEq Lab),
        Nonempty (PointedLabels (orbitCutDagger N D dagger L labelInverse unitIso tensorIso y) Lab) := by
  let := (action)
  let : Fintype (MulAction.orbit A y) := (Set.finite_range (fun a : A => a • y)).fintype
  refine ⟨fun X Y => SymPlGH.Decision.Spaces.Fibres.range_finiteDimensional _
    (completedOrbit_finiteDimensionalHom N D dagger L labelInverse unitIso tensorIso y) X Y, ?_⟩
  let P := orbitPositiveLabels N D dagger L labelInverse unitIso tensorIso y squares
  have : Finite ((Lq).ArrowRoster (chart)) :=
    completedOrbitCutRoster_finite N D dagger L labelInverse unitIso tensorIso y
  let e := Finite.equivFin ((Lq).ArrowRoster (chart))
  let P' : PositiveLabels (orbitCutDagger N D dagger L labelInverse unitIso tensorIso y)
      (Fin (Nat.card ((Lq).ArrowRoster (chart)))) :=
    { obj := fun i => P.obj (e.symm i)
      scalar := fun i => P.scalar _
      off := fun {i i'} ne => P.off (fun h => ne (e.symm.injective h))
      id_ne := fun i => P.id_ne _
      positive := fun i => P.positive _
      definite := fun i => P.definite _
      finite := fun i => P.finite _
      resolution := fun W => by
        obtain ⟨n, j, p, q', total⟩ := P.resolution W
        refine ⟨n, fun k => e (j k), fun k => ?_, fun k => ?_, ?_⟩
        · exact p k ≫ eqToHom (congrArg P.obj (e.symm_apply_apply (j k)).symm)
        · exact eqToHom (congrArg P.obj (e.symm_apply_apply (j k))) ≫ q' k
        · rw [← total]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  exact ⟨_, inferInstance, inferInstance, ⟨PositiveLabels.pointed P'⟩⟩

end SymPlGH.Evaluation.Symmetric
