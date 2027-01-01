module

public import SymPlGH.Evaluation.Symmetric.OrbitCutUnitCorner
public import SymPlGH.Decision.Spaces.Pair.RangeUnitActions

/-!
# Transparent scalars of the pointed cut category

See Lemma 17.16 and Section 17. The unit algebra of
the orbit quotient of a selected orbit is the algebra of functions on the orbit. A scalar acting in the same way on
both sides of an invertible label of the orbit is fixed by the transport of that label
(`completedOrbit_transport_eq`), which moves the points of the orbit by the label action, so its value is the same
at a point and at its image (`completedOrbit_read_smul`). The labels move the selected point to every point of the
orbit, so a scalar of the pointed cut category acting in the same way on both sides of every object is a multiple of
the identity (`orbitCut_transparent_scalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The endomorphisms of the unit of the completion form a commutative C*-algebra. -/
local instance transparentUnitAlgebra : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

/-- The star of an endomorphism of the completed unit is its adjoint. -/
theorem transparent_completedUnit_star (z : End (𝟙_ N.Completed)) : (star z).asHom = S.dagger.adjoint z.asHom := by
  rw [S.dagger_eq]
  rfl

/-- **The transport of an invertible label moves the Gelfand chart by the label action.** -/
theorem completedOrbit_chart_transport (a : Ab) (u : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed)
    (x : completedUnitSpectrum N) :
    letI := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso
    completedUnitSpectrumChart N (unitTransportLinear (S.labels.inverse a) u) x =
      completedUnitSpectrumChart N u (a • x) :=
  congrArg (fun F => F x) (unitSpectrumChart_transport (StarAlgEquiv.refl ℂ (End (𝟙_ N.Completed))) S.dagger
    (transparent_completedUnit_star S) (S.labels.inverse a) u)

/-- **A scalar of the orbit quotient acting in the same way on both sides of the image of a label is fixed by the
transport of the label**, read at the points of the orbit. -/
theorem completedOrbit_transport_eq (a : Ab) (u : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed)
    (hu : leftUnitEnd ((q).obj (S.labels.obj a)) ((q).map u) = rightUnitEnd ((q).obj (S.labels.obj a)) ((q).map u)) :
    (q).map (unitTransportLinear (S.labels.inverse a) u) = (q).map u := by
  let h := completedOrbitTensorInverse N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point (S.labels.inverse a)
  apply (rightUnitEnd_bijective h).injective
  have e : (q).map (rightUnitEnd (S.labels.obj a) (unitTransportLinear (S.labels.inverse a) u)) =
      (q).map (leftUnitEnd (S.labels.obj a) u) := by
    rw [rightUnitEnd_unitTransport]
  exact e.trans hu

/-- **The values of a two-sided scalar at a point and at its image under a label agree.** -/
theorem completedOrbit_read_smul (u : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed)
    (hu : ∀ a, leftUnitEnd ((q).obj (S.labels.obj a)) ((q).map u) =
      rightUnitEnd ((q).obj (S.labels.obj a)) ((q).map u)) (a : Ab) :
    letI := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso
    completedUnitSpectrumChart N u (a • S.point) = completedUnitSpectrumChart N u S.point := by
  let := S.finiteLabels
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  have e := congrArg (fun f => (completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point).read f ⟨S.point, MulAction.mem_orbit_self S.point⟩)
    (completedOrbit_transport_eq S a u (hu a))
  have r := completedOrbitUnitRead_map N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point
  change completedOrbitUnitRead N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point _ _ = completedOrbitUnitRead N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point _ _ at e
  rw [r, r] at e
  exact (completedOrbit_chart_transport S a u S.point).symm.trans e

/-- **A scalar of the orbit quotient acting in the same way on both sides of every label is a multiple of the
identity.** -/
theorem completedOrbit_transparent_scalar (v : 𝟙_ (O) ⟶ 𝟙_ (O))
    (hv : ∀ a, leftUnitEnd ((q).obj (S.labels.obj a)) v = rightUnitEnd ((q).obj (S.labels.obj a)) v) :
    ∃ c : ℂ, v = c • 𝟙 (𝟙_ (O)) := by
  let := S.finiteLabels
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  obtain ⟨u, rfl⟩ := (q).map_surjective (X := 𝟙_ N.Completed) (Y := 𝟙_ N.Completed) v
  refine ⟨completedUnitSpectrumChart N u S.point, ?_⟩
  let chart := completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
  apply chart.read.injective
  funext x
  obtain ⟨x, a, rfl⟩ := x
  rw [map_smul, chart.read_id]
  change completedOrbitUnitRead N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point _ _ = _
  rw [completedOrbitUnitRead_map]
  simpa using completedOrbit_read_smul S u hv a

/-- **A transparent scalar of the pointed cut category is a multiple of the identity** (Lemma 17.16:
`End_(Z(C_2))(1) = k`): a scalar acting in the same way on both sides of every object of the pointed cut category. -/
theorem orbitCut_transparent_scalar (v : 𝟙_ (OC) ⟶ 𝟙_ (OC))
    (hv : ∀ X : OC, (λ_ X).inv ≫ (v ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ v) ≫ (ρ_ X).hom) :
    ∃ c : ℂ, v = c • 𝟙 (𝟙_ (OC)) := by
  have hO : ∀ a, leftUnitEnd ((q).obj (S.labels.obj a)) v.hom.f = rightUnitEnd ((q).obj (S.labels.obj a)) v.hom.f := by
    intro a
    let X : OC := ⟨(toKaroubi (O)).obj ((q).obj (S.labels.obj a)), by
      change (Dq).adjoint (𝟙 _) = 𝟙 _
      exact (Dq).adjoint_id _⟩
    have e := SymPlGH.Decision.Spaces.Pair.unitPassesRange_of_comm X v (hv X)
    change 𝟙 _ ≫ leftUnitEnd _ v.hom.f = 𝟙 _ ≫ rightUnitEnd _ v.hom.f at e
    rw [Category.id_comp, Category.id_comp] at e
    exact e
  obtain ⟨c, hc⟩ := completedOrbit_transparent_scalar S v.hom.f hO
  refine ⟨c, DaggerKaroubi.underlying_injective _ ?_⟩
  change v.hom.f = c • 𝟙 (𝟙_ (O))
  exact hc

end SymPlGH.Evaluation.Symmetric
