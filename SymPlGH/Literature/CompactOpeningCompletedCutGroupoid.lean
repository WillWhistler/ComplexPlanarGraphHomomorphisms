module

public import SymPlGH.Literature.CompactOpeningPointCutResolution
public import SymPlGH.Literature.CompactOpeningPointCutCoherence
public import SymPlGH.Literature.CompactOpeningUnitaryOrbit

/-!
# The finite cut groupoid of a completed orbit

The point chart and label family are those of the actual completed orbit
quotient. All its idempotent corners resolve through the finite groupoid
roster, and nonzero arrows between parallel cuts identify their classes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents ComplexDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
noncomputable local instance cutGroupoidCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutGroupoidCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutGroupoidCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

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

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance cutGroupoidOrbitCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `O`. -/
local instance cutGroupoidOrbitMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is additive in each variable. -/
local instance cutGroupoidOrbitPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutGroupoidOrbitLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y
/-- `q` is a monoidal functor. -/
local instance cutGroupoidQuotientFunctorMonoidal : (q).Monoidal :=
  completedOrbitProjectionMonoidal N D dagger L labelInverse unitIso tensorIso y

omit [Finite A] in
/-- The tensor-invertible label family on the actual orbit quotient. -/
def completedOrbitCutLabels : PointCutLabels O A where
  obj a := (q).obj (L a)
  inverse a := completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y (labelInverse a)
  unitIso := (q).mapIso unitIso ≪≫ (Functor.Monoidal.εIso (q)).symm
  tensorIso a b := Functor.Monoidal.μIso (q) _ _ ≪≫ (q).mapIso (tensorIso a b)

local notation "Lq" => completedOrbitCutLabels N D dagger L labelInverse unitIso tensorIso y

/-- The actual finite groupoid of isomorphism classes of completed orbit cuts. -/
abbrev CompletedOrbitCutGroupoid :=
  letI := (action)
  (Lq).CutGroupoid (chart)

/-- Its total arrow roster is finite. -/
theorem completedOrbitCutRoster_finite :
    letI := (action)
    Finite ((Lq).ArrowRoster (chart)) := by
  let := (action)
  let : Fintype (MulAction.orbit A y) := (Set.finite_range (fun a : A => a • y)).fintype
  infer_instance

/-- All orbit corners resolve through the finite pointed presentation. -/
theorem completedOrbitCutRoster_resolution (S : Karoubi (O)) :
    letI := (action)
    FiniteResolution ((Lq).rosterObj (chart)) S := by
  let := (action)
  let : Fintype (MulAction.orbit A y) := (Set.finite_range (fun a : A => a • y)).fintype
  apply (Lq).roster_resolution (chart) S
  change FiniteResolution ((q).obj ∘ L) ((q).obj S.X.as)
  exact (show FiniteResolution L S.X.as from resolve.resolution S.X.as).map (q)

/-- A nonzero corner morphism between parallel representatives forces equality
of their cut classes in the completed orbit groupoid. -/
theorem completedOrbitCutGroupoid_eq_of_nonzero :
    letI := (action)
    ∀ {x z : (Lq).CutGroupoid (chart)} {a b : x ⟶ z}
      (f : (Lq).rosterObj (chart) ⟨x, z, a⟩ ⟶ (Lq).rosterObj (chart) ⟨x, z, b⟩),
      f.f ≠ 0 → a = b := by
  let := (action)
  intro x z a b f live
  let α := (Lq).representative (chart) a
  let β := (Lq).representative (chart) b
  let W := L α.label
  let X := L β.label
  have starRead := completedOrbitUnitPointChart_star N D dagger L labelInverse unitIso tensorIso y
  have nondegenerate : ∀ g : (q).obj W ⟶ (q).obj X, g ≫ (Dq).adjoint g = 0 → g = 0 :=
    completedOrbit_adjointSquare_eq_zero N D dagger L labelInverse unitIso tensorIso y (labelInverse α.label)
  obtain ⟨⟨i, _⟩, _⟩ := (chart).cut_nonzero_arrow (Dq) starRead ((Lq).inverse α.label)
    ((Lq).inverse β.label) z.as.val z.as.val f.f f.comm live (nondegenerate f.f)
  calc
    a = ((Lq).classFunctor (chart)).map α := ((Lq).class_representative (chart) a).symm
    _ = ((Lq).classFunctor (chart)).map β :=
      ((Lq).class_eq_iff (chart) α β).mpr ⟨(chart).cutObjectIso i⟩
    _ = b := (Lq).class_representative (chart) b

section UnitaryComparisons

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
  ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

include squares in
/-- A product comparison of chosen cut representatives can be made unitary. -/
theorem completedOrbitCutGroupoid_unitaryProduct :
    letI := (action)
    ∀ {a b c : (Lq).CutGroupoid (chart)} (f : a ⟶ b) (g : b ⟶ c),
      ∃ i : IdempotentCompletion.tensorObj ((Lq).rosterObj (chart) ⟨a, b, f⟩)
        ((Lq).rosterObj (chart) ⟨b, c, g⟩) ≅ (Lq).rosterObj (chart) ⟨a, c, f ≫ g⟩,
        CornerUnitary (Dq).toComplexDagger i := by
  let := (action)
  intro a b c f g
  let α := (Lq).representative (chart) f
  let β := (Lq).representative (chart) g
  let γ := (Lq).representative (chart) (f ≫ g)
  let W := L α.label ⊗ L β.label
  let X := L γ.label
  let invW := (labelInverse α.label).tensor (labelInverse β.label)
  let invX := labelInverse γ.label
  have eq : IdempotentCompletion.tensorObj (PointCutLabels.Arrow.cut α) (PointCutLabels.Arrow.cut β) =
      (chart).cutObject ((q).obj W) c.as.val := PointCutLabels.Arrow.tensor_cut_eq α β
  let i : (chart).cutObject ((q).obj W) c.as.val ≅ (chart).cutObject ((q).obj X) c.as.val :=
    (eqToIso eq).symm ≪≫ (Lq).representativeCompIso (chart) f g
  have live : i.hom.f ≠ 0 := karoubiIso_hom_ne_zero i ((chart).cut_ne_zero
    (completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y invW) c.as.val)
  obtain ⟨j, hj⟩ := completedOrbit_cut_unitary N D dagger L labelInverse unitIso tensorIso y
    invW invX squares c.as.val c.as.val i.hom.f i.hom.comm live
  let U := IdempotentCompletion.tensorObj (PointCutLabels.Arrow.cut α) (PointCutLabels.Arrow.cut β)
  have self : (Dq).adjoint U.p = U.p := by
    change (Dq).adjoint ((chart).cut ((q).obj (L α.label)) b.as.val ⊗ₘ
      (chart).cut ((q).obj (L β.label)) c.as.val) = _
    simp only [MonoidalDagger.adjoint_tensorHom, (chart).cut_adjoint (Dq)
      (completedOrbitUnitPointChart_star N D dagger L labelInverse unitIso tensorIso y)]
    rfl
  exact ⟨eqToIso eq ≪≫ (chart).cutObjectIso j,
    CornerUnitary.trans (Dq).toComplexDagger (CornerUnitary.eqToIso _ eq self) hj⟩

end UnitaryComparisons

end SymPlGH.CompactOpening
