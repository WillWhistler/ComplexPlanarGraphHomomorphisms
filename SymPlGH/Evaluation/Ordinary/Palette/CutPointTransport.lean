module

public import SymPlGH.Literature.CompactOpeningCompletedCutGroupoid

/-!
# The labels of a selected orbit move its unit points by the action

Lemma 17.16; Theorem 17.23 (the grades act transitively on `Y`). In the orbit quotient of a
completed palette the transport of the unit endomorphisms
along a label `L(a)` (the unit endomorphism `u'` with `L(a) ◁ u' = u ▷ L(a)`) commutes with the quotient functor
(`orbitTransport_map`). On the completed unit it is the composition of the Gelfand chart with the action of the label on
the unit spectrum, so the transport of the unit point of `x` is the unit point of `a⁻¹ • x` (`orbitPoint_transport`).
The matching relation of the cut groupoid is therefore the action of the labels on the selected orbit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance pointTransportCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance pointTransportCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance pointTransportCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The endomorphisms of the unit of the completion form a commutative C*-algebra. -/
local instance pointTransportUnitAlgebra : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
  {A : Type*} [Group A] [Finite A] (L : A → N.Completed) (labelInverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))
  (y : completedUnitSpectrum N) [resolve : HasFiniteLabelResolutions N L]

local notation "J" => completedOrbitIdeal N D dagger L labelInverse unitIso tensorIso y
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "action" => completedUnitAction N D dagger L labelInverse unitIso tensorIso
local notation "chart" => completedOrbitUnitPointChart N D dagger L labelInverse unitIso tensorIso y
local notation "Lq" => completedOrbitCutLabels N D dagger L labelInverse unitIso tensorIso y

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance pointTransportOrbitCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `O`. -/
local instance pointTransportOrbitMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is additive in each variable. -/
local instance pointTransportOrbitPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance pointTransportOrbitLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y

/-- **The transport along a label commutes with the orbit quotient.** -/
theorem orbitTransport_map (a : A) (f : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    unitTransportLinear ((Lq).inverse a) ((q).map f) = (q).map (unitTransportLinear (labelInverse a) f) := by
  apply (rightUnitEnd_bijective ((Lq).inverse a)).1
  rw [rightUnitEnd_unitTransport]
  change leftUnitEnd ((q).obj (L a)) ((q).map f) = rightUnitEnd ((q).obj (L a)) ((q).map _)
  have hr : rightUnitEnd ((q).obj (L a)) ((q).map (unitTransportLinear (labelInverse a) f)) =
      (q).map (rightUnitEnd (L a) (unitTransportLinear (labelInverse a) f)) := rfl
  have hl : leftUnitEnd ((q).obj (L a)) ((q).map f) = (q).map (leftUnitEnd (L a) f) := rfl
  rw [hr, hl, rightUnitEnd_unitTransport]

/-- On the completed unit the transport along a label is the Gelfand chart composed with the action of the label. -/
theorem chart_transport (a : A) (f : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) (z : completedUnitSpectrum N) :
    letI := action
    completedUnitSpectrumChart N (unitTransportLinear (labelInverse a) f) z = completedUnitSpectrumChart N f (a • z) :=
  congrArg (fun g => g z) (unitSpectrumChart_transport _ D (fun w => by rw [dagger]; rfl) (labelInverse a) f)

/-- **The transport along a label moves the unit point of `x` to the unit point of `a⁻¹ • x`.** -/
theorem orbitPoint_transport (a : A) (x : (letI := action; MulAction.orbit A y)) :
    letI := action
    unitTransportLinear ((Lq).inverse a) ((chart).point x) = (chart).point (a⁻¹ • x) := by
  let := action
  let : Congruence (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
  obtain ⟨f, hf⟩ := (q).map_surjective ((chart).point x)
  rw [← hf, orbitTransport_map N D dagger L labelInverse unitIso tensorIso y a f]
  apply (chart).read.injective
  funext z
  have hread : ∀ (g : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) (w : MulAction.orbit A y),
      (chart).read ((q).map g) w = completedUnitSpectrumChart N g w :=
    fun g w => closedOrbitUnitRead_map (completedUnitSpectrumChart N) y (completedUnitSpectrumChart_comp N)
      (continuous_completedUnitSpectrumChart N) g w
  rw [hread, chart_transport N D dagger L labelInverse unitIso tensorIso a f, UnitPointChart.read_point]
  have hz : completedUnitSpectrumChart N f (a • (z : completedUnitSpectrum N)) = (chart).read ((q).map f) (a • z) :=
    (hread f (a • z)).symm
  rw [hz, hf, UnitPointChart.read_point]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [← h1, inv_smul_smul]) h2
  · exact absurd (by rw [h2, smul_inv_smul]) h1
  · rfl

end SymPlGH.Evaluation.Ordinary.Palette
