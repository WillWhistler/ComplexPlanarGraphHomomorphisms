module

public import SymPlGH.Evaluation.Ordinary.Palette.CutUnitReadings
public import SymPlGH.Evaluation.Ordinary.Palette.CutPointTransport
public import SymPlGH.Evaluation.Symmetric.RosterAction

/-!
# The roster labels over the unit points of a selected orbit

Lemma 17.16; Theorem 17.23 (the grades act transitively on `Y`, and every fibre of `a ↦ a . y_*` has `r / |Y|`
elements; on the unit `tr` counts the labels of `J_0`, equally many over each unit point, by composition with
invertible arrows).

The labels move the unit points by their action (`orbitPoint_transport`), so the left unit point of the roster class
of a label at a right point is the label applied to the right point (`rosterLeftPoint_rosterAt`), and the roster shift
by `a` moves the left unit point by `a⁻¹` (`rosterLeftPoint_shift`). The shifts are bijections of the roster, and the
orbit is a single orbit, so all unit points carry equally many roster labels (`rosterLeftPoint_fibre_card`); and as a
label runs over all labels, the left unit points of the shifts of a roster label run over the unit points equally
often (`card_fibre_inv_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric

universe u

/-- **The fibres of `a ↦ a⁻¹ • x₀` have constant size** for a transitive action: right multiplication by `b` with
`b • x₀ = p` bijects the fibre over `p` with the stabilizer of `x₀`. -/
theorem card_fibre_inv_smul {G X : Type*} [Group G] [MulAction G X] [Fintype G] [DecidableEq X]
    [MulAction.IsPretransitive G X] (x₀ p : X) :
    (Finset.univ.filter fun a : G => a⁻¹ • x₀ = p).card = (Finset.univ.filter fun a : G => a⁻¹ • x₀ = x₀).card := by
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq G x₀ p
  refine Finset.card_bij (fun a _ => a * b) (fun a ha => ?_) (fun a _ a' _ h => mul_right_cancel h)
    (fun a' ha' => ⟨a' * b⁻¹, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [mul_inv_rev, mul_smul, ha, ← hb, inv_smul_smul]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
    rw [mul_inv_rev, inv_inv, mul_smul, ha', hb]

/-- The unit points of a chart are distinct projections. -/
theorem UnitPointChart.point_injective {Q : Type*} [Category Q] [MonoidalCategory Q] [Preadditive Q] [Linear ℂ Q]
    {P : Type*} [DecidableEq P] (ch : UnitPointChart (C := Q) P) : Function.Injective ch.point := by
  intro x x' h
  by_contra hne
  have e := congrArg (fun u => ch.read u x) h
  simp [hne] at e

section Cut

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance rosterCountCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance rosterCountCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance rosterCountCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance rosterCountResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance rosterCountCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance rosterCountMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance rosterCountPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance rosterCountLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- **The left unit point of the roster class of a label at a right point is the label applied to the point.** -/
theorem rosterLeftPoint_rosterAt (b : Ab) (yR : OrbitPoint S) :
    letI := S.finiteLabels
    letI := (act)
    letI : Fintype (OrbitPoint S) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
    rosterLeftPoint S ((Lq).rosterAt (chart) b yR) = b • yR := by
  classical
  let := S.finiteLabels
  let := (act)
  let : Fintype (OrbitPoint S) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  have h := ((chart).exists_matching_point ((Lq).inverse b) yR).choose_spec.1
  change unitTransportLinear ((Lq).inverse b) ((chart).point
    ((chart).exists_matching_point ((Lq).inverse b) yR).choose) = (chart).point yR at h
  rw [orbitPoint_transport N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso
    S.point b] at h
  have e := UnitPointChart.point_injective (chart) h
  change ((chart).exists_matching_point ((Lq).inverse b) yR).choose = b • yR
  exact ((congrArg (b • ·) e).symm.trans (smul_inv_smul b _)).symm

/-- **The roster shift by `a` moves the left unit point by `a⁻¹`.** -/
theorem rosterLeftPoint_shift (a : Ab) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    rosterLeftPoint S (rosterShift S a r) = a⁻¹ • rosterLeftPoint S r := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (OrbitPoint S) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  have hr : rosterLeftPoint S r =
      ((Lq).representative (chart) (show (Lq).ArrowRoster (chart) from r).2.2).label •
        (show (Lq).ArrowRoster (chart) from r).2.1.as.val := by
    conv_lhs => rw [← (Lq).rosterAt_representative (chart) r]
    exact rosterLeftPoint_rosterAt S _ _
  change rosterLeftPoint S ((Lq).rosterAt (chart) (a⁻¹ * ((Lq).representative (chart)
    (show (Lq).ArrowRoster (chart) from r).2.2).label) (show (Lq).ArrowRoster (chart) from r).2.1.as.val) = _
  rw [rosterLeftPoint_rosterAt, hr, mul_smul]

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
    ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

include squares in
/-- **All unit points carry equally many roster labels**: the roster shift by `g⁻¹` bijects the labels over a point
with those over its image under `g`. -/
theorem rosterLeftPoint_fibre_card [DecidableEq (OrbitPoint S)] (p : OrbitPoint S) :
    letI := S.finiteLabels
    letI := (act)
    letI : Fintype (OrbitPoint S) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
    (Finset.univ.filter fun r : OrbitRoster S => rosterLeftPoint S r = p).card =
      (Finset.univ.filter fun r : OrbitRoster S =>
        rosterLeftPoint S r = (⟨S.point, MulAction.mem_orbit_self _⟩ : OrbitPoint S)).card := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (OrbitPoint S) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Ab (⟨S.point, MulAction.mem_orbit_self _⟩ : OrbitPoint S) p
  have hinv : ∀ c : Ab, ∀ r, rosterShift S c⁻¹ (rosterShift S c r) = r := fun c r => by
    have := congrFun (rosterShift_mul S squares c c⁻¹) r
    rw [mul_inv_cancel, rosterShift_one] at this
    exact this.symm
  have hinv' : ∀ c : Ab, ∀ r, rosterShift S c (rosterShift S c⁻¹ r) = r := fun c r => by
    have h := hinv c⁻¹ r
    rwa [inv_inv] at h
  symm
  refine Finset.card_bij (fun r _ => rosterShift S g⁻¹ r) (fun r hr => ?_) (fun r _ r' _ h => ?_)
    (fun r' hr' => ⟨rosterShift S g r', ?_, hinv g r'⟩)
  · have hr0 : rosterLeftPoint S r = (⟨S.point, MulAction.mem_orbit_self _⟩ : OrbitPoint S) :=
      (Finset.mem_filter.mp hr).2
    have e : rosterLeftPoint S (rosterShift S g⁻¹ r) = p := by
      refine (rosterLeftPoint_shift S g⁻¹ r).trans ?_
      rw [inv_inv, hr0, hg]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩
  · exact (hinv' g r).symm.trans ((congrArg (rosterShift S g) h).trans (hinv' g r'))
  · have hr0 : rosterLeftPoint S r' = p := (Finset.mem_filter.mp hr').2
    have e : rosterLeftPoint S (rosterShift S g r') = (⟨S.point, MulAction.mem_orbit_self _⟩ : OrbitPoint S) := by
      refine (rosterLeftPoint_shift S g r').trans ?_
      rw [hr0, ← hg, inv_smul_smul]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩

/-- **The left unit points of the shifts of a roster label by all the labels, each once, cover the unit points equally
often**: for a family `σ` of roster labels with `σ g` the shift of `r` by `τ g`, `τ` a bijection onto the labels, the
fibres of `g ↦ y (σ g) = (τ g)⁻¹ • y r` are the fibres of `a ↦ a⁻¹ • y r`, all of the size of the stabilizer of `y r`.
-/
theorem rosterLeftPoint_shift_fibre_card [DecidableEq (OrbitPoint S)] {Γ : Type*} [Fintype Γ] (τ : Γ → Ab)
    (hτ : Function.Bijective τ) (r : OrbitRoster S) (σ : Γ → OrbitRoster S)
    (hσ : ∀ g, σ g = (letI := S.finiteLabels; letI := (act); rosterShift S (τ g) r)) (p : OrbitPoint S) :
    letI := S.finiteLabels
    letI := (act)
    letI : Fintype Ab := Fintype.ofFinite Ab
    (Finset.univ.filter fun g : Γ => rosterLeftPoint S (σ g) = p).card =
      (Finset.univ.filter fun a : Ab => a⁻¹ • rosterLeftPoint S r = rosterLeftPoint S r).card := by
  let := S.finiteLabels
  let := (act)
  let : Fintype Ab := Fintype.ofFinite Ab
  have hy : ∀ g, rosterLeftPoint S (σ g) = (τ g)⁻¹ • rosterLeftPoint S r := fun g =>
    (congrArg (rosterLeftPoint S) (hσ g)).trans (rosterLeftPoint_shift S (τ g) r)
  have e1 : (Finset.univ.filter fun g : Γ => rosterLeftPoint S (σ g) = p).card =
      (Finset.univ.filter fun a : Ab => a⁻¹ • rosterLeftPoint S r = p).card := by
    refine Finset.card_bij (fun g _ => τ g) (fun g hg => ?_) (fun g _ g' _ h => hτ.1 h) (fun a ha => ?_)
    · have h1 : rosterLeftPoint S (σ g) = p := (Finset.mem_filter.mp hg).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hy g).symm.trans h1⟩
    · obtain ⟨g, rfl⟩ := hτ.2 a
      have h1 : (τ g)⁻¹ • rosterLeftPoint S r = p := (Finset.mem_filter.mp ha).2
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hy g).trans h1⟩, rfl⟩
  exact e1.trans (card_fibre_inv_smul _ _)

/-- **Some roster label has the selected point as its left unit point**: the roster class of the unit label at the
selected point. -/
theorem exists_rosterLeftPoint_base :
    letI := S.finiteLabels
    letI := (act)
    ∃ r : OrbitRoster S, rosterLeftPoint S r = (⟨S.point, MulAction.mem_orbit_self _⟩ : OrbitPoint S) := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (OrbitPoint S) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  exact ⟨(Lq).rosterAt (chart) 1 ⟨S.point, MulAction.mem_orbit_self _⟩,
    (rosterLeftPoint_rosterAt S 1 _).trans (one_smul _ _)⟩

/-- **The selected point carries a roster label**: the fibre of the left unit point over the selected point is not
empty. -/
theorem rosterLeftPoint_fibre_card_pos [DecidableEq (OrbitPoint S)] :
    letI := S.finiteLabels
    letI := (act)
    0 < (Finset.univ.filter fun r : OrbitRoster S =>
      rosterLeftPoint S r = (⟨S.point, MulAction.mem_orbit_self _⟩ : OrbitPoint S)).card := by
  let := S.finiteLabels
  let := (act)
  obtain ⟨r₀, hr₀⟩ := exists_rosterLeftPoint_base S
  exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
