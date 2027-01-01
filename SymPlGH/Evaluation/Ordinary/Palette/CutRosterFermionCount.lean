module

public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterFermionPoint

/-!
# The left unit points of the shifts by one label of each class modulo a central label

See Lemmas 17.19 and 17.16. When the labels `τ g` and `fl τ g` are all the labels, each once, and the unit
actions agree on `fl`, the label `fl` fixes the unit points (`orbitPoint_fixed_of_central`), so the left unit points
of the shifts of a roster label by the labels `τ g` cover the unit points equally often
(`rosterLeftPoint_shift_fibre_card_fermion`): each fibre is half a fibre of `a ↦ a⁻¹ • y` (`card_fibre_inv_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric

universe u

section Cut

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance fermionCountCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionCountCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionCountCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance fermionCountResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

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
local instance fermionCountCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance fermionCountMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance fermionCountPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance fermionCountLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point


/-- **The left unit points of the shifts of a roster label by one label of each class modulo a central label cover
the unit points equally often**: when the labels `τ g` and `fl τ g` are all the labels, each once, and the unit
actions agree on `fl`, each label `a` and `fl a` move the left unit points alike, so the fibres of
`g ↦ (τ g)⁻¹ • y r` are half the fibres of `a ↦ a⁻¹ • y r`, all of one size. -/
theorem rosterLeftPoint_shift_fibre_card_fermion [DecidableEq (OrbitPoint S)] {Γ : Type*} [Fintype Γ]
    (τ : Γ → Ab) (fl : Ab) (hcent : OrbitUnitCentral S (S.labels.obj fl))
    (hτ : Function.Bijective fun ts : Γ × Bool => cond ts.2 (fl * τ ts.1) (τ ts.1)) (r : OrbitRoster S)
    (σ : Γ → OrbitRoster S)
    (hσ : ∀ g, σ g = (letI := S.finiteLabels; letI := (act); rosterShift S (τ g) r)) (p : OrbitPoint S) :
    (Finset.univ.filter fun g : Γ => rosterLeftPoint S (σ g) = p).card =
      (Finset.univ.filter fun g : Γ => rosterLeftPoint S (σ g) = rosterLeftPoint S r).card := by
  let := S.finiteLabels
  let := (act)
  let : Fintype Ab := Fintype.ofFinite Ab
  have hy : ∀ g, rosterLeftPoint S (σ g) = (τ g)⁻¹ • rosterLeftPoint S r := fun g =>
    (congrArg (rosterLeftPoint S) (hσ g)).trans (rosterLeftPoint_shift S (τ g) r)
  have hfix : ∀ q : OrbitPoint S, fl⁻¹ • q = q := orbitPoint_fixed_of_central S fl hcent
  have hA : ∀ q, (Finset.univ.filter fun g : Γ => rosterLeftPoint S (σ g) = q).card * 2 =
      (Finset.univ.filter fun a : Ab => a⁻¹ • rosterLeftPoint S r = q).card := by
    intro q
    have e1 : (Finset.univ.filter fun g : Γ => rosterLeftPoint S (σ g) = q) ×ˢ (Finset.univ : Finset Bool) =
        Finset.univ.filter fun ts : Γ × Bool =>
          (cond ts.2 (fl * τ ts.1) (τ ts.1))⁻¹ • rosterLeftPoint S r = q := by
      ext ⟨g, s⟩
      cases s <;>
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Bool.cond_true,
          Bool.cond_false, hy, mul_inv_rev, mul_smul, hfix]
    have e2 := Finset.card_product (Finset.univ.filter fun g : Γ => rosterLeftPoint S (σ g) = q)
      (Finset.univ : Finset Bool)
    rw [Finset.card_univ, Fintype.card_bool] at e2
    rw [← e2, e1]
    exact Finset.card_bij (fun ts _ => cond ts.2 (fl * τ ts.1) (τ ts.1))
      (fun ts h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      (fun ts _ ts' _ h => hτ.1 h)
      (fun a ha => by
        obtain ⟨ts, rfl⟩ := hτ.2 a
        exact ⟨ts, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩)
  have h1 := hA p
  have h2 := hA (rosterLeftPoint S r)
  rw [card_fibre_inv_smul (G := Ab) (rosterLeftPoint S r) p] at h1
  omega

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
