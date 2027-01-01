module

public import SymPlGH.Paper.NormalForm.Value

/-!
# Forms with arbitrary nonzero magnitudes

A *form with arbitrary magnitudes* has the display and the two laws of a normal
form, with magnitudes that are only required to be nonzero. Such a form gives a
normal form (`GeneralForm.toNormalForm`). Choose one magnitude `ρ*` in each
class of magnitudes that differ by roots of unity, write `ρ_k = ζ_k ρ*_k`, and
move `ζ_k` into the phases. The component `ρ*` of the new profile of a class at
degree `d` is `∑ ζ_ρ^d π(d)_ρ` over the old magnitudes `ρ` of that class: one
linear map, the same for every class, applied to the old profile. So both laws
survive, with the same multipliers and signs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

/-- **A form with arbitrary nonzero magnitudes**: the display and the two laws
of a normal form, with nonzero magnitudes in place of reduced ones. -/
structure GeneralForm {X : Type} (A : X → X → K) where
  bits : ℕ
  order : ℕ
  twins : ℕ
  order_pos : 0 < order
  twins_pos : 0 < twins
  colour : X ≃ (Fin bits → Fin 2) × Fin order × Fin twins
  scale : K
  scale_ne_zero : scale ≠ 0
  coupling : Fin bits → K
  coupling_ne_zero : ∀ j, coupling j ≠ 0
  coupling_pow_four_ne_one : ∀ j, coupling j ^ 4 ≠ 1
  hadamard : Matrix (Fin order) (Fin order) K
  hadamard_isRootHadamard : IsRootHadamard hadamard
  hadamard_symm : ∀ a b, hadamard a b = hadamard b a
  magnitude : Fin twins → K
  magnitude_ne_zero : ∀ k, magnitude k ≠ 0
  phase : (Fin bits → Fin 2) → Fin order → Fin twins → K
  phase_root : ∀ s a k, IsOfFinOrder (phase s a k)
  entry : ∀ s a k s' a' k', A (colour.symm (s, a, k)) (colour.symm (s', a', k')) =
    scale * gridFactor coupling s s' * hadamard a a' * magnitude k * magnitude k' *
      phase s a k * phase s' a' k'
  profileLaw : ProfileLaw phase magnitude
  signLaw : SignLaw phase magnitude

theorem isOfFinOrder_inv_of {x : K} (h : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [inv_pow, hx, inv_one]⟩

theorem isOfFinOrder_div_comm {x y : K} (h : IsOfFinOrder (x / y)) : IsOfFinOrder (y / x) := by
  rw [← inv_div]
  exact isOfFinOrder_inv_of h

theorem isOfFinOrder_div_trans {x y z : K} (hy : y ≠ 0) (h₁ : IsOfFinOrder (x / y))
    (h₂ : IsOfFinOrder (y / z)) : IsOfFinOrder (x / z) := by
  have e : x / z = x / y * (y / z) := by field_simp
  rw [e]
  exact h₁.mul h₂

section Representatives

variable {t : ℕ} (ρ : Fin t → K)

open Classical in
/-- The twins whose magnitude differs from `r` by a root of unity. -/
def magnitudeClass (r : K) : Finset (Fin t) :=
  Finset.univ.filter fun l => IsOfFinOrder (ρ l / r)

theorem mem_magnitudeClass_self (hρ : ∀ k, ρ k ≠ 0) (k : Fin t) :
    k ∈ magnitudeClass ρ (ρ k) := by
  classical
  simp only [magnitudeClass, Finset.mem_filter, Finset.mem_univ, true_and, div_self (hρ k)]
  exact IsOfFinOrder.one

/-- The representative twin of `k`: the least twin whose magnitude differs from
`ρ_k` by a root of unity. -/
def repTwin (hρ : ∀ k, ρ k ≠ 0) (k : Fin t) : Fin t :=
  (magnitudeClass ρ (ρ k)).min' ⟨k, mem_magnitudeClass_self ρ hρ k⟩

variable {ρ}

theorem repTwin_rel (hρ : ∀ k, ρ k ≠ 0) (k : Fin t) : IsOfFinOrder (ρ (repTwin ρ hρ k) / ρ k) := by
  classical
  have h := Finset.min'_mem (magnitudeClass ρ (ρ k)) ⟨k, mem_magnitudeClass_self ρ hρ k⟩
  simp only [magnitudeClass, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

theorem repTwin_eq_of_rel (hρ : ∀ k, ρ k ≠ 0) {k l : Fin t} (h : IsOfFinOrder (ρ l / ρ k)) :
    repTwin ρ hρ k = repTwin ρ hρ l := by
  classical
  have hset : magnitudeClass ρ (ρ k) = magnitudeClass ρ (ρ l) := by
    ext i
    simp only [magnitudeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      exact isOfFinOrder_div_trans (hρ k) hi (isOfFinOrder_div_comm h)
    · intro hi
      exact isOfFinOrder_div_trans (hρ l) hi h
  unfold repTwin
  congr 1

theorem repTwin_eq_of_eq (hρ : ∀ k, ρ k ≠ 0) {k l : Fin t} (h : ρ k = ρ l) :
    repTwin ρ hρ k = repTwin ρ hρ l := by
  apply repTwin_eq_of_rel hρ
  rw [h, div_self (hρ l)]
  exact IsOfFinOrder.one

theorem reduced_repTwin (hρ : ∀ k, ρ k ≠ 0) :
    MagnitudesReduced fun k => ρ (repTwin ρ hρ k) := by
  refine ⟨fun k => hρ _, fun k l h => ?_⟩
  have hkl : IsOfFinOrder (ρ l / ρ k) :=
    isOfFinOrder_div_trans (hρ _) (isOfFinOrder_div_comm (repTwin_rel hρ l))
      (isOfFinOrder_div_trans (hρ _) (isOfFinOrder_div_comm h) (repTwin_rel hρ k))
  simp only [repTwin_eq_of_rel hρ hkl]

end Representatives

section Laws

variable {e m t : ℕ} {θ : (Fin e → Fin 2) → Fin m → Fin t → K} {ρ : Fin t → K}

open Classical in
/-- The representative magnitude of a magnitude `r`, as a function of `r`. -/
def repMagnitude (ρ : Fin t → K) (hρ : ∀ k, ρ k ≠ 0) (r : K) : K :=
  if h : ∃ k, ρ k = r then ρ (repTwin ρ hρ (Classical.choose h)) else 0

theorem repMagnitude_apply (hρ : ∀ k, ρ k ≠ 0) (k : Fin t) :
    repMagnitude ρ hρ (ρ k) = ρ (repTwin ρ hρ k) := by
  have h : ∃ k', ρ k' = ρ k := ⟨k, rfl⟩
  unfold repMagnitude
  rw [dite_eq_left h, repTwin_eq_of_eq hρ (Classical.choose_spec h)]

open Classical in
/-- The linear map from old profiles to new ones at degree `d`. -/
def profileMap (ρ : Fin t → K) (hρ : ∀ k, ρ k ≠ 0) (d : ℕ) (f : K → K) : K → K := fun r =>
  ∑ r' ∈ Finset.univ.image ρ,
    (if repMagnitude ρ hρ r' = r then (r' / repMagnitude ρ hρ r') ^ d else 0) * f r'

theorem profileMap_smul (hρ : ∀ k, ρ k ≠ 0) (d : ℕ) (c : K) (f : K → K) :
    profileMap ρ hρ d (c • f) = c • profileMap ρ hρ d f := by
  funext r
  simp only [profileMap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  ring

/-- The new phases `ζ_k θ_{(s,a,k)}`, with `ζ_k = ρ_k / ρ*_k`. -/
def movedPhase (θ : (Fin e → Fin 2) → Fin m → Fin t → K) (ρ : Fin t → K) (hρ : ∀ k, ρ k ≠ 0)
    (s : Fin e → Fin 2) (a : Fin m) (k : Fin t) : K :=
  ρ k / ρ (repTwin ρ hρ k) * θ s a k

theorem phaseProfile_moved (hρ : ∀ k, ρ k ≠ 0) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    phaseProfile (movedPhase θ ρ hρ) (fun k => ρ (repTwin ρ hρ k)) s a d =
      profileMap ρ hρ d (phaseProfile θ ρ s a d) := by
  classical
  funext r
  have h := sum_magnitudeWeight θ ρ
    (fun r' => if repMagnitude ρ hρ r' = r then (r' / repMagnitude ρ hρ r') ^ d else 0) s a d
  simp only [profileMap]
  rw [← h]
  unfold phaseProfile
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [repMagnitude_apply hρ, movedPhase, mul_pow]
  split_ifs <;> ring

theorem profileLaw_moved (hρ : ∀ k, ρ k ≠ 0) (law : ProfileLaw θ ρ) :
    ProfileLaw (movedPhase θ ρ hρ) (fun k => ρ (repTwin ρ hρ k)) := by
  intro d
  obtain ⟨π, hπ⟩ := law d
  refine ⟨profileMap ρ hρ d π, fun a => ?_⟩
  obtain ⟨ε, hε, h⟩ := hπ a
  exact ⟨ε, hε, by rw [phaseProfile_moved, h, profileMap_smul]⟩

theorem signLaw_moved (hρ : ∀ k, ρ k ≠ 0) (sign : SignLaw θ ρ) :
    SignLaw (movedPhase θ ρ hρ) (fun k => ρ (repTwin ρ hρ k)) := by
  intro d
  obtain ⟨b, hb⟩ := sign d
  exact ⟨b, fun s a => by rw [phaseProfile_moved, phaseProfile_moved, hb, profileMap_smul]⟩

theorem movedPhase_root (hρ : ∀ k, ρ k ≠ 0) (root : ∀ s a k, IsOfFinOrder (θ s a k))
    (s : Fin e → Fin 2) (a : Fin m) (k : Fin t) : IsOfFinOrder (movedPhase θ ρ hρ s a k) :=
  (isOfFinOrder_div_comm (repTwin_rel hρ k)).mul (root s a k)

end Laws

namespace GeneralForm

variable {X : Type} {A : X → X → K} (F : GeneralForm A)

/-- **A form with arbitrary nonzero magnitudes gives a normal form**: the
magnitudes are replaced by one representative of each class of magnitudes
that differ by roots of unity, and the roots of unity are moved into the
phases. The scalar, the bits, the couplings and the Hadamard factor are kept. -/
def toNormalForm : NormalForm A where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  hadamard_symm := F.hadamard_symm
  magnitude k := F.magnitude (repTwin F.magnitude F.magnitude_ne_zero k)
  magnitude_reduced := reduced_repTwin F.magnitude_ne_zero
  phase := movedPhase F.phase F.magnitude F.magnitude_ne_zero
  phase_root := movedPhase_root F.magnitude_ne_zero F.phase_root
  entry s a k s' a' k' := by
    rw [F.entry]
    have h1 := F.magnitude_ne_zero (repTwin F.magnitude F.magnitude_ne_zero k)
    have h2 := F.magnitude_ne_zero (repTwin F.magnitude F.magnitude_ne_zero k')
    simp only [movedPhase]
    field_simp
  profileLaw := profileLaw_moved F.magnitude_ne_zero F.profileLaw
  signLaw := signLaw_moved F.magnitude_ne_zero F.signLaw

/-- A matrix with a form of arbitrary nonzero magnitudes has a normal form. -/
theorem has_normal_form (F : GeneralForm A) : HasNormalForm A := ⟨F.toNormalForm⟩

end GeneralForm

/-- A normal form is a form with arbitrary nonzero magnitudes. -/
def NormalForm.toGeneralForm {X : Type} {A : X → X → K} (F : NormalForm A) : GeneralForm A where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  hadamard_symm := F.hadamard_symm
  magnitude := F.magnitude
  magnitude_ne_zero := F.magnitude_reduced.1
  phase := F.phase
  phase_root := F.phase_root
  entry := F.entry
  profileLaw := F.profileLaw
  signLaw := F.signLaw

/-- **Existence of a normal form with arbitrary magnitudes**: a matrix has a
normal form exactly when it has a form with arbitrary nonzero magnitudes
satisfying the two laws. -/
theorem hasNormalForm_iff_nonempty_generalForm {X : Type} (A : X → X → K) :
    HasNormalForm A ↔ Nonempty (GeneralForm A) :=
  ⟨fun ⟨F⟩ => ⟨F.toGeneralForm⟩, fun ⟨F⟩ => F.has_normal_form⟩

end SymPlGH.Paper
