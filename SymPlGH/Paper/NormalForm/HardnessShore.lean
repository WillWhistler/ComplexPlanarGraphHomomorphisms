module

public import SymPlGH.Paper.NormalForm.Defs

/-!
# The colours of one side of a normal form

One side of a normal form is a finite set of colours `x`, each with a bit vector
`s(x) ∈ 𝔽₂^e`, an index `a(x) ∈ [m]`, a magnitude `ρ(x)` and a root-of-unity
phase `θ(x)`. The *twin class* `(s, a)` is the set of colours with that bit
vector and index, and its *class profile* at degree `d` has the component
`∑ θ(x)^d` over the colours of the class of magnitude `v`.

If every pair `(s, a)` occurs and every twin class has the same number of
colours of each magnitude, the colours can be numbered as triples
`(s, a, k)` with a twin number `k` such that the magnitude depends on `k`
only (`exists_shoreForm`): number the colours of each class in an order
compatible with their magnitudes. The profiles of the numbered colours are
then the class profiles, so the profile law and the sign law of the normal
form are statements about class profiles.
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.Structure.Grid
open scoped BigOperators

section Shore

variable {X : Type} [Fintype X] {e m : ℕ}
  (word : X → Fin e → Fin 2) (index : X → Fin m) (μ θ : X → ℂ)

open Classical in
/-- The class profile of the twin class `(s, a)` at degree `d`: its component
at `v` is the sum of `θ(x)^d` over the colours `x` of the class with
magnitude `μ(x) = v`. -/
noncomputable def classProfile (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) (v : ℂ) : ℂ :=
  ∑ x, if word x = s ∧ index x = a ∧ μ x = v then θ x ^ d else 0

/-- One side of a normal form on the colours `X`: a numbering of the colours as
triples (bit vector, index, twin number) compatible with the given bit vectors
and indices, magnitudes depending on the twin number only, and phases, with
reduced magnitudes, root-of-unity phases and the two laws. -/
structure ShoreForm where
  twins : ℕ
  twins_pos : 0 < twins
  colour : X ≃ (Fin e → Fin 2) × Fin m × Fin twins
  colour_word : ∀ x, (colour x).1 = word x
  colour_index : ∀ x, (colour x).2.1 = index x
  magnitude : Fin twins → ℂ
  phase : (Fin e → Fin 2) → Fin m → Fin twins → ℂ
  magnitude_colour : ∀ x, magnitude (colour x).2.2 = μ x
  phase_colour : ∀ x, phase (colour x).1 (colour x).2.1 (colour x).2.2 = θ x
  magnitude_reduced : MagnitudesReduced magnitude
  phase_root : ∀ s a k, IsOfFinOrder (phase s a k)
  profileLaw : ProfileLaw phase magnitude
  signLaw : SignLaw phase magnitude

variable {word index μ θ}

/-- The profiles of a numbering are the class profiles. -/
theorem phaseProfile_eq_classProfile {t : ℕ} (colour : X ≃ (Fin e → Fin 2) × Fin m × Fin t)
    (hword : ∀ x, (colour x).1 = word x) (hindex : ∀ x, (colour x).2.1 = index x)
    (magnitude : Fin t → ℂ) (phase : (Fin e → Fin 2) → Fin m → Fin t → ℂ)
    (hmag : ∀ x, magnitude (colour x).2.2 = μ x)
    (hphase : ∀ x, phase (colour x).1 (colour x).2.1 (colour x).2.2 = θ x)
    (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) (v : ℂ) :
    phaseProfile phase magnitude s a d v = classProfile word index μ θ s a d v := by
  classical
  unfold classProfile phaseProfile
  rw [← colour.symm.sum_comp]
  have h : ∀ p : (Fin e → Fin 2) × Fin m × Fin t,
      (if word (colour.symm p) = s ∧ index (colour.symm p) = a ∧ μ (colour.symm p) = v then
        θ (colour.symm p) ^ d else 0) =
      if p.1 = s then (if p.2.1 = a then (if magnitude p.2.2 = v then phase p.1 p.2.1 p.2.2 ^ d
        else 0) else 0) else 0 := by
    intro p
    have h1 := hword (colour.symm p)
    have h2 := hindex (colour.symm p)
    have h3 := hmag (colour.symm p)
    have h4 := hphase (colour.symm p)
    simp only [Equiv.apply_symm_apply] at h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    by_cases hs : p.1 = s <;> by_cases ha : p.2.1 = a <;> simp [hs, ha]
  simp only [h, Fintype.sum_prod_type]
  simp

/-- **One side of a normal form with a given colour first.** The colours can be numbered so
that the twin number `0` has the magnitude of a given colour `x₀`. -/
theorem exists_shoreForm_at (x₀ : X)
    (hμ0 : ∀ x, μ x ≠ 0) (hμ : ∀ x y, IsOfFinOrder (μ x / μ y) → μ x = μ y)
    (hθ : ∀ x, IsOfFinOrder (θ x))
    (uniform : ∀ c c' v, Fintype.card {x // (word x, index x) = c ∧ μ x = v} =
      Fintype.card {x // (word x, index x) = c' ∧ μ x = v})
    (plaw : ∀ d, ∃ π : ℂ → ℂ, ∀ a, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
      classProfile word index μ θ 0 a d = ε • π)
    (slaw : ∀ d, ∃ b : Fin e → Bool, ∀ s a,
      classProfile word index μ θ s a d = (signCharacter b s : ℂ) • classProfile word
        index μ θ 0 a d) :
    ∃ SF : ShoreForm word index μ θ, SF.magnitude ⟨0, SF.twins_pos⟩ = μ x₀ := by
  classical
  let C := (Fin e → Fin 2) × Fin m
  let lab : X → C := fun x => (word x, index x)
  let c₀ : C := lab x₀
  let fib : C → Type := fun c => {x // lab x = c}
  have card_fib : ∀ c v, Fintype.card {y : fib c // μ y.1 = v} =
      Fintype.card {x // lab x = c ∧ μ x = v} := fun c v =>
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => lab x = c)
      (fun x => μ x = v))
  let ψ : ∀ c, fib c ≃ fib c₀ := fun c =>
    Equiv.ofFiberEquiv (f := fun y : fib c => μ y.1) (g := fun y : fib c₀ => μ y.1) fun v =>
      Fintype.equivOfCardEq (by rw [card_fib, card_fib]; exact uniform c c₀ v)
  have ψ_μ : ∀ c (y : fib c), μ (ψ c y).1 = μ y.1 := fun c y =>
    Equiv.ofFiberEquiv_map (f := fun y : fib c => μ y.1) (g := fun y : fib c₀ => μ y.1) _ y
  let t := Fintype.card (fib c₀)
  have ht : 0 < t := Fintype.card_pos_iff.mpr ⟨⟨x₀, rfl⟩⟩
  let e₀ : fib c₀ ≃ Fin t := Fintype.equivFin _
  let j₀ : Fin t := ⟨0, ht⟩
  let enum : fib c₀ ≃ Fin t := e₀.trans (Equiv.swap (e₀ ⟨x₀, rfl⟩) j₀)
  have atZero : enum.symm j₀ = ⟨x₀, rfl⟩ := by
    apply enum.injective
    rw [Equiv.apply_symm_apply]
    simp [enum]
  let f : X → (Fin e → Fin 2) × Fin m × Fin t := fun x =>
    (word x, index x, enum (ψ (lab x) ⟨x, rfl⟩))
  let g : (Fin e → Fin 2) × Fin m × Fin t → X := fun p =>
    ((ψ (p.1, p.2.1)).symm (enum.symm p.2.2)).1
  have key : ∀ c (y : fib c), enum (ψ (lab y.1) ⟨y.1, rfl⟩) = enum (ψ c y) := by
    rintro c ⟨y, rfl⟩
    rfl
  have gf : ∀ x, g (f x) = x := by
    intro x
    show ((ψ (lab x)).symm (enum.symm (enum (ψ (lab x) ⟨x, rfl⟩)))).1 = x
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have fg : ∀ p, f (g p) = p := by
    rintro ⟨s, a, k⟩
    set y := (ψ (s, a)).symm (enum.symm k)
    have hy : lab y.1 = (s, a) := y.2
    have hk : enum (ψ (lab y.1) ⟨y.1, rfl⟩) = k := by
      rw [key (s, a) y]
      simp [y]
    have hy1 : word y.1 = s := congrArg Prod.fst hy
    have hy2 : index y.1 = a := congrArg Prod.snd hy
    show (word y.1, index y.1, enum (ψ (lab y.1) ⟨y.1, rfl⟩)) = (s, a, k)
    rw [hk, hy1, hy2]
  let colour : X ≃ (Fin e → Fin 2) × Fin m × Fin t := ⟨f, g, gf, fg⟩
  let magnitude : Fin t → ℂ := fun k => μ (enum.symm k).1
  let phase : (Fin e → Fin 2) → Fin m → Fin t → ℂ := fun s a k => θ (g (s, a, k))
  have hword : ∀ x, (colour x).1 = word x := fun _ => rfl
  have hindex : ∀ x, (colour x).2.1 = index x := fun _ => rfl
  have hmag : ∀ x, magnitude (colour x).2.2 = μ x := by
    intro x
    show μ (enum.symm (enum (ψ (lab x) ⟨x, rfl⟩))).1 = μ x
    rw [Equiv.symm_apply_apply]
    exact ψ_μ (lab x) ⟨x, rfl⟩
  have hphase : ∀ x, phase (colour x).1 (colour x).2.1 (colour x).2.2 = θ x := by
    intro x
    simp only [phase]
    exact congrArg θ (gf x)
  have hprof := phaseProfile_eq_classProfile colour hword hindex magnitude phase hmag hphase
  have hzero : magnitude j₀ = μ x₀ := congrArg (fun z : fib c₀ => μ z.1) atZero
  refine ⟨{
    twins := t
    twins_pos := ht
    colour := colour
    colour_word := hword
    colour_index := hindex
    magnitude := magnitude
    phase := phase
    magnitude_colour := hmag
    phase_colour := hphase
    magnitude_reduced := ⟨fun k => hμ0 _, fun k k' h => hμ _ _ h⟩
    phase_root := fun s a k => hθ _
    profileLaw := fun d => ?_
    signLaw := fun d => ?_ }, hzero⟩
  · obtain ⟨π, hπ⟩ := plaw d
    refine ⟨π, fun a => ?_⟩
    obtain ⟨ε, hε, h⟩ := hπ a
    refine ⟨ε, hε, ?_⟩
    funext v
    rw [hprof, h]
  · obtain ⟨b, hb⟩ := slaw d
    refine ⟨b, fun s a => ?_⟩
    funext v
    rw [Pi.smul_apply, hprof, hprof, hb s a, Pi.smul_apply]

theorem exists_shoreForm (hX : Nonempty X)
    (hμ0 : ∀ x, μ x ≠ 0) (hμ : ∀ x y, IsOfFinOrder (μ x / μ y) → μ x = μ y)
    (hθ : ∀ x, IsOfFinOrder (θ x))
    (uniform : ∀ c c' v, Fintype.card {x // (word x, index x) = c ∧ μ x = v} =
      Fintype.card {x // (word x, index x) = c' ∧ μ x = v})
    (plaw : ∀ d, ∃ π : ℂ → ℂ, ∀ a, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
      classProfile word index μ θ 0 a d = ε • π)
    (slaw : ∀ d, ∃ b : Fin e → Bool, ∀ s a,
      classProfile word index μ θ s a d = (signCharacter b s : ℂ) • classProfile word
        index μ θ 0 a d) :
    Nonempty (ShoreForm word index μ θ) :=
  ⟨(exists_shoreForm_at (Classical.choice hX) hμ0 hμ hθ uniform plaw slaw).choose⟩

/-- A weighted power sum over the twins of a class, read on the colours. -/
theorem ShoreForm.sum_twins (SF : ShoreForm word index μ θ) (g : Fin SF.twins → ℂ)
    (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    ∑ k, g k * SF.phase s a k ^ d =
      ∑ x, if word x = s ∧ index x = a then g (SF.colour x).2.2 * θ x ^ d else 0 := by
  classical
  rw [← SF.colour.symm.sum_comp]
  have h : ∀ p : (Fin e → Fin 2) × Fin m × Fin SF.twins,
      (if word (SF.colour.symm p) = s ∧ index (SF.colour.symm p) = a then
        g (SF.colour (SF.colour.symm p)).2.2 * θ (SF.colour.symm p) ^ d else 0) =
      if p.1 = s then (if p.2.1 = a then g p.2.2 * SF.phase p.1 p.2.1 p.2.2 ^ d else 0) else 0 := by
    intro p
    have h1 := SF.colour_word (SF.colour.symm p)
    have h2 := SF.colour_index (SF.colour.symm p)
    have h4 := SF.phase_colour (SF.colour.symm p)
    simp only [Equiv.apply_symm_apply] at h1 h2 h4 ⊢
    rw [← h1, ← h2, ← h4]
    by_cases hs : p.1 = s <;> by_cases ha : p.2.1 = a <;> simp [hs, ha]
  simp only [h, Fintype.sum_prod_type]
  simp

end Shore

end SymPlGH.Paper
