module

public import SymPlGH.Paper.Section14PlusDiscDirections

/-!
# The direction of a composite of linear maps, step by step (proof of Lemma 14.36: directions along a string)

A value is a nonzero multiple of its direction (`lineDir`), and a linear map carries a multiple of a vector to the same
multiple of its image. So the direction of the image of a value under a linear map is the direction of the image of the
direction of the value (`lineDir_map_lineDir`), and along a composite of linear maps, applied from the innermost, the
direction of the result is obtained by one step for each map (`dirStep`, `dirSteps`, `lineDir_linComp`): the values
of a wrap by a string are computed letter by letter in this way (proof of Lemma 14.37, Rule 2 for a string).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section Steps

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- **A nonzero multiple of a vector has its direction.** -/
theorem lineDir_smul {c : K} (hc : c ≠ 0) (x : V) : lineDir K (c • x) = lineDir K x := by
  rw [lineDir_eq_iff]
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · refine (projectiveRay_eq_iff K _ _).mpr ⟨(Units.mk0 c hc)⁻¹, ?_⟩
    rw [Units.smul_def, smul_smul]
    simp [hc]

/-- **The direction of the image of a value is the direction of the image of its direction.** -/
theorem lineDir_map_lineDir (f : V →ₗ[K] V) (x : V) : lineDir K (f (lineDir K x)) = lineDir K (f x) := by
  by_cases hx : x = 0
  · rw [hx, lineDir_zero, map_zero]
  · obtain ⟨c, hc, e⟩ := lineDir_spec (K := K) hx
    conv_rhs => rw [e, map_smul]
    rw [lineDir_smul hc]

variable (K) in
/-- **One step of a direction**: the direction of the image of a direction under a linear map. -/
def dirStep (f : V →ₗ[K] V) (d : V) : V := lineDir K (f d)

variable (K) in
/-- **The steps of a direction along a list of maps**, the first map outermost (applied last). -/
def dirSteps (fs : List (V →ₗ[K] V)) (d : V) : V := fs.foldr (dirStep K) d

/-- The composite of a list of maps, the first outermost. -/
def linComp (fs : List (V →ₗ[K] V)) : V →ₗ[K] V := fs.foldr (fun f F => f ∘ₗ F) LinearMap.id

/-- The direction of a direction is itself. -/
theorem lineDir_lineDir (x : V) : lineDir K (lineDir K x) = lineDir K x := by
  by_cases hx : x = 0
  · rw [hx, lineDir_zero, lineDir_zero]
  · rw [lineDir_eq_iff]
    exact (lineDir_of_ne_zero hx).2

/-- **The direction of the image of a value under a composite is obtained step by step** from the direction of the
value, the innermost map first. -/
theorem lineDir_linComp : ∀ (fs : List (V →ₗ[K] V)) (x : V),
    lineDir K (linComp fs x) = dirSteps K (fs : List (V →ₗ[K] V)) (lineDir K x)
  | [], x => by
      simp only [linComp, dirSteps, List.foldr_nil, LinearMap.id_apply, lineDir_lineDir]
  | f :: fs, x => by
      have ih := lineDir_linComp fs x
      simp only [linComp, dirSteps, List.foldr_cons, LinearMap.comp_apply] at ih ⊢
      rw [← lineDir_map_lineDir f, ih]
      rfl

/-- **The image of a value under a composite, when not zero, is a nonzero multiple of the steps of its direction.** -/
theorem linComp_eq_smul_dirSteps (fs : List (V →ₗ[K] V)) (x : V) (hne : linComp fs x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ linComp fs x = c • dirSteps K fs (lineDir K x) := by
  rw [← lineDir_linComp]
  exact lineDir_spec hne

/-- **The direction of a wrap is one step from the direction of the disc inside** (Rule 2, Lemma 14.51): when the
value of the wrap is a nonzero multiple of `Ω` of the value of the disc inside, its direction is the step of `Ω` at the
direction of that value. -/
theorem lineDir_eq_dirStep_of_smul (f : V →ₗ[K] V) {v v' : V} {c : K} (hc : c ≠ 0) (h : v = c • f v') :
    lineDir K v = dirStep K f (lineDir K v') := by
  rw [h, lineDir_smul hc, dirStep, lineDir_map_lineDir]

/-- **The direction of a wrap by several letters is obtained letter by letter** (Rule 2 applied once for each letter,
Lemma 14.51): when the value of the wrap is a nonzero multiple of the composite of the maps `Ω` of the letters, the
first outermost, at the value of the disc inside, its direction is the steps of these maps at the direction of that
value. -/
theorem lineDir_eq_dirSteps_of_smul (fs : List (V →ₗ[K] V)) {v v' : V} {c : K} (hc : c ≠ 0)
    (h : v = c • linComp fs v') : lineDir K v = dirSteps K fs (lineDir K v') := by
  rw [h, lineDir_smul hc, lineDir_linComp]

/-- A nonzero multiple of a map has the same steps. -/
theorem dirStep_smul (f : V →ₗ[K] V) {a : K} (ha : a ≠ 0) (d : V) : dirStep K (a • f) d = dirStep K f d := by
  simp only [dirStep, LinearMap.smul_apply, lineDir_smul ha]

section Table

attribute [local instance] Classical.propDecidable

variable (K) in
/-- **The table of the steps of the directions** of a finite list of directions `dirs` under a finite family of maps
`ωF`: at the member `i` and the direction `k`, the index of the step of `ωF i` at `dirs k` among the directions, when
it is one of them, and `k` otherwise. -/
def dirTable {R m : ℕ} (dirs : Fin R → V) (ωF : Fin m → V →ₗ[K] V) (i : Fin m) (k : Fin R) : Fin R :=
  if h : ∃ k', dirs k' = dirStep K (ωF i) (dirs k) then Classical.choose h else k

/-- **The direction of a wrap is read off the table** (the finite table of the directions, proof of Lemma 14.36): when
the value `v` of a wrap is a nonzero multiple of `Ω` at the value `v'` of the disc inside, `Ω` a nonzero multiple of
the member `ωF i`, the direction of `v'` is `dirs k` and the direction of `v` is one of the directions, the direction of
`v` is `dirs (dirTable dirs ωF i k)`. -/
theorem lineDir_eq_dirTable {R m : ℕ} (dirs : Fin R → V) (ωF : Fin m → V →ₗ[K] V) {i : Fin m} {k : Fin R}
    {Ω : V →ₗ[K] V} {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (hΩ : Ω = a • ωF i) {v v' : V} (hv : v = c • Ω v')
    (hk : lineDir K v' = dirs k) (hmem : lineDir K v ∈ Set.range dirs) :
    lineDir K v = dirs (dirTable K dirs ωF i k) := by
  have e : lineDir K v = dirStep K (ωF i) (dirs k) := by
    rw [lineDir_eq_dirStep_of_smul Ω hc hv, hk, hΩ, dirStep_smul _ ha]
  have h : ∃ k', dirs k' = dirStep K (ωF i) (dirs k) := by
    obtain ⟨k', hk'⟩ := hmem
    exact ⟨k', hk'.trans e⟩
  rw [dirTable, dif_pos h, Classical.choose_spec h, e]

end Table

end Steps

end SymPlGH.Paper.Section14Record
