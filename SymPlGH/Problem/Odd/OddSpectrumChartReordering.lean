module

public import Mathlib

/-!
# Reordering translations on a common spectrum

The spectrum is a set of representatives for each of the supplied
quotient charts. Closure of the two-chart parallelograms lets the
two translations exchange positions, with their offsets adjusted.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Pointwise

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]

/-- A quotient readout gives a distinct coordinate to each point
of the common spectrum. -/
structure SpectrumChart (spectrum : I ↪ A) (C : Type*) [AddCommGroup C] where
  read : A →+ C
  coords : I ≃ C
  agrees : ∀ t, read (spectrum t) = coords t

namespace SpectrumChart

variable {spectrum : I ↪ A}

/-- Translation by `x` in the coordinates of a spectrum chart, as a permutation of the index set. -/
def translate (chart : SpectrumChart spectrum C) (x : C) : Equiv.Perm I :=
  chart.coords.trans ((Equiv.addRight x).trans chart.coords.symm)

/-- The chart coordinates of the translate of `t` by `x` are the coordinates of `t` plus `x`. -/
theorem coords_translate (chart : SpectrumChart spectrum C) (x : C) (t : I) :
    chart.coords (chart.translate x t) = chart.coords t + x := by
  exact chart.coords.apply_symm_apply _

/-- Reading a translated spectrum point adds the translation to the read value. -/
theorem read_translate (chart : SpectrumChart spectrum C) (x : C) (t : I) :
    chart.read (spectrum (chart.translate x t)) = chart.read (spectrum t) + x := by
  rw [chart.agrees, chart.agrees, chart.coords_translate]

/-- Reading the spectrum point of `t` with the chart is injective in `t`. -/
theorem read_injective (chart : SpectrumChart spectrum C) :
    Function.Injective (fun t => chart.read (spectrum t)) := by
  intro u v h
  apply chart.coords.injective
  simpa only [chart.agrees] using h

/-- Every parallelogram can be completed inside the spectrum by a
single defect in the third chart kernel, independent of its base point. -/
def ClosesWith (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) : Prop :=
  ∀ x y, ∃ defect, third.read defect = 0 ∧ ∀ t,
    spectrum (first.translate x t) + spectrum (second.translate y t) - spectrum t - defect ∈
      Set.range spectrum

/-- Closing relations between spectrum charts are symmetric. -/
theorem ClosesWith.symm {first : SpectrumChart spectrum C} {second : SpectrumChart spectrum D}
    {third : SpectrumChart spectrum F} (closed : first.ClosesWith second third) :
    second.ClosesWith first third := by
  intro y x
  obtain ⟨a, kernel, member⟩ := closed x y
  refine ⟨a, kernel, ?_⟩
  intro t
  simpa only [add_comm (spectrum (first.translate x t))] using member t

/-- Finite chart closure gives every translation of the second
chart on the left as a reordered product with the first chart. -/
theorem exists_reordered [Finite D] (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (closed : first.ClosesWith second third) (x : C) (y : D) :
    ∃ x' : C, ∃ y' : D, second.translate y * first.translate x =
      first.translate x' * second.translate y' := by
  classical
  choose defect kernel member using closed
  change ∀ x y t, ∃ u, spectrum u =
    spectrum (first.translate x t) + spectrum (second.translate y t) - spectrum t - defect x y at member
  choose corner corner_eq using member
  let shift (b : D) := b - second.read (defect x b)
  have firstFormula (b : D) (t : I) :
      corner x b t = first.translate (x - first.read (defect x b)) (second.translate b t) := by
    apply first.read_injective
    simp only [corner_eq, map_sub, map_add, first.read_translate]
    abel
  have secondFormula (b : D) (t : I) :
      corner x b t = second.translate (shift b) (first.translate x t) := by
    apply second.read_injective
    simp only [corner_eq, map_sub, map_add, second.read_translate, shift]
    abel
  have injective : Function.Injective shift := by
    intro b c same
    let t := first.coords.symm 0
    have eq : corner x b t = corner x c t := by
      rw [secondFormula, secondFormula, same]
    have reads := congrArg (fun u => third.read (spectrum u)) eq
    simp only [corner_eq, map_sub, map_add, kernel, sub_zero] at reads
    have sameRead : third.read (spectrum (second.translate b t)) =
        third.read (spectrum (second.translate c t)) := by
      have cancel := congrArg (· + third.read (spectrum t)) reads
      simp only [sub_add_cancel] at cancel
      exact add_left_cancel cancel
    have samePoint := third.read_injective sameRead
    have sameCoord := congrArg second.coords samePoint
    rw [second.coords_translate, second.coords_translate] at sameCoord
    exact add_left_cancel sameCoord
  obtain ⟨b, read⟩ := Finite.surjective_of_injective injective y
  refine ⟨x - first.read (defect x b), b, ?_⟩
  ext t
  change second.translate y (first.translate x t) =
    first.translate (x - first.read (defect x b)) (second.translate b t)
  rw [← read, ← secondFormula, firstFormula]

/-- The two sets of chart translations have the same product in
either order. -/
theorem ranges_permute [Finite C] [Finite D] (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (closed : first.ClosesWith second third) :
    Set.range first.translate * Set.range second.translate =
      Set.range second.translate * Set.range first.translate := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨y', x', eq⟩ := second.exists_reordered first third closed.symm y x
    exact Set.mem_mul.mpr ⟨second.translate y', ⟨y', rfl⟩, first.translate x', ⟨x', rfl⟩, eq.symm⟩
  · intro p hp
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨x', y', eq⟩ := first.exists_reordered second third closed x y
    exact Set.mem_mul.mpr ⟨first.translate x', ⟨x', rfl⟩, second.translate y', ⟨y', rfl⟩, eq.symm⟩

/-- A permutation commuting with all translations in a chart has
constant displacement in that chart. -/
theorem read_displacement_eq_of_commutes (chart : SpectrumChart spectrum C)
    (permutation : Equiv.Perm I) (base t : I)
    (commutes : ∀ a, permutation * chart.translate a = chart.translate a * permutation) :
    chart.read (spectrum (permutation t) - spectrum t) =
      chart.read (spectrum (permutation base) - spectrum base) := by
  let a := chart.coords t - chart.coords base
  have start : chart.translate a base = t := by
    apply chart.coords.injective
    rw [chart.coords_translate]
    dsimp only [a]
    abel
  have moved := congrArg (fun q : Equiv.Perm I => q base) (commutes a)
  change permutation (chart.translate a base) = chart.translate a (permutation base) at moved
  rw [start] at moved
  simp only [map_sub, chart.agrees, moved, chart.coords_translate, a]
  abel

/-- When the chart kernels have trivial intersection, a nonidentity
permutation commuting with all three chart actions comes from a
nonzero translation of the ambient group. -/
theorem exists_nonzero_ambient_translation (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (permutation : Equiv.Perm I) (nonidentity : permutation ≠ 1)
    (intersection : ∀ a, first.read a = 0 → second.read a = 0 → third.read a = 0 → a = 0)
    (commutesFirst : ∀ a, permutation * first.translate a = first.translate a * permutation)
    (commutesSecond : ∀ a, permutation * second.translate a = second.translate a * permutation)
    (commutesThird : ∀ a, permutation * third.translate a = third.translate a * permutation) :
    ∃ a : A, a ≠ 0 ∧ ∀ t, spectrum (permutation t) = spectrum t + a := by
  let base := first.coords.symm 0
  let a := spectrum (permutation base) - spectrum base
  have action (t : I) : spectrum (permutation t) = spectrum t + a := by
    have diff : spectrum (permutation t) - spectrum t = a := by
      apply sub_eq_zero.mp
      apply intersection
      · rw [map_sub, first.read_displacement_eq_of_commutes permutation base t commutesFirst]
        exact sub_self _
      · rw [map_sub, second.read_displacement_eq_of_commutes permutation base t commutesSecond]
        exact sub_self _
      · rw [map_sub, third.read_displacement_eq_of_commutes permutation base t commutesThird]
        exact sub_self _
    calc
      _ = (spectrum (permutation t) - spectrum t) + spectrum t := (sub_add_cancel _ _).symm
      _ = _ := by rw [diff, add_comm]
  refine ⟨a, ?_, action⟩
  intro zero
  apply nonidentity
  ext t
  apply spectrum.injective
  change spectrum (permutation t) = spectrum t
  rw [action, zero, add_zero]

end SpectrumChart
end SymPlGH.TwoSorted
